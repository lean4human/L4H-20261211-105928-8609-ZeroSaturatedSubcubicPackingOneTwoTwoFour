import Target

open SimpleGraph

private lemma mod_succ_eq_iff {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + 1) % m = b ↔ (a + 1 = b ∨ (a + 1 = m ∧ b = 0)) := by
  by_cases h : a + 1 < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : a + 1 = m := by omega
    rw [this, Nat.mod_self]; omega

private lemma two_lt_edist_of_no_short_path {V : Type*} (G : SimpleGraph V) {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hn2 : ∀ w, ¬ (G.Adj u w ∧ G.Adj w v)) :
    (2 : ℕ∞) < G.edist u v := by
  by_contra h
  push Not at h
  have hne_top : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by decide) h
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
  rw [← hp] at h
  have hlen : p.length ≤ 2 := by exact_mod_cast h
  cases p with
  | nil => exact hne rfl
  | cons hadj1 p1 =>
    cases p1 with
    | nil => exact hnadj hadj1
    | cons hadj2 p2 =>
      cases p2 with
      | nil => exact hn2 _ ⟨hadj1, hadj2⟩
      | cons _ p3 =>
        simp [Walk.length] at hlen

private lemma walk_induce_length {V : Type*} {G : SimpleGraph V} {s : Set V}
    {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ s) :
    (p.induce s hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [Walk.induce, Walk.length_cons]
    exact congrArg Nat.succ (ih _)

private lemma induce_edist_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) (u v : {x : V // G.connectedComponentMk x = C}) :
    (G.induce {x : V | G.connectedComponentMk x = C}).edist u v = G.edist u.1 v.1 := by
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    apply le_sInf
    rintro d ⟨p, rfl⟩
    refine sInf_le ⟨p.induce {x : V | G.connectedComponentMk x = C} (fun w hw => ?_), ?_⟩
    · have hr : G.Reachable u.1 w := (p.takeUntil w hw).reachable
      exact (ConnectedComponent.eq.mpr hr.symm).trans u.2
    · exact congrArg Nat.cast (walk_induce_length p _)
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    apply le_sInf
    rintro d ⟨p, rfl⟩
    exact sInf_le ⟨p.map (Embedding.induce _).toHom, congrArg Nat.cast (Walk.length_map _ _)⟩

private lemma degree_induce_component {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype {x : V // G.connectedComponentMk x = C}]
    (u : {x : V // G.connectedComponentMk x = C})
    [Fintype ((G.induce {x : V | G.connectedComponentMk x = C}).neighborSet u)] :
    (G.induce {x : V | G.connectedComponentMk x = C}).degree u = G.degree u.1 := by
  rw [SimpleGraph.degree, SimpleGraph.degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hw
  · intro w1 _ w2 _ h
    exact Subtype.ext h
  · intro w hw
    rw [mem_neighborFinset] at hw
    have hC : G.connectedComponentMk w = C :=
      (ConnectedComponent.eq.mpr hw.reachable.symm).trans u.2
    exact ⟨⟨w, hC⟩, by rw [mem_neighborFinset]; exact hw, rfl⟩

private lemma connected_induce_component {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) :
    (G.induce {x : V | G.connectedComponentMk x = C}).Connected := by
  have hne : Nonempty {x : V // G.connectedComponentMk x = C} := by
    obtain ⟨x, rfl⟩ := C.exists_rep
    exact ⟨⟨x, rfl⟩⟩
  refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) hne
  have hr : G.Reachable u.1 v.1 := ConnectedComponent.eq.mp (u.2.trans v.2.symm)
  obtain ⟨p⟩ := hr
  refine ⟨p.induce {x : V | G.connectedComponentMk x = C} (fun w hw => ?_)⟩
  have hrw : G.Reachable u.1 w := (p.takeUntil w hw).reachable
  exact (ConnectedComponent.eq.mpr hrw.symm).trans u.2


private lemma one_lt_edist_of_not_adj {V : Type*} (G : SimpleGraph V) {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (1 : ℕ∞) < G.edist u v := by
  by_contra h
  push Not at h
  have hne_top : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by decide) h
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
  rw [← hp] at h
  have hlen : p.length ≤ 1 := by exact_mod_cast h
  cases p with
  | nil => exact hne rfl
  | cons hadj1 p1 =>
    cases p1 with
    | nil => exact hnadj hadj1
    | cons _ _ => simp [Walk.length] at hlen


private lemma all_mem_of_closed_adj {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (S : Finset V) (hne : S.Nonempty) (hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) :
    ∀ v : V, v ∈ S := by
  obtain ⟨u0, hu0⟩ := hne
  intro v
  obtain ⟨p⟩ := hconn u0 v
  have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)
  exact hwalk p hu0

private lemma neighborFinset_eq_pair_of_deg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b : V}
    (hdeg : G.degree v ≤ 2) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    G.neighborFinset v = {a, b} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hdeg)).symm

private lemma neighborFinset_eq_triple_of_deg_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b c : V}
    (hdeg : G.degree v = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) :
    G.neighborFinset v = {a, b, c} := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact le_of_eq hdeg)).symm


private lemma connected_deg_le_two_path_or_cycle {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    (hdeg : ∀ w : W, H.degree w ≤ 2) :
    (∃ e : Fin (Fintype.card W) ≃ W,
      ∀ i j : Fin (Fintype.card W),
        H.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
    (∃ (_hm : 3 ≤ Fintype.card W) (e : Fin (Fintype.card W) ≃ W),
      ∀ i j : Fin (Fintype.card W),
        H.Adj (e i) (e j) ↔
          (i.val + 1) % Fintype.card W = j.val ∨ (j.val + 1) % Fintype.card W = i.val) := by
  let IsPath (L : List W) : Prop :=
    L ≠ [] ∧ L.Nodup ∧ ∀ i (hi : i + 1 < L.length), H.Adj (L[i]'(by omega)) (L[i + 1]'hi)
  have hP : ∃ k, ∃ L : List W, L.length = k ∧ IsPath L := by
    obtain ⟨w⟩ := hconn.nonempty
    exact ⟨1, [w], rfl, by simp, by simp, fun i hi => by simp at hi⟩
  have hB : ∀ k, (∃ L : List W, L.length = k ∧ IsPath L) → k ≤ Fintype.card W := by
    rintro k ⟨L, rfl, _, hnd, _⟩
    simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ L.toFinset
  classical
  let P : ℕ → Prop := fun k => ∃ L : List W, L.length = k ∧ IsPath L
  let m := Nat.findGreatest P (Fintype.card W)
  have hm_spec : P m := by
    obtain ⟨k0, hk0⟩ := hP
    exact Nat.findGreatest_spec (hB k0 hk0) hk0
  have hm_max : ∀ k, P k → k ≤ m := fun k hk => Nat.le_findGreatest (hB k hk) hk
  obtain ⟨L, hLlen, hLne, hLnd, hL_adj_consec⟩ := hm_spec
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
  have hL_internal_nb : ∀ i (hi0 : 0 < i) (hi1 : i + 1 < L.length) (w : W),
      H.Adj (L[i]'(by omega)) w → w = L[i - 1]'(by omega) ∨ w = L[i + 1]'hi1 := by
    intro i hi0 hi1 w hw
    have h1 : H.Adj (L[i]'(by omega)) (L[i - 1]'(by omega)) := by
      have := hL_adj_consec (i - 1) (by omega)
      have heq : i - 1 + 1 = i := by omega
      simpa [heq] using this.symm
    have h2 : H.Adj (L[i]'(by omega)) (L[i + 1]'hi1) := hL_adj_consec i hi1
    have hne12 : L[i - 1]'(by omega) ≠ L[i + 1]'hi1 := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hLnd).mp heq
      omega
    have hsub : ({L[i - 1]'(by omega), L[i + 1]'hi1} : Finset W) ⊆
        H.neighborFinset (L[i]'(by omega)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl <;> assumption
    have hcard_eq : ({L[i - 1]'(by omega), L[i + 1]'hi1} : Finset W).card =
        (H.neighborFinset (L[i]'(by omega))).card := by
      have hc2 : ({L[i - 1]'(by omega), L[i + 1]'hi1} : Finset W).card = 2 :=
        Finset.card_pair hne12
      have hle : (H.neighborFinset (L[i]'(by omega))).card ≤ 2 := hdeg _
      have hge : 2 ≤ (H.neighborFinset (L[i]'(by omega))).card := by
        rw [← hc2]; exact Finset.card_le_card hsub
      omega
    have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    have hwm : w ∈ ({L[i - 1]'(by omega), L[i + 1]'hi1} : Finset W) := by
      rw [heq_set, mem_neighborFinset]; exact hw
    simpa using hwm
  have hL_closed : ∀ u ∈ L, ∀ w, H.Adj u w → w ∈ L := by
    intro u hu w hw
    by_contra hwn
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    by_cases hi0 : i = 0
    · subst hi0
      have hP' : P (L.length + 1) := by
        refine ⟨w :: L, by simp, by simp, List.nodup_cons.mpr ⟨hwn, hLnd⟩, ?_⟩
        intro j hj
        cases j with
        | zero => simpa using hw.symm
        | succ j' =>
          simp only [List.length_cons] at hj
          simpa using hL_adj_consec j' (by omega)
      have := hm_max (L.length + 1) hP'
      omega
    · by_cases hi1 : i + 1 = L.length
      · have hP' : P (L.length + 1) := by
          refine ⟨L ++ [w], by simp, by simp, ?_, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hLnd, List.nodup_singleton w, fun x hx y hy => by
              simp only [List.mem_singleton] at hy; subst hy; exact fun h => hwn (h ▸ hx)⟩
          · intro j hj
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hj1 : j + 1 < L.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hj1]
              exact hL_adj_consec j hj1
            · have hjeq : j = i := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hidx : j + 1 - L.length = 0 := by omega
              simp only [hidx, List.getElem_singleton]
              convert hw using 2
        have := hm_max (L.length + 1) hP'
        omega
      · rcases hL_internal_nb i (by omega) (by omega) w hw with rfl | rfl
        · exact hwn (List.getElem_mem _)
        · exact hwn (List.getElem_mem _)
  have hL_all : ∀ w : W, w ∈ L := by
    intro w
    obtain ⟨p⟩ := hconn (L[0]'hLpos) w
    have : ∀ {a b : W} (q : H.Walk a b), a ∈ L → b ∈ L := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hL_closed _ ha _ hadj)
    exact this p (List.getElem_mem hLpos)
  have hm_eq : L.length = Fintype.card W := by
    have hset : L.toFinset = Finset.univ := by
      ext w; simp [hL_all w]
    rw [← Finset.card_univ, ← hset, List.toFinset_card_of_nodup hLnd]
  let e : Fin (Fintype.card W) ≃ W :=
    { toFun := fun i => L[i.val]'(by omega)
      invFun := fun w => ⟨L.idxOf w, by rw [← hm_eq]; exact List.idxOf_lt_length_of_mem (hL_all w)⟩
      left_inv := fun i => by
        ext; simp [List.Nodup.idxOf_getElem hLnd]
      right_inv := fun w => by
        simp [List.getElem_idxOf (List.idxOf_lt_length_of_mem (hL_all w))] }
  have he_apply : ∀ i : Fin (Fintype.card W), e i = L[i.val]'(by omega) := fun _ => rfl
  by_cases hcyc : 3 ≤ Fintype.card W ∧ H.Adj (e ⟨0, by omega⟩) (e ⟨Fintype.card W - 1, by omega⟩)
  · right
    refine ⟨hcyc.1, e, fun i j => ?_⟩
    constructor
    · intro hadj
      have hne_ij : i ≠ j := fun h => H.ne_of_adj hadj (congrArg e h)
      by_cases hi0 : i.val = 0
      · by_cases hj1 : j.val = 1
        · left; rw [hi0, hj1]; exact Nat.mod_eq_of_lt (by omega)
        · by_cases hjm : j.val = Fintype.card W - 1
          · right; rw [hjm]; have : Fintype.card W - 1 + 1 = Fintype.card W := by omega
            simp [this, hi0]
          · exfalso
            have hj0 : j.val ≠ 0 := fun h => hne_ij (Fin.ext (hi0.trans h.symm))
            have := hL_internal_nb j.val (by omega) (by omega) (e i) hadj.symm
            rcases this with h | h
            · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
            · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
      · by_cases him : i.val + 1 = L.length
        · by_cases hj0 : j.val = 0
          · left; have : i.val + 1 = Fintype.card W := by omega
            simp [this, hj0]
          · by_cases hjm : j.val + 1 = i.val
            · right; rw [Nat.mod_eq_of_lt (by omega)]; exact hjm
            · exfalso
              have hj_ne : j.val ≠ i.val := fun h => hne_ij (Fin.ext h.symm)
              have := hL_internal_nb j.val (by omega) (by omega) (e i) hadj.symm
              rcases this with h | h
              · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
              · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
        · have := hL_internal_nb i.val (by omega) (by omega) (e j) hadj
          rcases this with h | h
          · have hij := (List.Nodup.getElem_inj_iff hLnd).mp h
            right; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hij := (List.Nodup.getElem_inj_iff hLnd).mp h
            left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rintro (h | h)
      · by_cases hi : i.val + 1 = Fintype.card W
        · have hj0 : j.val = 0 := by simpa [hi] using h.symm
          have hi' : i = ⟨Fintype.card W - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hj' : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hj0)
          convert hcyc.2.symm using 2
        · have hj : j.val = i.val + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.symm
          rw [he_apply, he_apply]
          have := hL_adj_consec i.val (by omega)
          convert this using 2
      · by_cases hj : j.val + 1 = Fintype.card W
        · have hi0 : i.val = 0 := by simpa [hj] using h.symm
          have hj' : j = ⟨Fintype.card W - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hi' : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hi0)
          exact (congrArg (fun a => H.Adj (e a) (e j)) hi').mpr
            ((congrArg (fun b => H.Adj (e ⟨0, by omega⟩) (e b)) hj').mpr hcyc.2)
        · have hi : i.val = j.val + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.symm
          rw [he_apply, he_apply]
          have := (hL_adj_consec j.val (by omega)).symm
          convert this using 2
  · left
    refine ⟨e, fun i j => ?_⟩
    constructor
    · intro hadj
      have hne_ij : i ≠ j := fun h => H.ne_of_adj hadj (congrArg e h)
      by_cases hi0 : i.val = 0
      · by_cases hj1 : j.val = 1
        · left; omega
        · exfalso
          have hj0 : j.val ≠ 0 := fun h => hne_ij (Fin.ext (hi0.trans h.symm))
          by_cases hjm : j.val + 1 = L.length
          · apply hcyc
            refine ⟨by omega, ?_⟩
            have hi' : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hi0)
            have hj' : j = ⟨Fintype.card W - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rwa [← hi', ← hj']
          · have := hL_internal_nb j.val (by omega) (by omega) (e i) hadj.symm
            rcases this with h | h
            · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
            · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
      · by_cases him : i.val + 1 = L.length
        · by_cases hjm : j.val + 1 = i.val
          · right; exact hjm
          · exfalso
            have hj_ne : j.val ≠ i.val := fun h => hne_ij (Fin.ext h.symm)
            by_cases hj0 : j.val = 0
            · apply hcyc
              refine ⟨by omega, ?_⟩
              have hj' : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hj0)
              have hi' : i = ⟨Fintype.card W - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [← hj', ← hi']; exact hadj.symm
            · have := hL_internal_nb j.val (by omega) (by omega) (e i) hadj.symm
              rcases this with h | h
              · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
              · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
        · have := hL_internal_nb i.val (by omega) (by omega) (e j) hadj
          rcases this with h | h
          · have hij := (List.Nodup.getElem_inj_iff hLnd).mp h; right; omega
          · have hij := (List.Nodup.getElem_inj_iff hLnd).mp h; left; omega
    · rintro (h | h)
      · rw [he_apply, he_apply]
        have := hL_adj_consec i.val (by omega)
        convert this using 2
        exact h.symm
      · rw [he_apply, he_apply]
        have := (hL_adj_consec j.val (by omega)).symm
        convert this using 2
        exact h.symm



private lemma natAbs_sub_le_walk_length {V : Type*} {G : SimpleGraph V} (f : V → ℤ)
    (hf : ∀ a b, G.Adj a b → (f a - f b).natAbs ≤ 1)
    {u v : V} (p : G.Walk u v) : (f u - f v).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have h1 := hf a b hadj
    have htri : (f a - f c).natAbs ≤ (f a - f b).natAbs + (f b - f c).natAbs := by
      simpa [sub_add_sub_cancel] using Int.natAbs_add_le (f a - f b) (f b - f c)
    simp only [Walk.length_cons]
    omega

private def cycDist (m a b : ℕ) : ℕ :=
  min (max a b - min a b) (m - (max a b - min a b))

private lemma cycDist_self (m a : ℕ) : cycDist m a a = 0 := by
  simp [cycDist]

private lemma cycDist_comm (m a b : ℕ) : cycDist m a b = cycDist m b a := by
  simp [cycDist, max_comm, min_comm]

private lemma cycDist_triangle {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    cycDist m a c ≤ cycDist m a b + cycDist m b c := by
  unfold cycDist
  omega

private lemma cycDist_le_walk_length {V : Type*} {G : SimpleGraph V} {m : ℕ} (f : V → ℕ)
    (hfm : ∀ x, f x < m)
    (hf : ∀ a b, G.Adj a b → cycDist m (f a) (f b) ≤ 1)
    {u v : V} (p : G.Walk u v) : cycDist m (f u) (f v) ≤ p.length := by
  induction p with
  | nil => simp [cycDist_self]
  | @cons a b c hadj q ih =>
    have h1 := hf a b hadj
    have htri := cycDist_triangle (hfm a) (hfm b) (hfm c)
    simp only [Walk.length_cons]
    omega


/-! Gap-filling and explicit (1, 2, 2, 4)-coloring of paths and cycles -/

private def greedyZero (S : ℕ → Bool) : ℕ → Bool
  | 0 => if S 1 then false else true
  | n + 1 =>
    if S (n + 1) then true
    else if greedyZero S n then false
    else if S (n + 2) then false
    else true

private lemma greedyZero_of_S {S : ℕ → Bool}
    (hind : ∀ i, ¬ (S i = true ∧ S (i + 1) = true)) (n : ℕ) (h : S n = true) :
    greedyZero S n = true := by
  cases n with
  | zero =>
    have h1 : S 1 = false := by
      cases h1 : S 1
      · rfl
      · exact absurd ⟨h, h1⟩ (hind 0)
    simp [greedyZero, h1]
  | succ k =>
    simp [greedyZero, h]

private lemma greedyZero_not_adj {S : ℕ → Bool}
    (hind : ∀ i, ¬ (S i = true ∧ S (i + 1) = true)) (n : ℕ) :
    ¬ (greedyZero S n = true ∧ greedyZero S (n + 1) = true) := by
  rintro ⟨hn, hn1⟩
  cases hSn1 : S (n + 1) with
  | true =>
    cases n with
    | zero =>
      simp [greedyZero, hSn1] at hn
    | succ k =>
      have hSk1 : S (k + 1) = false := by
        cases h : S (k + 1)
        · rfl
        · exact absurd ⟨h, hSn1⟩ (hind (k + 1))
      simp [greedyZero, hSk1, hSn1] at hn
  | false =>
    simp [greedyZero, hSn1, hn] at hn1

private lemma greedyZero_no_three_false {S : ℕ → Bool}
    (hind : ∀ i, ¬ (S i = true ∧ S (i + 1) = true)) (n : ℕ) :
    ¬ (greedyZero S n = false ∧ greedyZero S (n + 1) = false ∧ greedyZero S (n + 2) = false) := by
  rintro ⟨hn, hn1, hn2⟩
  have hSn2 : S (n + 2) = true := by
    by_contra h
    have h' : S (n + 2) = false := Bool.eq_false_iff.mpr h
    cases hSn1 : S (n + 1) with
    | true => simp [greedyZero, hSn1] at hn1
    | false => simp [greedyZero, hSn1, hn, h'] at hn1
  have h2 : greedyZero S (n + 2) = true := greedyZero_of_S hind (n + 2) hSn2
  rw [h2] at hn2
  contradiction

private def rankFalse {m : ℕ} (I : Fin m → Bool) (i : Fin m) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter (fun j => j.val < i.val ∧ I j = false)).card

private lemma rankFalse_step {m : ℕ} (I : Fin m → Bool) {i j : Fin m}
    (hij : i.val + 1 = j.val) (hi : I i = false) :
    rankFalse I j = rankFalse I i + 1 := by
  unfold rankFalse
  have hset : (Finset.univ.filter (fun k : Fin m => k.val < j.val ∧ I k = false)) =
      insert i (Finset.univ.filter (fun k : Fin m => k.val < i.val ∧ I k = false)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hkj, hIk⟩
      by_cases hki : k.val < i.val
      · right; exact ⟨hki, hIk⟩
      · left; ext; omega
    · rintro (rfl | ⟨hki, hIk⟩)
      · exact ⟨by omega, hi⟩
      · exact ⟨by omega, hIk⟩
  rw [hset, Finset.card_insert_of_notMem]
  simp

private lemma rankFalse_step_true {m : ℕ} (I : Fin m → Bool) {i j : Fin m}
    (hij : i.val + 1 = j.val) (hi : I i = true) :
    rankFalse I j = rankFalse I i := by
  unfold rankFalse
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hkj, hIk⟩
    refine ⟨?_, hIk⟩
    by_contra h
    have hki : k = i := Fin.ext (by omega)
    rw [hki, hi] at hIk
    contradiction
  · rintro ⟨hki, hIk⟩
    exact ⟨by omega, hIk⟩

private lemma rankFalse_strictMono {m : ℕ} (I : Fin m → Bool) {i j : Fin m}
    (hij : i.val < j.val) (hi : I i = false) :
    rankFalse I i < rankFalse I j := by
  unfold rankFalse
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨lt_trans hk.1 hij, hk.2⟩
  · intro heq
    have hmem : i ∈ Finset.univ.filter (fun k : Fin m => k.val < j.val ∧ I k = false) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hij, hi⟩
    rw [← heq] at hmem
    simp at hmem

private lemma rankFalse_lt_total {m : ℕ} (I : Fin m → Bool) {i : Fin m} (hi : I i = false) :
    rankFalse I i < (Finset.univ.filter (fun k : Fin m => I k = false)).card := by
  unfold rankFalse
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.2
  · intro heq
    have hmem : i ∈ Finset.univ.filter (fun k : Fin m => I k = false) := by simp [hi]
    rw [← heq] at hmem
    simp at hmem

private lemma color_fin_path {m : ℕ} (S : Fin m → Bool)
    (hind : ∀ i : Fin m, (hi : i.val + 1 < m) → ¬ (S i = true ∧ S ⟨i.val + 1, hi⟩ = true)) :
    ∃ c : Fin m → Fin 4,
      (∀ i, S i = true → c i = 0) ∧
      (∀ i, c i ≠ 3) ∧
      (∀ i j : Fin m, i ≠ j → c i = c j →
        (if c i = 0 then 1 else 2) < (i.val - j.val : ℤ).natAbs) := by
  let S' : ℕ → Bool := fun n => if h : n < m then S ⟨n, h⟩ else false
  have hind' : ∀ n, ¬ (S' n = true ∧ S' (n + 1) = true) := by
    intro n ⟨h1, h2⟩
    dsimp [S'] at h1 h2
    split_ifs at h1 h2 with hn hn1
    · exact hind ⟨n, hn⟩ hn1 ⟨h1, h2⟩
  let I : Fin m → Bool := fun i => greedyZero S' i.val
  let c : Fin m → Fin 4 := fun i =>
    if I i then 0 else if rankFalse I i % 2 = 0 then 1 else 2
  refine ⟨c, ?_, ?_, ?_⟩
  · intro i hi
    have hI : I i = true := greedyZero_of_S hind' i.val (by simp [S', i.isLt, hi])
    simp [c, hI]
  · intro i
    dsimp [c]
    split_ifs <;> decide
  · intro i j hne hceq
    wlog hij : i.val < j.val generalizing i j
    · have hji : j.val < i.val := lt_of_le_of_ne (not_lt.mp hij) (fun h => hne (Fin.ext h.symm))
      rw [hceq]
      have hsym : ((i.val : ℤ) - j.val).natAbs = ((j.val : ℤ) - i.val).natAbs := by omega
      rw [hsym]
      exact this j i hne.symm hceq.symm hji
    by_cases hc0 : c i = 0
    · simp only [hc0, ↓reduceIte]
      have hIi : I i = true := by
        dsimp [c] at hc0; split_ifs at hc0 with h <;> first | exact h | contradiction
      have hIj : I j = true := by
        rw [hceq] at hc0; dsimp [c] at hc0; split_ifs at hc0 with h <;> first | exact h | contradiction
      by_contra hle
      have hstep : j.val = i.val + 1 := by omega
      have hIj' : greedyZero S' (i.val + 1) = true := by rwa [← hstep]
      exact greedyZero_not_adj hind' i.val ⟨hIi, hIj'⟩
    · simp only [hc0, ↓reduceIte]
      have hIi : I i = false := by
        cases h : I i
        · rfl
        · exfalso; apply hc0; simp [c, h]
      have hIj : I j = false := by
        cases h : I j
        · rfl
        · exfalso; apply hc0; rw [hceq]; simp [c, h]
      have hmod : rankFalse I i % 2 = rankFalse I j % 2 := by
        dsimp [c] at hceq
        simp only [hIi, hIj, Bool.false_eq_true, ↓reduceIte] at hceq
        split_ifs at hceq with h1 h2 h2
        · omega
        · contradiction
        · contradiction
        · omega
      by_contra hle
      have hcase : j.val = i.val + 1 ∨ j.val = i.val + 2 := by omega
      rcases hcase with h1 | h2
      · have hr := rankFalse_step I h1.symm hIi
        omega
      · let k : Fin m := ⟨i.val + 1, by omega⟩
        cases hIk : I k with
        | true =>
          have hr1 := rankFalse_step I (j := k) rfl hIi
          have hr2 := rankFalse_step_true I (i := k) (j := j) h2.symm hIk
          omega
        | false =>
          have h1 : greedyZero S' i.val = false := hIi
          have h2' : greedyZero S' (i.val + 1) = false := hIk
          have h3 : greedyZero S' (i.val + 2) = false := by rwa [← h2]
          exact greedyZero_no_three_false hind' i.val ⟨h1, h2', h3⟩

private lemma color_fin_cycle {m : ℕ} (hm : 3 ≤ m) (S : Fin m → Bool)
    (hind : ∀ i : Fin m, ¬ (S i = true ∧ S ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = true)) :
    ∃ c : Fin m → Fin 4,
      (∀ i, S i = true → c i = 0) ∧
      (∀ i j : Fin m, i ≠ j → c i = c j →
        (if c i = 0 then 1 else if c i = 3 then 4 else 2) < cycDist m i.val j.val) := by
  suffices h0 : ∀ (S0 : Fin m → Bool),
      (∀ i : Fin m, ¬ (S0 i = true ∧ S0 ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = true)) →
      (S0 ⟨0, by omega⟩ = true ∨ ∀ i, S0 i = false) →
      ∃ c : Fin m → Fin 4,
        (∀ i, S0 i = true → c i = 0) ∧
        (∀ i j : Fin m, i ≠ j → c i = c j →
          (if c i = 0 then 1 else if c i = 3 then 4 else 2) < cycDist m i.val j.val) by
    by_cases hex : ∃ i0 : Fin m, S i0 = true
    · obtain ⟨i0, hi0⟩ := hex
      let shift : Fin m → Fin m := fun i => ⟨(i.val + i0.val) % m, Nat.mod_lt _ (by omega)⟩
      let S0 : Fin m → Bool := fun i => S (shift i)
      have hind0 : ∀ i : Fin m, ¬ (S0 i = true ∧ S0 ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = true) := by
        intro i ⟨ha, hb⟩
        have hidx : ((i.val + 1) % m + i0.val) % m = ((i.val + i0.val) % m + 1) % m := by
          calc ((i.val + 1) % m + i0.val) % m
              = (i.val + 1 + i0.val) % m := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = (i.val + i0.val + 1) % m := by congr 1; omega
            _ = ((i.val + i0.val) % m + 1) % m := by symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hb' : S ⟨((i.val + i0.val) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ = true := by
          dsimp [S0, shift] at hb; convert hb using 2; exact Fin.ext hidx.symm
        exact hind (shift i) ⟨ha, hb'⟩
      have hS0 : S0 ⟨0, by omega⟩ = true := by
        dsimp [S0, shift]
        have : (0 + i0.val) % m = i0.val := by rw [zero_add, Nat.mod_eq_of_lt i0.isLt]
        convert hi0 using 2; exact Fin.ext this
      obtain ⟨c0, hc0S, hc0d⟩ := h0 S0 hind0 (Or.inl hS0)
      let unshift : Fin m → Fin m := fun i => ⟨(i.val + m - i0.val) % m, Nat.mod_lt _ (by omega)⟩
      have hsu : ∀ i : Fin m, shift (unshift i) = i := by
        intro i; ext; dsimp [shift, unshift]
        have : ((i.val + m - i0.val) % m + i0.val) % m = i.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h1 : i.val + m - i0.val + i0.val = i.val + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        exact this
      refine ⟨fun i => c0 (unshift i), ?_, ?_⟩
      · intro i hi
        apply hc0S
        dsimp [S0]; rw [hsu]; exact hi
      · intro i j hne hceq
        have hne' : unshift i ≠ unshift j := fun h => hne (by rw [← hsu i, ← hsu j, h])
        have hd := hc0d (unshift i) (unshift j) hne' hceq
        have hcd : cycDist m (unshift i).val (unshift j).val = cycDist m i.val j.val := by
          dsimp [cycDist, unshift]
          have hi := i.isLt; have hj := j.isLt; have hi0 := i0.isLt
          by_cases h1 : i0.val ≤ i.val <;> by_cases h2 : i0.val ≤ j.val
          · have e1 : (i.val + m - i0.val) % m = i.val - i0.val := by
              rw [show i.val + m - i0.val = (i.val - i0.val) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have e2 : (j.val + m - i0.val) % m = j.val - i0.val := by
              rw [show j.val + m - i0.val = (j.val - i0.val) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [e1, e2]; omega
          · have e1 : (i.val + m - i0.val) % m = i.val - i0.val := by
              rw [show i.val + m - i0.val = (i.val - i0.val) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have e2 : (j.val + m - i0.val) % m = j.val + m - i0.val := Nat.mod_eq_of_lt (by omega)
            rw [e1, e2]; omega
          · have e1 : (i.val + m - i0.val) % m = i.val + m - i0.val := Nat.mod_eq_of_lt (by omega)
            have e2 : (j.val + m - i0.val) % m = j.val - i0.val := by
              rw [show j.val + m - i0.val = (j.val - i0.val) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [e1, e2]; omega
          · have e1 : (i.val + m - i0.val) % m = i.val + m - i0.val := Nat.mod_eq_of_lt (by omega)
            have e2 : (j.val + m - i0.val) % m = j.val + m - i0.val := Nat.mod_eq_of_lt (by omega)
            rw [e1, e2]; omega
        rwa [hcd] at hd
    · push Not at hex
      exact h0 S hind (Or.inr (fun i => Bool.eq_false_iff.mpr (hex i)))
  intro S0 hind0 hbase
  let S' : ℕ → Bool := fun n =>
    if n = 0 then true
    else if n = m then true
    else if h : n < m then S0 ⟨n, h⟩
    else false
  have hind' : ∀ n, ¬ (S' n = true ∧ S' (n + 1) = true) := by
    intro n ⟨h1, h2⟩
    by_cases hn0 : n = 0
    · subst hn0
      have hS1 : S0 ⟨1, by omega⟩ = true := by
        dsimp [S'] at h2
        have h1nem : (1 : ℕ) ≠ m := by omega
        have h1ltm : (1 : ℕ) < m := by omega
        simp [h1nem, h1ltm] at h2
        exact h2
      rcases hbase with h0t | hallf
      · exact hind0 ⟨0, by omega⟩ ⟨h0t, by simpa [Nat.mod_eq_of_lt (by omega : 1 < m)] using hS1⟩
      · rw [hallf] at hS1; contradiction
    · by_cases hnm1 : n + 1 = m
      · have hSn : S0 ⟨n, by omega⟩ = true := by
          dsimp [S'] at h1
          have hnem : n ≠ m := by omega
          have hnlt : n < m := by omega
          simp only [hn0, hnem, hnlt, ↓reduceIte, ↓reduceDIte] at h1
          exact h1
        rcases hbase with h0t | hallf
        · have hmod : (n + 1) % m = 0 := by rw [hnm1, Nat.mod_self]
          exact hind0 ⟨n, by omega⟩ ⟨hSn, by convert h0t using 2; exact Fin.ext hmod⟩
        · rw [hallf] at hSn; contradiction
      · by_cases hnlt : n + 1 < m
        · have hSn : S0 ⟨n, by omega⟩ = true := by
            dsimp [S'] at h1
            have hnem : n ≠ m := by omega
            have hnlt' : n < m := by omega
            simp only [hn0, hnem, hnlt', ↓reduceIte, ↓reduceDIte] at h1
            exact h1
          have hSn1 : S0 ⟨n + 1, hnlt⟩ = true := by
            dsimp [S'] at h2
            simp only [hnm1, hnlt, ↓reduceIte, ↓reduceDIte] at h2
            exact h2
          exact hind0 ⟨n, by omega⟩ ⟨hSn, by simpa [Nat.mod_eq_of_lt hnlt] using hSn1⟩
        · by_cases hnm : n = m
          · dsimp [S'] at h2
            have hn1nem : n + 1 ≠ m := by omega
            simp only [hn1nem, hnlt, ↓reduceIte, ↓reduceDIte] at h2
            contradiction
          · dsimp [S'] at h1
            have hnlt' : ¬ n < m := by omega
            simp only [hn0, hnm, hnlt', ↓reduceIte, ↓reduceDIte] at h1
            contradiction
  let I : Fin m → Bool := fun i => greedyZero S' i.val
  have hI0 : I ⟨0, by omega⟩ = true := greedyZero_of_S hind' 0 (by simp [S'])
  have hIm1 : I ⟨m - 1, by omega⟩ = false := by
    cases h : I ⟨m - 1, by omega⟩
    · rfl
    · exfalso
      have hIm : greedyZero S' m = true := greedyZero_of_S hind' m (by simp [S'])
      have hstep : m - 1 + 1 = m := by omega
      exact greedyZero_not_adj hind' (m - 1) ⟨h, by rwa [hstep]⟩
  let M : ℕ := (Finset.univ.filter (fun k : Fin m => I k = false)).card
  let c : Fin m → Fin 4 := fun i =>
    if I i then 0
    else if M % 2 = 1 ∧ rankFalse I i = M - 1 then 3
    else if rankFalse I i % 2 = 0 then 1
    else 2
  refine ⟨c, ?_, ?_⟩
  · intro i hi
    have hS' : S' i.val = true := by
      dsimp [S']; split_ifs with h1 h2 h3
      · rfl
      · rfl
      · exact hi
      · exact absurd i.isLt h3
    have hI : I i = true := greedyZero_of_S hind' i.val hS'
    simp [c, hI]
  · intro i j hne hceq
    wlog hij : i.val < j.val generalizing i j
    · have hji : j.val < i.val := lt_of_le_of_ne (not_lt.mp hij) (fun h => hne (Fin.ext h.symm))
      rw [hceq, cycDist_comm]
      exact this j i hne.symm hceq.symm hji
    by_cases hc0 : c i = 0
    · simp only [hc0, ↓reduceIte]
      have hIi : I i = true := by
        dsimp [c] at hc0; split_ifs at hc0 with h <;> first | exact h | contradiction
      have hIj : I j = true := by
        rw [hceq] at hc0; dsimp [c] at hc0; split_ifs at hc0 with h <;> first | exact h | contradiction
      have hfwd : j.val ≠ i.val + 1 := by
        intro heq
        have hIj' : greedyZero S' (i.val + 1) = true := by rwa [← heq]
        exact greedyZero_not_adj hind' i.val ⟨hIi, hIj'⟩
      have hbwd : ¬ (i.val = 0 ∧ j.val = m - 1) := by
        rintro ⟨_, hj⟩
        have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext hj
        rw [hjeq, hIm1] at hIj; contradiction
      dsimp [cycDist]
      omega
    · by_cases hc3 : c i = 3
      · exfalso
        have hIi : I i = false := by
          cases h : I i
          · rfl
          · exfalso; apply hc0; simp [c, h]
        have hIj : I j = false := by
          cases h : I j
          · rfl
          · exfalso; apply hc0; rw [hceq]; simp [c, h]
        have hri : rankFalse I i = M - 1 := by
          dsimp [c] at hc3; simp only [hIi, Bool.false_eq_true, ↓reduceIte] at hc3
          split_ifs at hc3 with h <;> first | exact h.2 | contradiction
        have hrj : rankFalse I j = M - 1 := by
          rw [hceq] at hc3; dsimp [c] at hc3; simp only [hIj, Bool.false_eq_true, ↓reduceIte] at hc3
          split_ifs at hc3 with h <;> first | exact h.2 | contradiction
        have hlt := rankFalse_strictMono I hij hIi
        omega
      · simp only [hc0, hc3, ↓reduceIte]
        have hIi : I i = false := by
          cases h : I i
          · rfl
          · exfalso; apply hc0; simp [c, h]
        have hIj : I j = false := by
          cases h : I j
          · rfl
          · exfalso; apply hc0; rw [hceq]; simp [c, h]
        have hnot3i : ¬ (M % 2 = 1 ∧ rankFalse I i = M - 1) := by
          intro h; apply hc3; simp [c, hIi, h]
        have hnot3j : ¬ (M % 2 = 1 ∧ rankFalse I j = M - 1) := by
          intro h; apply hc3; rw [hceq]; simp [c, hIj, h]
        have hmod : rankFalse I i % 2 = rankFalse I j % 2 := by
          dsimp [c] at hceq
          simp only [hIi, hIj, hnot3i, hnot3j, Bool.false_eq_true, ↓reduceIte] at hceq
          split_ifs at hceq with h1 h2 h2
          · omega
          · contradiction
          · contradiction
          · omega
        have hfwd : 3 ≤ j.val - i.val := by
          by_contra hle
          have hcase : j.val = i.val + 1 ∨ j.val = i.val + 2 := by omega
          rcases hcase with h1 | h2
          · have hr := rankFalse_step I h1.symm hIi; omega
          · let k : Fin m := ⟨i.val + 1, by omega⟩
            cases hIk : I k with
            | true =>
              have hr1 := rankFalse_step I (j := k) rfl hIi
              have hr2 := rankFalse_step_true I (i := k) (j := j) h2.symm hIk
              omega
            | false =>
              exact greedyZero_no_three_false hind' i.val ⟨hIi, hIk, by rwa [← h2]⟩
        have hbwd : 3 ≤ m - (j.val - i.val) := by
          have hi0 : i.val ≠ 0 := by
            intro h0i
            have hieq : i = ⟨0, by omega⟩ := Fin.ext h0i
            rw [hieq, hI0] at hIi; contradiction
          by_contra hle
          have hi1 : i.val = 1 := by omega
          have hjm1 : j.val = m - 1 := by omega
          have hri0 : rankFalse I i = 0 := by
            unfold rankFalse
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k _ ⟨hki, hIk⟩
            have hkval : k.val = 0 := by omega
            have hk0 : k = ⟨0, by omega⟩ := Fin.ext hkval
            rw [hk0, hI0] at hIk; contradiction
          have hrjm1 : rankFalse I j = M - 1 := by
            have hlt : rankFalse I j < M := rankFalse_lt_total I hIj
            have hge : M ≤ rankFalse I j + 1 := by
              have hsub : (Finset.univ.filter (fun k : Fin m => I k = false)) ⊆
                  insert j (Finset.univ.filter (fun k : Fin m => k.val < j.val ∧ I k = false)) := by
                intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hk ⊢
                by_cases hkj : k.val < j.val
                · right; exact ⟨hkj, hk⟩
                · left; exact Fin.ext (by omega)
              calc M ≤ (insert j (Finset.univ.filter (fun k : Fin m => k.val < j.val ∧ I k = false))).card :=
                    Finset.card_le_card hsub
                _ ≤ rankFalse I j + 1 := Finset.card_insert_le _ _
            omega
          by_cases hMpar : M % 2 = 1
          · exact hnot3j ⟨hMpar, hrjm1⟩
          · have hMpos : 1 ≤ M := by
              have := rankFalse_lt_total I hIj; omega
            omega
        dsimp [cycDist]
        omega


/-! Zero-saturated subcubic g_3 <= 4 spine decomposition and coloring -/

private lemma deg_le_two_of_adj_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    {v u : V} (hv : G.degree v = 3) (hvu : G.Adj v u) : G.degree u ≤ 2 := by
  have h1 := hsub u
  have h2 := hzero v u hvu hv
  omega

private lemma color_K23 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    {u v : V} (huv : u ≠ v) (hu : G.degree u = 3) (hv : G.degree v = 3)
    (hnb : G.neighborFinset u = G.neighborFinset v) :
    ∃ color : V → Fin 4,
      ∀ x y, x ≠ y → color x = color y →
        (if color x = 0 then (1 : ℕ∞) else if color x = 3 then 4 else 2) < G.edist x y := by
  let S : Finset V := insert u (insert v (G.neighborFinset u))
  have hclosed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S := by
    intro a ha b hab
    simp only [S, Finset.mem_insert, mem_neighborFinset] at ha ⊢
    rcases ha with rfl | rfl | hau
    · right; right; exact hab
    · right; right; rw [← mem_neighborFinset, hnb, mem_neighborFinset]; exact hab
    · have hda : G.degree a ≤ 2 := deg_le_two_of_adj_deg_three G hsub hzero hu hau
      have hav : G.Adj v a := by rw [← mem_neighborFinset, ← hnb, mem_neighborFinset]; exact hau
      have hna : G.neighborFinset a = {u, v} :=
        neighborFinset_eq_pair_of_deg_le_two G hda huv hau.symm hav.symm
      have hbmem : b ∈ ({u, v} : Finset V) := by rw [← hna, mem_neighborFinset]; exact hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbmem
      rcases hbmem with rfl | rfl
      · left; rfl
      · right; left; rfl
  have hall : ∀ x : V, x ∈ S := all_mem_of_closed_adj G hconn S ⟨u, by simp [S]⟩ hclosed
  let c : V → Fin 4 := fun x => if x = u then 1 else if x = v then 2 else 0
  refine ⟨c, fun x y hxy hceq => ?_⟩
  by_cases hxu : x = u
  · have hyu : y = u := by
      rw [hxu] at hceq; dsimp [c] at hceq; simp only [↓reduceIte] at hceq
      split_ifs at hceq with h1 h2
      · exact h1
      · contradiction
      · contradiction
    exact absurd (hxu.trans hyu.symm) hxy
  · by_cases hxv : x = v
    · have hyv : y = v := by
        rw [hxv] at hceq; dsimp [c] at hceq; simp only [huv.symm, ↓reduceIte] at hceq
        split_ifs at hceq with h1 h2
        · contradiction
        · exact h2
        · contradiction
      exact absurd (hxv.trans hyv.symm) hxy
    · have hcx : c x = 0 := by simp [c, hxu, hxv]
      have hyu : y ≠ u := by rintro rfl; simp [c, hxu, hxv] at hceq
      have hyv : y ≠ v := by rintro rfl; simp [c, hxu, hxv, huv.symm] at hceq
      simp only [hcx, ↓reduceIte]
      apply one_lt_edist_of_not_adj G hxy
      intro hadj
      have hxmem : x ∈ G.neighborFinset u := by
        have := hall x; simp only [S, Finset.mem_insert] at this
        rcases this with rfl | rfl | h
        · exact absurd rfl hxu
        · exact absurd rfl hxv
        · exact h
      rw [mem_neighborFinset] at hxmem
      have hdx : G.degree x ≤ 2 := deg_le_two_of_adj_deg_three G hsub hzero hu hxmem
      have hxv' : G.Adj v x := by rw [← mem_neighborFinset, ← hnb, mem_neighborFinset]; exact hxmem
      have hnx : G.neighborFinset x = {u, v} :=
        neighborFinset_eq_pair_of_deg_le_two G hdx huv hxmem.symm hxv'.symm
      have hymem : y ∈ ({u, v} : Finset V) := by rw [← hnx, mem_neighborFinset]; exact hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl
      · exact hyu rfl
      · exact hyv rfl

private def isTriLeaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Prop :=
  G.degree x = 2 ∧ ∃ v y, G.degree v = 3 ∧ G.Adj v x ∧ G.Adj x y ∧ G.Adj y v

private def isTriHub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v = 3 ∧ ∃ a b, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v

private def isTwin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Prop :=
  a ≠ b ∧ G.degree a = 2 ∧ G.degree b = 2 ∧
  (∃ v, G.degree v = 3 ∧ G.Adj v a) ∧ (∀ z, G.Adj a z ↔ G.Adj b z)

private def isTwinDrop {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V)) (b : V) : Prop :=
  ∃ a, isTwin G a b ∧ ord a < ord b

private def isTwinKeep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V)) (a : V) : Prop :=
  ∃ b, isTwin G a b ∧ ord a < ord b

private def inB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V)) (x : V) : Prop :=
  ¬ isTriLeaf G x ∧ ¬ isTwinDrop G ord x

private lemma twin_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (h : isTwin G a b) : isTwin G b a := by
  rcases h with ⟨hab, hda, hdb, ⟨v, hv, hva⟩, hiff⟩
  refine ⟨hab.symm, hdb, hda, ⟨v, hv, (hiff v).mp hva.symm |>.symm⟩, fun z => (hiff z).symm⟩

private lemma twin_unique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub : ∀ v, G.degree v ≤ 3)
    (hnoK23 : ¬ ∃ u v, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧ G.neighborFinset u = G.neighborFinset v)
    {a b c : V} (hab : isTwin G a b) (hac : isTwin G a c) : b = c := by
  by_contra hbc
  rcases hab with ⟨hab_ne, hda, _, ⟨v, hv, hva⟩, hiff_b⟩
  rcases hac with ⟨hac_ne, _, _, _, hiff_c⟩
  have hex_w : ∃ w, w ≠ v ∧ G.Adj a w := by
    have hcard : (G.neighborFinset a).card = 2 := hda
    have hvmem : v ∈ G.neighborFinset a := by rw [mem_neighborFinset]; exact hva.symm
    have hsub_ne : (G.neighborFinset a \ {v}).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvmem), hcard]
      simp
    obtain ⟨w, hw⟩ := hsub_ne
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hw
    exact ⟨w, hw.2, hw.1⟩
  obtain ⟨w, hwv, haw⟩ := hex_w
  have hvb : G.Adj v b := ((hiff_b v).mp hva.symm).symm
  have hvc : G.Adj v c := ((hiff_c v).mp hva.symm).symm
  have hwb : G.Adj w b := ((hiff_b w).mp haw).symm
  have hwc : G.Adj w c := ((hiff_c w).mp haw).symm
  have hnv : G.neighborFinset v = {a, b, c} :=
    neighborFinset_eq_triple_of_deg_eq_three G hv hab_ne hac_ne hbc hva hvb hvc
  have hdw3 : G.degree w = 3 := by
    have hsubw : ({a, b, c} : Finset V) ⊆ G.neighborFinset w := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl | rfl
      · exact haw.symm
      · exact hwb
      · exact hwc
    have hcard : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab_ne, hac_ne]
    have hle := Finset.card_le_card hsubw
    rw [hcard] at hle
    have h3 : (G.neighborFinset w).card ≤ 3 := hsub w
    rw [SimpleGraph.degree]; omega
  have hnw : G.neighborFinset w = {a, b, c} :=
    neighborFinset_eq_triple_of_deg_eq_three G hdw3 hab_ne hac_ne hbc haw.symm hwb hwc
  exact hnoK23 ⟨v, w, hwv.symm, hv, hdw3, hnv.trans hnw.symm⟩

private lemma not_twinKeep_and_twinDrop {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V))
    (hsub : ∀ v, G.degree v ≤ 3)
    (hnoK23 : ¬ ∃ u v, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧ G.neighborFinset u = G.neighborFinset v)
    {x : V} (hk : isTwinKeep G ord x) (hd : isTwinDrop G ord x) : False := by
  obtain ⟨b, hxb, hlt1⟩ := hk
  obtain ⟨a, hax, hlt2⟩ := hd
  have hba : b = a := twin_unique G hsub hnoK23 hxb (twin_symm G hax)
  subst hba
  exact lt_asymm hlt1 hlt2

private lemma not_triLeaf_and_twin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    {a x : V} (hl : isTriLeaf G x) (ht : isTwin G a x) : False := by
  rcases hl with ⟨_, v, y, hv, hvx, hxy, hyv⟩
  rcases ht with ⟨hax, hda, _, _, hiff⟩
  have hdy : G.degree y ≤ 2 := deg_le_two_of_adj_deg_three G hsub hzero hv hyv.symm
  have hay : G.Adj a y := (hiff y).mpr hxy
  have hav : a ≠ v := by intro h; subst h; omega
  have hxv : x ≠ v := hvx.ne.symm
  have hsuby : ({a, x, v} : Finset V) ⊆ G.neighborFinset y := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl | rfl
    · exact hay.symm
    · exact hxy.symm
    · exact hyv
  have hcard : ({a, x, v} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hxv]
    simp [hax, hav]
  have hle := Finset.card_le_card hsuby
  rw [hcard] at hle
  change (G.neighborFinset y).card ≤ 2 at hdy
  omega

private lemma inB_of_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V))
    {v : V} (hv : G.degree v = 3) : inB G ord v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h2, _⟩; omega
  · rintro ⟨_, ⟨_, _, h2, _, _⟩, _⟩; omega

private lemma inB_of_twinKeep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V))
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (hnoK23 : ¬ ∃ u v, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧ G.neighborFinset u = G.neighborFinset v)
    {a : V} (hk : isTwinKeep G ord a) : inB G ord a := by
  refine ⟨?_, fun hd => not_twinKeep_and_twinDrop G ord hsub hnoK23 hk hd⟩
  intro hl
  obtain ⟨b, hab, _⟩ := hk
  exact not_triLeaf_and_twin G hsub hzero hl (twin_symm G hab)

private lemma triLeaf_info {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    {x v y : V} (hv : G.degree v = 3) (hvx : G.Adj v x) (hxy : G.Adj x y) (hyv : G.Adj y v) :
    G.degree x = 2 ∧ G.degree y = 2 ∧
    G.neighborFinset x = {v, y} ∧ G.neighborFinset y = {v, x} ∧
    isTriLeaf G x ∧ isTriLeaf G y := by
  have hdx : G.degree x ≤ 2 := deg_le_two_of_adj_deg_three G hsub hzero hv hvx
  have hdy : G.degree y ≤ 2 := deg_le_two_of_adj_deg_three G hsub hzero hv hyv.symm
  have hvy : v ≠ y := hyv.ne.symm
  have hvx_ne : v ≠ x := hvx.ne
  have hnx : G.neighborFinset x = {v, y} :=
    neighborFinset_eq_pair_of_deg_le_two G hdx hvy hvx.symm hxy
  have hny : G.neighborFinset y = {v, x} :=
    neighborFinset_eq_pair_of_deg_le_two G hdy hvx_ne hyv hxy.symm
  have hdx2 : G.degree x = 2 := by rw [SimpleGraph.degree, hnx, Finset.card_pair hvy]
  have hdy2 : G.degree y = 2 := by rw [SimpleGraph.degree, hny, Finset.card_pair hvx_ne]
  exact ⟨hdx2, hdy2, hnx, hny, ⟨hdx2, v, y, hv, hvx, hxy, hyv⟩, ⟨hdy2, v, x, hv, hyv.symm, hxy.symm, hvx.symm⟩⟩

private lemma H_deg_le_one_of_triHub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V))
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    [DecidablePred (inB G ord)]
    (x : {z : V // inB G ord z}) (hhub : isTriHub G x.1) :
    (G.induce {z : V | inB G ord z}).degree x ≤ 1 := by
  rcases hhub with ⟨hx3, a, b, hxa, hab, hbx⟩
  have hinfo := triLeaf_info G hsub hzero hx3 hxa hab hbx
  have hcard : ((G.induce {z : V | inB G ord z}).neighborFinset x).card ≤
      ((G.neighborFinset x.1).erase a |>.erase b).card := by
    have hmap : ((G.induce {z : V | inB G ord z}).neighborFinset x).image Subtype.val ⊆
        ((G.neighborFinset x.1).erase a).erase b := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨⟨w, hwin⟩, hw_adj, rfl⟩ := hw
      rw [mem_neighborFinset] at hw_adj
      simp only [Finset.mem_erase, mem_neighborFinset]
      refine ⟨?_, ?_, hw_adj⟩
      · rintro rfl; exact hwin.1 hinfo.2.2.2.2.2
      · rintro rfl; exact hwin.1 hinfo.2.2.2.2.1
    calc ((G.induce {z : V | inB G ord z}).neighborFinset x).card
        = (((G.induce {z : V | inB G ord z}).neighborFinset x).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (((G.neighborFinset x.1).erase a).erase b).card := Finset.card_le_card hmap
  have ha_mem : a ∈ G.neighborFinset x.1 := by rw [mem_neighborFinset]; exact hxa
  have hb_mem : b ∈ (G.neighborFinset x.1).erase a := by
    rw [Finset.mem_erase, mem_neighborFinset]; exact ⟨hab.ne.symm, hbx.symm⟩
  rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem] at hcard
  change ((G.induce {z : V | inB G ord z}).neighborFinset x).card ≤ 1
  have : (G.neighborFinset x.1).card = 3 := hx3
  omega

private lemma H_deg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V))
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (hg3 : ∀ v, G.degree v = 3 →
      (∃ a b, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v) ∨
      (∃ a b c, v ≠ b ∧ a ≠ c ∧ G.Adj v a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c v))
    [DecidablePred (inB G ord)]
    (x : {z : V // inB G ord z}) :
    (G.induce {z : V | inB G ord z}).degree x ≤ 2 := by
  by_cases hx3 : G.degree x.1 = 3
  · rcases hg3 x.1 hx3 with htri | ⟨a, w, b, hxw, hab, hxa, haw, hwb, hbx⟩
    · have := H_deg_le_one_of_triHub G ord hsub hzero x ⟨hx3, htri⟩; omega
    · have hda : G.degree a ≤ 2 := deg_le_two_of_adj_deg_three G hsub hzero hx3 hxa
      have hdb : G.degree b ≤ 2 := deg_le_two_of_adj_deg_three G hsub hzero hx3 hbx.symm
      have hna : G.neighborFinset a = {x.1, w} :=
        neighborFinset_eq_pair_of_deg_le_two G hda hxw hxa.symm haw
      have hnb : G.neighborFinset b = {x.1, w} :=
        neighborFinset_eq_pair_of_deg_le_two G hdb hxw hbx hwb.symm
      have hda2 : G.degree a = 2 := by rw [SimpleGraph.degree, hna, Finset.card_pair hxw]
      have hdb2 : G.degree b = 2 := by rw [SimpleGraph.degree, hnb, Finset.card_pair hxw]
      have htw : isTwin G a b := by
        refine ⟨hab, hda2, hdb2, ⟨x.1, hx3, hxa⟩, fun z => ?_⟩
        rw [← mem_neighborFinset, hna, ← hnb, mem_neighborFinset]
      have hdrop : ∃ d, G.Adj x.1 d ∧ isTwinDrop G ord d := by
        rcases lt_or_gt_of_ne (ord.injective.ne hab) with hlt | hgt
        · exact ⟨b, hbx.symm, a, htw, hlt⟩
        · exact ⟨a, hxa, b, twin_symm G htw, hgt⟩
      obtain ⟨d, hxd, hdrop_d⟩ := hdrop
      have hmap : ((G.induce {z : V | inB G ord z}).neighborFinset x).image Subtype.val ⊆
          (G.neighborFinset x.1).erase d := by
        intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨⟨u, huin⟩, hu_adj, rfl⟩ := hu
        rw [mem_neighborFinset] at hu_adj
        rw [Finset.mem_erase, mem_neighborFinset]
        exact ⟨by rintro rfl; exact huin.2 hdrop_d, hu_adj⟩
      have hd_mem : d ∈ G.neighborFinset x.1 := by rw [mem_neighborFinset]; exact hxd
      calc (G.induce {z : V | inB G ord z}).degree x
          = (((G.induce {z : V | inB G ord z}).neighborFinset x).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ((G.neighborFinset x.1).erase d).card := Finset.card_le_card hmap
        _ = (G.neighborFinset x.1).card - 1 := Finset.card_erase_of_mem hd_mem
        _ = 2 := by have : (G.neighborFinset x.1).card = 3 := hx3; omega
  · have hx2 : G.degree x.1 ≤ 2 := by have := hsub x.1; omega
    have hmap : ((G.induce {z : V | inB G ord z}).neighborFinset x).image Subtype.val ⊆
        G.neighborFinset x.1 := by
      intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨⟨u, _⟩, hu_adj, rfl⟩ := hu
      rw [mem_neighborFinset] at hu_adj ⊢
      exact hu_adj
    calc (G.induce {z : V | inB G ord z}).degree x
        = (((G.induce {z : V | inB G ord z}).neighborFinset x).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (G.neighborFinset x.1).card := Finset.card_le_card hmap
      _ ≤ 2 := hx2

private lemma exists_walk_inB_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V))
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (hnoK23 : ¬ ∃ u v, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧ G.neighborFinset u = G.neighborFinset v)
    (n : ℕ) :
    ∀ {x y : V} (hx : inB G ord x) (hy : inB G ord y) (p : G.Walk x y),
      p.length ≤ n →
      ∃ q : (G.induce {z : V | inB G ord z}).Walk ⟨x, hx⟩ ⟨y, hy⟩, q.length ≤ p.length := by
  induction n with
  | zero =>
    intro x y hx hy p hlen
    cases p with
    | nil => exact ⟨Walk.nil, le_rfl⟩
    | cons _ _ => simp [Walk.length] at hlen
  | succ n ih =>
    intro x y hx hy p hlen
    cases p with
    | nil => exact ⟨Walk.nil, le_rfl⟩
    | cons hxz p1 =>
      rename_i z
      simp only [Walk.length_cons] at hlen
      by_cases hz : inB G ord z
      · obtain ⟨q1, hq1⟩ := ih hz hy p1 (by omega)
        have hxz' : (G.induce {z : V | inB G ord z}).Adj ⟨x, hx⟩ ⟨z, hz⟩ := hxz
        exact ⟨Walk.cons hxz' q1, by simp [Walk.length_cons]; omega⟩
      · have hnot : isTriLeaf G z ∨ isTwinDrop G ord z := by
          unfold inB at hz; tauto
        rcases hnot with htri | hdrop
        · rcases htri with ⟨_, v, w, hv, hvz, hzw, hwv⟩
          have hinfo := triLeaf_info G hsub hzero hv hvz hzw hwv
          have hxv : x = v := by
            have hxmem : x ∈ ({v, w} : Finset V) := by
              rw [← hinfo.2.2.1, mem_neighborFinset]; exact hxz.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
            rcases hxmem with rfl | rfl
            · rfl
            · exact absurd hinfo.2.2.2.2.2 hx.1
          subst hxv
          cases p1 with
          | nil => exact absurd hinfo.2.2.2.2.1 hy.1
          | cons hzu p2 =>
            rename_i u
            simp only [Walk.length_cons] at hlen
            have humem : u ∈ ({x, w} : Finset V) := by
              rw [← hinfo.2.2.1, mem_neighborFinset]; exact hzu
            simp only [Finset.mem_insert, Finset.mem_singleton] at humem
            rcases humem with rfl | rfl
            · obtain ⟨q2, hq2⟩ := ih hx hy p2 (by omega)
              exact ⟨q2, by simp [Walk.length_cons]; omega⟩
            · cases p2 with
              | nil => exact absurd hinfo.2.2.2.2.2 hy.1
              | cons hwu2 p3 =>
                rename_i u2
                simp only [Walk.length_cons] at hlen
                have hu2mem : u2 ∈ ({x, z} : Finset V) := by
                  rw [← hinfo.2.2.2.1, mem_neighborFinset]; exact hwu2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu2mem
                rcases hu2mem with rfl | rfl
                · obtain ⟨q3, hq3⟩ := ih hx hy p3 (by omega)
                  exact ⟨q3, by simp [Walk.length_cons]; omega⟩
                · obtain ⟨q3, hq3⟩ := ih hx hy (Walk.cons hxz p3) (by simp [Walk.length_cons]; omega)
                  exact ⟨q3, by simp [Walk.length_cons] at hq3 ⊢; omega⟩
        · obtain ⟨a, haz, hlt⟩ := hdrop
          have ha_keep : isTwinKeep G ord a := ⟨z, haz, hlt⟩
          have ha_in : inB G ord a := inB_of_twinKeep G ord hsub hzero hnoK23 ha_keep
          have hxa : G.Adj x a := ((haz.2.2.2.2 x).mpr hxz.symm).symm
          cases p1 with
          | nil => exact absurd ⟨a, haz, hlt⟩ hy.2
          | cons hzu p2 =>
            rename_i u
            have hau : G.Adj a u := (haz.2.2.2.2 u).mpr hzu
            obtain ⟨q1, hq1⟩ := ih ha_in hy (Walk.cons hau p2) (by simp [Walk.length_cons] at hlen ⊢; omega)
            have hxa' : (G.induce {z : V | inB G ord z}).Adj ⟨x, hx⟩ ⟨a, ha_in⟩ := hxa
            exact ⟨Walk.cons hxa' q1, by simp [Walk.length_cons] at hq1 ⊢; omega⟩

private lemma H_edist_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V))
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (hnoK23 : ¬ ∃ u v, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧ G.neighborFinset u = G.neighborFinset v)
    (u v : {z : V // inB G ord z}) :
    (G.induce {z : V | inB G ord z}).edist u v = G.edist u.1 v.1 := by
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    apply le_sInf
    rintro d ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := exists_walk_inB_le G ord hsub hzero hnoK23 p.length u.2 v.2 p le_rfl
    exact le_trans (sInf_le ⟨q, rfl⟩) (Nat.cast_le.mpr hq)
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    apply le_sInf
    rintro d ⟨q, rfl⟩
    exact sInf_le ⟨q.map (Embedding.induce _).toHom, congrArg Nat.cast (Walk.length_map _ _)⟩

private lemma H_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V))
    (hconn : G.Connected)
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (hnoK23 : ¬ ∃ u v, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧ G.neighborFinset u = G.neighborFinset v) :
    (G.induce {z : V | inB G ord z}).Connected := by
  have hne : Nonempty {z : V // inB G ord z} := by
    obtain ⟨x⟩ := hconn.nonempty
    by_cases hx : inB G ord x
    · exact ⟨⟨x, hx⟩⟩
    · have hnot : isTriLeaf G x ∨ isTwinDrop G ord x := by unfold inB at hx; tauto
      rcases hnot with ⟨_, v, _, hv, _, _, _⟩ | ⟨a, hax, hlt⟩
      · exact ⟨⟨v, inB_of_deg_three G ord hv⟩⟩
      · exact ⟨⟨a, inB_of_twinKeep G ord hsub hzero hnoK23 ⟨x, hax, hlt⟩⟩⟩
  refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) hne
  obtain ⟨p⟩ := hconn u.1 v.1
  obtain ⟨q, _⟩ := exists_walk_inB_le G ord hsub hzero hnoK23 p.length u.2 v.2 p le_rfl
  exact ⟨q⟩

private lemma twinKeep_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V))
    {a1 a2 : V} (h1 : isTwinKeep G ord a1) (h2 : isTwinKeep G ord a2) : ¬ G.Adj a1 a2 := by
  intro hadj
  obtain ⟨b1, ⟨hab1, hda1, hdb1, _, hiff1⟩, _⟩ := h1
  obtain ⟨_, ⟨_, hda2, _, ⟨v2, hv2, hv2a2⟩, _⟩, _⟩ := h2
  have hb1a2 : G.Adj b1 a2 := (hiff1 a2).mp hadj
  have hv2_ne_a1 : v2 ≠ a1 := by intro h; subst h; omega
  have hv2_ne_b1 : v2 ≠ b1 := by intro h; subst h; omega
  have hsub2 : ({a1, b1, v2} : Finset V) ⊆ G.neighborFinset a2 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl | rfl
    · exact hadj.symm
    · exact hb1a2.symm
    · exact hv2a2.symm
  have hcard : ({a1, b1, v2} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hv2_ne_b1.symm]
    simp [hab1, hv2_ne_a1.symm]
  have hle := Finset.card_le_card hsub2
  rw [hcard] at hle
  change (G.neighborFinset a2).card = 2 at hda2
  omega

private lemma triHub_adj_not_adj_twinKeep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V))
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    {v u a : V} (hv : isTriHub G v) (hvu : G.Adj v u) (ha : isTwinKeep G ord a) :
    ¬ G.Adj u a := by
  intro hua
  obtain ⟨b, ⟨hab, hda, hdb, _, hiff⟩, _⟩ := ha
  have hdu : G.degree u ≤ 2 := deg_le_two_of_adj_deg_three G hsub hzero hv.1 hvu
  have hub : G.Adj u b := ((hiff u).mp hua.symm).symm
  have hva : v ≠ a := by intro h; subst h; have := hv.1; omega
  have hvb : v ≠ b := by intro h; subst h; have := hv.1; omega
  have hsubu : ({v, a, b} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl | rfl
    · exact hvu.symm
    · exact hua
    · exact hub
  have hcard : ({v, a, b} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
    simp [hva, hvb]
  have hle := Finset.card_le_card hsubu
  rw [hcard] at hle
  change (G.neighborFinset u).card ≤ 2 at hdu
  omega

private lemma triHub_adj_not_twinKeep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V))
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    {v u : V} (hv : isTriHub G v) (hvu : G.Adj v u) : ¬ isTwinKeep G ord u := by
  intro hu
  rcases hv with ⟨hv3, a, b, hva, hab, hbv⟩
  have hinfo := triLeaf_info G hsub hzero hv3 hva hab hbv
  obtain ⟨y, huy, _⟩ := hu
  have hua : u ≠ a := by rintro rfl; exact not_triLeaf_and_twin G hsub hzero hinfo.2.2.2.2.1 (twin_symm G huy)
  have hub : u ≠ b := by rintro rfl; exact not_triLeaf_and_twin G hsub hzero hinfo.2.2.2.2.2 (twin_symm G huy)
  have hya : y ≠ a := by rintro rfl; exact not_triLeaf_and_twin G hsub hzero hinfo.2.2.2.2.1 huy
  have hyb : y ≠ b := by rintro rfl; exact not_triLeaf_and_twin G hsub hzero hinfo.2.2.2.2.2 huy
  have hvy : G.Adj v y := ((huy.2.2.2.2 v).mp hvu.symm).symm
  have hsubv : ({a, b, u, y} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl | rfl | rfl
    · exact hva
    · exact hbv.symm
    · exact hvu
    · exact hvy
  have hcard : ({a, b, u, y} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair huy.1]
    · simp [hub.symm, hyb.symm]
    · simp [hab.ne, hua.symm, hya.symm]
  have hle := Finset.card_le_card hsubv
  rw [hcard] at hle
  change (G.neighborFinset v).card = 3 at hv3
  omega

private lemma triHub_has_B_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : V ≃ Fin (Fintype.card V))
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    {v : V} (hv : isTriHub G v) : ∃ u, inB G ord u ∧ G.Adj v u := by
  rcases hv with ⟨hv3, a, b, hva, hab, hbv⟩
  have hinfo := triLeaf_info G hsub hzero hv3 hva hab hbv
  have hsub_ne : (G.neighborFinset v \ {a, b}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset]
    · rw [Finset.card_pair hab.ne]; have : (G.neighborFinset v).card = 3 := hv3; omega
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact hva
      · exact hbv.symm
  obtain ⟨u, hu⟩ := hsub_ne
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with ⟨hvu, hne_ab⟩
  push Not at hne_ab
  refine ⟨u, ⟨?_, ?_⟩, hvu⟩
  · rintro ⟨_, v', y', hv', hv'u, huy', hy'v'⟩
    have hv'eq : v' = v := by
      have hnv : G.neighborFinset v = {a, b, u} :=
        neighborFinset_eq_triple_of_deg_eq_three G hv3 hab.ne hne_ab.1.symm hne_ab.2.symm hva hbv.symm hvu
      by_contra hne
      have hdu : G.degree u ≤ 2 := deg_le_two_of_adj_deg_three G hsub hzero hv3 hvu
      have hsubu : ({v, v', y'} : Finset V) ⊆ G.neighborFinset u := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        · exact hvu.symm
        · exact hv'u.symm
        · exact huy'
      have hdy' : G.degree y' ≤ 2 := deg_le_two_of_adj_deg_three G hsub hzero hv' hy'v'.symm
      have hvy' : v ≠ y' := by intro h; subst h; omega
      have hv'y' : v' ≠ y' := hy'v'.ne.symm
      have hcard : ({v, v', y'} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hv'y']
        simp [Ne.symm hne, hvy']
      have hle := Finset.card_le_card hsubu
      rw [hcard] at hle; change (G.neighborFinset u).card ≤ 2 at hdu; omega
    subst v'
    have hnv : G.neighborFinset v = {a, b, u} :=
      neighborFinset_eq_triple_of_deg_eq_three G hv3 hab.ne hne_ab.1.symm hne_ab.2.symm hva hbv.symm hvu
    have hy'mem : y' ∈ ({a, b, u} : Finset V) := by rw [← hnv, mem_neighborFinset]; exact hy'v'.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'mem
    rcases hy'mem with rfl | rfl | rfl
    · have humem : u ∈ ({v, b} : Finset V) := by rw [← hinfo.2.2.1, mem_neighborFinset]; exact huy'.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at humem
      rcases humem with rfl | rfl
      · exact hvu.ne rfl
      · exact hne_ab.2 rfl
    · have humem : u ∈ ({v, a} : Finset V) := by rw [← hinfo.2.2.2.1, mem_neighborFinset]; exact huy'.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at humem
      rcases humem with rfl | rfl
      · exact hvu.ne rfl
      · exact hne_ab.1 rfl
    · exact huy'.ne rfl
  · rintro ⟨w, hwu, hlt⟩
    exact triHub_adj_not_twinKeep G ord hsub hzero ⟨hv3, a, b, hva, hab, hbv⟩
      (((hwu.2.2.2.2 v).mpr hvu.symm).symm) ⟨u, hwu, hlt⟩


private lemma color_path_spec4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (hK23 : ¬ ∃ u v, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧ G.neighborFinset u = G.neighborFinset v)
    (ord : V ≃ Fin (Fintype.card V))
    [DecidablePred (inB G ord)]
    (e : Fin (Fintype.card {z : V // inB G ord z}) ≃ {z : V // inB G ord z})
    (he : ∀ i j : Fin (Fintype.card {z : V // inB G ord z}),
      (G.induce {z : V | inB G ord z}).Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (hm_pos : 0 < Fintype.card {z : V // inB G ord z})
    (htri_end : ∀ i : Fin (Fintype.card {z : V // inB G ord z}),
      isTriHub G (e i).1 → i.val = 0 ∨ i.val + 1 = Fintype.card {z : V // inB G ord z})
    (hpath_dist : ∀ u v : {z : V // inB G ord z},
      (((e.symm u).val : ℤ) - (e.symm v).val).natAbs ≤ G.edist u.1 v.1)
    (hm4 : Fintype.card {z : V // inB G ord z} = 4)
    (hhub0 : isTriHub G (e ⟨0, hm_pos⟩).1)
    (hhub3 : isTriHub G (e ⟨Fintype.card {z : V // inB G ord z} - 1, by omega⟩).1) :
    ∃ color : V → Fin 4,
      ∀ u v, u ≠ v → color u = color v →
        (if color u = 0 then (1 : ℕ∞) else if color u = 3 then 4 else 2) < G.edist u v := by
  classical
  let B := {z : V // inB G ord z}
  let m := Fintype.card {z : V // inB G ord z}
  let v0 : B := e ⟨0, by omega⟩
  let v1 : B := e ⟨1, by omega⟩
  let v2 : B := e ⟨2, by omega⟩
  let v3 : B := e ⟨3, by omega⟩
  have hv3_eq : v3 = e ⟨m - 1, by omega⟩ := by dsimp [v3]; congr 1; ext; dsimp; omega
  have hhub3' : isTriHub G v3.1 := by rwa [hv3_eq]
  have hno_drop : ∀ x : V, ¬ isTwinDrop G ord x := by
    rintro x ⟨a, hax, hlt⟩
    have hakeep : isTwinKeep G ord a := ⟨x, hax, hlt⟩
    have haB : inB G ord a := inB_of_twinKeep G ord hsub hzero hK23 hakeep
    let ia := e.symm ⟨a, haB⟩
    have ha_eq : (e ia).1 = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, haB⟩)
    have hda2 : G.degree a = 2 := hax.2.1
    have hia_cases : ia.val = 0 ∨ ia.val = 1 ∨ ia.val = 2 ∨ ia.val = 3 := by omega
    rcases hia_cases with h0 | h1 | h2 | h3
    · have : a = v0.1 := by rw [← ha_eq]; exact congrArg Subtype.val (congrArg e (Fin.ext h0))
      rw [this] at hda2; have h0deg : G.degree v0.1 = 3 := hhub0.1; omega
    · have hadj : G.Adj v0.1 a := by
        rw [← ha_eq]
        exact (he ⟨0, by omega⟩ ia).mpr (Or.inl (by dsimp; omega))
      exact triHub_adj_not_twinKeep G ord hsub hzero hhub0 hadj hakeep
    · have hadj : G.Adj v3.1 a := by
        rw [← ha_eq]
        exact (he ⟨3, by omega⟩ ia).mpr (Or.inr (by dsimp; omega))
      exact triHub_adj_not_twinKeep G ord hsub hzero hhub3' hadj hakeep
    · have : a = v3.1 := by rw [← ha_eq]; exact congrArg Subtype.val (congrArg e (Fin.ext h3))
      rw [this] at hda2; have h3deg : G.degree v3.1 = 3 := hhub3'.1; omega
  let c : V → Fin 4 := fun x =>
    if hx : inB G ord x then
      let i := (e.symm ⟨x, hx⟩).val
      if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 2 else 1
    else if htri : isTriLeaf G x then
      let v := Classical.choose htri.2
      let y := Classical.choose (Classical.choose_spec htri.2)
      if ord x < ord y then 0
      else if v = v0.1 then 2 else 3
    else 0
  -- Helper for triLeaf hub/partner in special case
  have htri_hub_eq : ∀ {x : V} (hx : isTriLeaf G x),
      let v := Classical.choose hx.2
      let y := Classical.choose (Classical.choose_spec hx.2)
      G.degree v = 3 ∧ G.Adj v x ∧ G.Adj x y ∧ G.Adj y v ∧
      G.neighborFinset x = {v, y} ∧ G.neighborFinset y = {v, x} ∧
      isTriLeaf G y ∧ (v = v0.1 ∨ v = v3.1) := by
    intro x hx
    have hspec' := Classical.choose_spec (Classical.choose_spec hx.2)
    rcases hspec' with ⟨hv3, hvx, hxy, hyv⟩
    have hinfo := triLeaf_info G hsub hzero hv3 hvx hxy hyv
    have hvB : inB G ord (Classical.choose hx.2) := inB_of_deg_three G ord hv3
    have hvhub : isTriHub G (Classical.choose hx.2) := ⟨hv3, x, _, hvx, hxy, hyv⟩
    let iv := e.symm ⟨_, hvB⟩
    have hv_eq : (e iv).1 = Classical.choose hx.2 := congrArg Subtype.val (e.apply_symm_apply ⟨_, hvB⟩)
    have hiv := htri_end iv (by rwa [hv_eq])
    refine ⟨hv3, hvx, hxy, hyv, hinfo.2.2.1, hinfo.2.2.2.1, hinfo.2.2.2.2.2, ?_⟩
    rcases hiv with h0 | h3
    · left; rw [← hv_eq]; exact congrArg Subtype.val (congrArg e (Fin.ext h0))
    · right; rw [← hv_eq]; exact congrArg Subtype.val (congrArg e (Fin.ext (by dsimp; omega)))
  -- Helper: unique partner of a triLeaf
  have htri_partner_unique : ∀ {x v y : V} (hx : isTriLeaf G x),
      G.degree v = 3 → G.Adj v x → G.Adj x y → G.Adj y v →
      Classical.choose hx.2 = v ∧ Classical.choose (Classical.choose_spec hx.2) = y := by
    intro x v y hx hv3 hvx hxy hyv
    have h1 := htri_hub_eq hx
    have hinfo := triLeaf_info G hsub hzero hv3 hvx hxy hyv
    have hveq : Classical.choose hx.2 = v := by
      have hmem : Classical.choose hx.2 ∈ ({v, y} : Finset V) := by
        rw [← hinfo.2.2.1, mem_neighborFinset]; exact h1.2.1.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact h
      · exfalso; have h1d := h1.1; rw [h] at h1d; omega
    refine ⟨hveq, ?_⟩
    have hmem : Classical.choose (Classical.choose_spec hx.2) ∈ ({v, y} : Finset V) := by
      rw [← hinfo.2.2.1, mem_neighborFinset]; exact h1.2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exfalso; have hadj := h1.2.2.2.1; rw [h, hveq] at hadj; exact hadj.ne rfl
    · exact h
  have hnv0 : ∀ w, G.Adj v0.1 w → w = v1.1 ∨ isTriLeaf G w := by
    intro w hw
    by_cases hwB : inB G ord w
    · left
      have h' := (he ⟨0, by omega⟩ (e.symm ⟨w, hwB⟩)).mp (by change G.Adj (e ⟨0, by omega⟩).1 (e (e.symm ⟨w, hwB⟩)).1; rw [e.apply_symm_apply]; exact hw)
      have hi1 : e.symm ⟨w, hwB⟩ = ⟨1, by omega⟩ := Fin.ext (by dsimp at h' ⊢; omega)
      have := congrArg (fun k => (e k).1) hi1
      simpa [v1] using this
    · right; unfold inB at hwB; exact Or.resolve_right (by tauto) (hno_drop w)
  have hnv3 : ∀ w, G.Adj v3.1 w → w = v2.1 ∨ isTriLeaf G w := by
    intro w hw
    by_cases hwB : inB G ord w
    · left
      have h' := (he ⟨3, by omega⟩ (e.symm ⟨w, hwB⟩)).mp (by change G.Adj (e ⟨3, by omega⟩).1 (e (e.symm ⟨w, hwB⟩)).1; rw [e.apply_symm_apply]; exact hw)
      have hi2 : e.symm ⟨w, hwB⟩ = ⟨2, by omega⟩ := Fin.ext (by dsimp at h' ⊢; omega)
      have := congrArg (fun k => (e k).1) hi2
      simpa [v2] using this
    · right; unfold inB at hwB; exact Or.resolve_right (by tauto) (hno_drop w)
  refine ⟨c, fun u w huw hceq => ?_⟩
  -- Determine colors of u, w
  by_cases hc0 : c u = 0
  · simp only [hc0, ↓reduceIte]
    apply one_lt_edist_of_not_adj G huw
    intro hadj
    by_cases huB : inB G ord u
    · have hu1 : u = v1.1 := by
        have hc' : c u = 0 := hc0
        dsimp [c] at hc'; simp only [huB, ↓reduceDIte] at hc'
        split_ifs at hc' with h0 h1 h2
        · contradiction
        · have : e.symm ⟨u, huB⟩ = ⟨1, by omega⟩ := Fin.ext h1
          have := congrArg (fun k => (e k).1) this; simpa [v1] using this
        · contradiction
        · contradiction
      subst hu1
      by_cases hwB : inB G ord w
      · have h' := (he ⟨1, by omega⟩ (e.symm ⟨w, hwB⟩)).mp (by change G.Adj (e ⟨1, by omega⟩).1 (e (e.symm ⟨w, hwB⟩)).1; rw [e.apply_symm_apply]; exact hadj)
        have hcw : c w = 0 := hceq.symm.trans hc0
        dsimp [c] at hcw; simp only [hwB, ↓reduceDIte] at hcw
        split_ifs at hcw with h0 h1 h2
        · contradiction
        · dsimp at h'; omega
        · contradiction
        · contradiction
      · have hwtri : isTriLeaf G w := Or.resolve_right (by unfold inB at hwB; tauto) (hno_drop w)
        have hwi := htri_hub_eq hwtri
        have hv1mem : v1.1 ∈ ({Classical.choose hwtri.2, Classical.choose (Classical.choose_spec hwtri.2)} : Finset V) := by
          rw [← hwi.2.2.2.2.1, mem_neighborFinset]; exact hadj.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1mem
        rcases hv1mem with heq | heq
        · rcases hwi.2.2.2.2.2.2.2 with h0 | h3
          · rw [h0] at heq; have := e.injective (Subtype.ext heq); simp at this
          · rw [h3] at heq; have := e.injective (Subtype.ext heq); simp at this
        · exact v1.2.1 (by rw [heq]; exact hwi.2.2.2.2.2.2.1)
    · have hutri : isTriLeaf G u := Or.resolve_right (by unfold inB at huB; tauto) (hno_drop u)
      have hui := htri_hub_eq hutri
      have hord_u : ord u < ord (Classical.choose (Classical.choose_spec hutri.2)) := by
        have hc' : c u = 0 := hc0
        dsimp [c] at hc'; simp only [huB, hutri, ↓reduceDIte] at hc'
        split_ifs at hc' with h1 h2
        · exact h1
        · contradiction
        · contradiction
      have hwmem : w ∈ ({Classical.choose hutri.2, Classical.choose (Classical.choose_spec hutri.2)} : Finset V) := by
        rw [← hui.2.2.2.2.1, mem_neighborFinset]; exact hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with rfl | rfl
      · have hcw : c (Classical.choose hutri.2) = 0 := hceq.symm.trans hc0
        rcases hui.2.2.2.2.2.2.2 with h0 | h3
        · rw [h0] at hcw; dsimp [c] at hcw; simp [v0.2, v0] at hcw
        · rw [h3] at hcw; dsimp [c] at hcw; simp [v3.2, v3] at hcw
      · have hwtri : isTriLeaf G (Classical.choose (Classical.choose_spec hutri.2)) := hui.2.2.2.2.2.2.1
        have hcw : c (Classical.choose (Classical.choose_spec hutri.2)) = 0 := hceq.symm.trans hc0
        have hwB : ¬ inB G ord (Classical.choose (Classical.choose_spec hutri.2)) := fun h => h.1 hwtri
        have hp := htri_partner_unique hwtri hui.1 hui.2.2.2.1.symm hui.2.2.1.symm hui.2.1.symm
        dsimp [c] at hcw; simp only [hwB, hwtri, ↓reduceDIte, hp.2] at hcw
        split_ifs at hcw with hlt _
        · exact lt_asymm hord_u hlt
        · contradiction
        · contradiction
  · by_cases hc3 : c u = 3
    · exfalso
      -- Color 3 only occurs on the unique larger triLeaf of v3
      have hc3_char : ∀ z, c z = 3 → ∃ hzt : isTriLeaf G z,
          Classical.choose hzt.2 = v3.1 ∧ ¬ ord z < ord (Classical.choose (Classical.choose_spec hzt.2)) := by
        intro z hz
        by_cases hzB : inB G ord z
        · dsimp [c] at hz; simp only [hzB, ↓reduceDIte] at hz; split_ifs at hz <;> contradiction
        · have hzt : isTriLeaf G z := Or.resolve_right (by unfold inB at hzB; tauto) (hno_drop z)
          dsimp [c] at hz; simp only [hzB, hzt, ↓reduceDIte] at hz
          split_ifs at hz with h1 h2
          · contradiction
          · contradiction
          · have hzi := htri_hub_eq hzt
            exact ⟨hzt, Or.resolve_left hzi.2.2.2.2.2.2.2 h2, h1⟩
      obtain ⟨hut, hu_hub, hu_nlt⟩ := hc3_char u hc3
      obtain ⟨hwt, hw_hub, hw_nlt⟩ := hc3_char w (hceq.symm.trans hc3)
      have hui := htri_hub_eq hut
      have hwi := htri_hub_eq hwt
      have hui_deg := hui.1; have hui_vx : G.Adj v3.1 u := hu_hub ▸ hui.2.1
      have hui_xy := hui.2.2.1; have hui_yv : G.Adj (Classical.choose (Classical.choose_spec hut.2)) v3.1 := hu_hub ▸ hui.2.2.2.1
      have hwi_vx : G.Adj v3.1 w := hw_hub ▸ hwi.2.1
      have hnv3_eq : G.neighborFinset v3.1 = {u, Classical.choose (Classical.choose_spec hut.2), v2.1} := by
        have h23 : G.Adj v3.1 v2.1 := (he ⟨3, by omega⟩ ⟨2, by omega⟩).mpr (Or.inr rfl)
        have huv2 : u ≠ v2.1 := by rintro rfl; exact v2.2.1 hut
        have hyv2 : Classical.choose (Classical.choose_spec hut.2) ≠ v2.1 := by
          rintro h; exact v2.2.1 (by rw [← h]; exact hui.2.2.2.2.2.2.1)
        exact neighborFinset_eq_triple_of_deg_eq_three G hhub3'.1 hui_xy.ne huv2 hyv2 hui_vx hui_yv.symm h23
      have hwmem : w ∈ ({u, Classical.choose (Classical.choose_spec hut.2), v2.1} : Finset V) := by
        rw [← hnv3_eq, mem_neighborFinset]; exact hwi_vx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with rfl | hwy | rfl
      · exact huw rfl
      · have hp := htri_partner_unique hwt hhub3'.1 (by rw [hwy]; exact hui_yv.symm)
          (by rw [hwy]; exact hui_xy.symm) hui_vx.symm
        rw [hp.2] at hw_nlt
        have hne_ord := ord.injective.ne huw
        rcases lt_or_gt_of_ne hne_ord with hlt | hgt
        · exact hu_nlt (hwy ▸ hlt)
        · exact hw_nlt hgt
      · exact v2.2.1 hwt
    · -- c u = 1 or c u = 2
      simp only [hc0, hc3, ↓reduceIte]
      by_cases hc1 : c u = 1
      · -- Color 1 ONLY occurs at v0 and v3!
        have hc1_char : ∀ z, c z = 1 → z = v0.1 ∨ z = v3.1 := by
          intro z hz
          by_cases hzB : inB G ord z
          · dsimp [c] at hz; simp only [hzB, ↓reduceDIte] at hz
            split_ifs at hz with h0 h1 h2
            · left
              have : e.symm ⟨z, hzB⟩ = ⟨0, by omega⟩ := Fin.ext h0
              have := congrArg (fun k => (e k).1) this; simpa [v0] using this
            · contradiction
            · contradiction
            · right
              have h3 : (e.symm ⟨z, hzB⟩).val = 3 := by omega
              have : e.symm ⟨z, hzB⟩ = ⟨3, by omega⟩ := Fin.ext h3
              have := congrArg (fun k => (e k).1) this; simpa [v3] using this
          · have hzt : isTriLeaf G z := Or.resolve_right (by unfold inB at hzB; tauto) (hno_drop z)
            dsimp [c] at hz; simp only [hzB, hzt, ↓reduceDIte] at hz
            split_ifs at hz <;> contradiction
        have hu13 := hc1_char u hc1
        have hw13 := hc1_char w (hceq.symm.trans hc1)
        have hpair : (u = v0.1 ∧ w = v3.1) ∨ (u = v3.1 ∧ w = v0.1) := by
          rcases hu13 with rfl | rfl <;> rcases hw13 with rfl | rfl
          · exact absurd rfl huw
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl huw
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hle := hpath_dist v0 v3
          simp [v0, v3] at hle
          exact lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) hle
        · have hle := hpath_dist v3 v0
          simp [v0, v3] at hle
          exact lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) hle
      · -- Color 2 ONLY occurs at v2 and the larger triLeaf of v0!
        have hc2 : c u = 2 := by
          have hlt := (c u).isLt
          have h0 : (c u).val ≠ 0 := fun h => hc0 (Fin.ext h)
          have h1 : (c u).val ≠ 1 := fun h => hc1 (Fin.ext h)
          have h3 : (c u).val ≠ 3 := fun h => hc3 (Fin.ext h)
          exact Fin.ext (by omega)
        have hc2_char : ∀ z, c z = 2 → z = v2.1 ∨ (∃ hzt : isTriLeaf G z,
            Classical.choose hzt.2 = v0.1 ∧ ¬ ord z < ord (Classical.choose (Classical.choose_spec hzt.2))) := by
          intro z hz
          by_cases hzB : inB G ord z
          · dsimp [c] at hz; simp only [hzB, ↓reduceDIte] at hz
            split_ifs at hz with h0 h1 h2
            · contradiction
            · contradiction
            · left
              have : e.symm ⟨z, hzB⟩ = ⟨2, by omega⟩ := Fin.ext h2
              have := congrArg (fun k => (e k).1) this; simpa [v2] using this
            · contradiction
          · have hzt : isTriLeaf G z := Or.resolve_right (by unfold inB at hzB; tauto) (hno_drop z)
            dsimp [c] at hz; simp only [hzB, hzt, ↓reduceDIte] at hz
            split_ifs at hz with h1 h2
            · contradiction
            · right; exact ⟨hzt, h2, h1⟩
            · contradiction
        -- At most one triLeaf of v0 has color 2, and its distance to v2 is > 2!
        have hdist_tri0_v2 : ∀ z (hzt : isTriLeaf G z), Classical.choose hzt.2 = v0.1 →
            (2 : ℕ∞) < G.edist z v2.1 := by
          intro z hzt hz0
          have hzi := htri_hub_eq hzt
          have hzi_nz : G.neighborFinset z = {v0.1, Classical.choose (Classical.choose_spec hzt.2)} := hz0 ▸ hzi.2.2.2.2.1
          have hzi_ny : G.neighborFinset (Classical.choose (Classical.choose_spec hzt.2)) = {v0.1, z} := hz0 ▸ hzi.2.2.2.2.2.1
          have hne : z ≠ v2.1 := by rintro rfl; exact v2.2.1 hzt
          apply two_lt_edist_of_no_short_path G hne
          · intro hadj
            have hv2mem : v2.1 ∈ ({v0.1, Classical.choose (Classical.choose_spec hzt.2)} : Finset V) := by
              rw [← hzi_nz, mem_neighborFinset]; exact hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv2mem
            rcases hv2mem with heq | heq
            · have := e.injective (Subtype.ext heq); simp at this
            · exact v2.2.1 (by rw [heq]; exact hzi.2.2.2.2.2.2.1)
          · rintro p ⟨hzp, hp2⟩
            have hpmem : p ∈ ({v0.1, Classical.choose (Classical.choose_spec hzt.2)} : Finset V) := by
              rw [← hzi_nz, mem_neighborFinset]; exact hzp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpmem
            rcases hpmem with rfl | rfl
            · have h' := (he ⟨0, by omega⟩ ⟨2, by omega⟩).mp (by change G.Adj v0.1 v2.1; exact hp2)
              dsimp at h'; omega
            · have hv2mem : v2.1 ∈ ({v0.1, z} : Finset V) := by
                rw [← hzi_ny, mem_neighborFinset]; exact hp2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv2mem
              rcases hv2mem with heq | heq
              · have := e.injective (Subtype.ext heq); simp at this
              · exact v2.2.1 (by rw [heq]; exact hzt)
        rcases hc2_char u hc2 with rfl | ⟨hut, hu0, hu_nlt⟩
        · rcases hc2_char w (hceq.symm.trans hc2) with rfl | ⟨hwt, hw0, _⟩
          · exact absurd rfl huw
          · rw [SimpleGraph.edist_comm]; exact hdist_tri0_v2 w hwt hw0
        · rcases hc2_char w (hceq.symm.trans hc2) with rfl | ⟨hwt, hw0, hw_nlt⟩
          · exact hdist_tri0_v2 u hut hu0
          · exfalso
            have hui := htri_hub_eq hut
            have hwi := htri_hub_eq hwt
            have hui_vx : G.Adj v0.1 u := hu0 ▸ hui.2.1
            have hui_xy := hui.2.2.1
            have hui_yv : G.Adj (Classical.choose (Classical.choose_spec hut.2)) v0.1 := hu0 ▸ hui.2.2.2.1
            have hwi_vx : G.Adj v0.1 w := hw0 ▸ hwi.2.1
            have h01 : G.Adj v0.1 v1.1 := (he ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl)
            have huv1 : u ≠ v1.1 := by rintro rfl; exact v1.2.1 hut
            have hyv1 : Classical.choose (Classical.choose_spec hut.2) ≠ v1.1 := by
              rintro h; exact v1.2.1 (by rw [← h]; exact hui.2.2.2.2.2.2.1)
            have hnv0_eq : G.neighborFinset v0.1 = {u, Classical.choose (Classical.choose_spec hut.2), v1.1} :=
              neighborFinset_eq_triple_of_deg_eq_three G hhub0.1 hui_xy.ne huv1 hyv1 hui_vx hui_yv.symm h01
            have hwmem : w ∈ ({u, Classical.choose (Classical.choose_spec hut.2), v1.1} : Finset V) := by
              rw [← hnv0_eq, mem_neighborFinset]; exact hwi_vx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
            rcases hwmem with rfl | hwy | rfl
            · exact huw rfl
            · have hp := htri_partner_unique hwt hhub0.1 (by rw [hwy]; exact hui_yv.symm)
                (by rw [hwy]; exact hui_xy.symm) hui_vx.symm
              rw [hp.2] at hw_nlt
              rcases lt_or_gt_of_ne (ord.injective.ne huw) with hlt | hgt
              · exact hu_nlt (hwy ▸ hlt)
              · exact hw_nlt hgt
            · exact v1.2.1 hwt


private lemma color_path_normal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (hK23 : ¬ ∃ u v, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧ G.neighborFinset u = G.neighborFinset v)
    (ord : V ≃ Fin (Fintype.card V))
    [DecidablePred (inB G ord)]
    (e : Fin (Fintype.card {z : V // inB G ord z}) ≃ {z : V // inB G ord z})
    (he : ∀ i j : Fin (Fintype.card {z : V // inB G ord z}),
      (G.induce {z : V | inB G ord z}).Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (hm_pos : 0 < Fintype.card {z : V // inB G ord z})
    (htri_end : ∀ i : Fin (Fintype.card {z : V // inB G ord z}),
      isTriHub G (e i).1 → i.val = 0 ∨ i.val + 1 = Fintype.card {z : V // inB G ord z})
    (hpath_dist : ∀ u v : {z : V // inB G ord z},
      (((e.symm u).val : ℤ) - (e.symm v).val).natAbs ≤ G.edist u.1 v.1)
    (hspec : ¬ (Fintype.card {z : V // inB G ord z} = 4 ∧
      isTriHub G (e ⟨0, hm_pos⟩).1 ∧
      isTriHub G (e ⟨Fintype.card {z : V // inB G ord z} - 1, by omega⟩).1)) :
    ∃ color : V → Fin 4,
      ∀ u v, u ≠ v → color u = color v →
        (if color u = 0 then (1 : ℕ∞) else if color u = 3 then 4 else 2) < G.edist u v := by
  classical
  let B := {z : V // inB G ord z}
  let m := Fintype.card {z : V // inB G ord z}
  let S : Fin m → Bool := fun i =>
    decide (isTwinKeep G ord (e i).1 ∨
      (i.val = 1 ∧ isTriHub G (e ⟨0, hm_pos⟩).1) ∨
      (i.val + 2 = m ∧ isTriHub G (e ⟨m - 1, by omega⟩).1))
  have hS_ind : ∀ i : Fin m, (hi : i.val + 1 < m) → ¬ (S i = true ∧ S ⟨i.val + 1, hi⟩ = true) := by
    intro i hi ⟨h1, h2⟩
    simp only [S, decide_eq_true_eq] at h1 h2
    have hadj_i : G.Adj (e i).1 (e ⟨i.val + 1, hi⟩).1 := (he i ⟨i.val + 1, hi⟩).mpr (Or.inl rfl)
    rcases h1 with hk1 | ⟨hi1, hhub0⟩ | ⟨him2, hhubL⟩
    · rcases h2 with hk2 | ⟨hi0, hhub0⟩ | ⟨him3, hhubL⟩
      · exact twinKeep_not_adj G ord hk1 hk2 hadj_i
      · have : i.val + 1 = 1 := hi0
        have hi0' : i = ⟨0, hm_pos⟩ := Fin.ext (by dsimp; omega)
        rw [hi0'] at hk1
        obtain ⟨_, ⟨_, hda2, _, _, _⟩, _⟩ := hk1
        have := hhub0.1; omega
      · have hadjL : G.Adj (e ⟨m - 1, by omega⟩).1 (e ⟨i.val + 1, hi⟩).1 :=
          (he ⟨m - 1, by omega⟩ ⟨i.val + 1, hi⟩).mpr (Or.inr (by have : i.val + 1 + 2 = m := him3; dsimp; omega))
        exact triHub_adj_not_adj_twinKeep G ord hsub hzero hhubL hadjL hk1 hadj_i.symm
    · rcases h2 with hk2 | ⟨hi0, _⟩ | ⟨him3, hhubL⟩
      · have hadj0 : G.Adj (e ⟨0, hm_pos⟩).1 (e i).1 :=
          (he ⟨0, hm_pos⟩ i).mpr (Or.inl (by dsimp; omega))
        exact triHub_adj_not_adj_twinKeep G ord hsub hzero hhub0 hadj0 hk2 hadj_i
      · have : i.val + 1 = 1 := hi0; omega
      · have : i.val + 1 + 2 = m := him3
        exact hspec ⟨by omega, hhub0, hhubL⟩
    · rcases h2 with hk2 | ⟨hi0, hhub0⟩ | ⟨him3, _⟩
      · have heqL : (⟨i.val + 1, hi⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heqL] at hk2
        obtain ⟨_, ⟨_, hda2, _, _, _⟩, _⟩ := hk2
        have := hhubL.1; omega
      · have : i.val + 1 = 1 := hi0
        have hadj0L : G.Adj (e ⟨0, hm_pos⟩).1 (e ⟨m - 1, by omega⟩).1 :=
          (he ⟨0, hm_pos⟩ ⟨m - 1, by omega⟩).mpr (Or.inl (by dsimp; omega))
        exact hzero _ _ hadj0L hhub0.1 hhubL.1
      · have : i.val + 1 + 2 = m := him3; omega
  obtain ⟨cB, hcBS, hcBne3, hcBd⟩ := color_fin_path S hS_ind
  -- Helper: if v = e 0 is triHub, then m >= 2 and cB 1 = 0 and cB 0 != 0
  have hhub0_nb : isTriHub G (e ⟨0, hm_pos⟩).1 →
      ∃ h1 : 1 < m, cB ⟨1, h1⟩ = 0 ∧ cB ⟨0, hm_pos⟩ ≠ 0 := by
    intro hhub0
    obtain ⟨u, huB, h0u⟩ := triHub_has_B_neighbor G ord hsub hzero hhub0
    have h' := (he ⟨0, hm_pos⟩ (e.symm ⟨u, huB⟩)).mp (by change G.Adj (e ⟨0, hm_pos⟩).1 (e (e.symm ⟨u, huB⟩)).1; rw [e.apply_symm_apply]; exact h0u)
    have hm2 : 1 < m := by dsimp at h'; omega
    have hS1 : S ⟨1, hm2⟩ = true := by simp [S, hhub0]
    have hc1 : cB ⟨1, hm2⟩ = 0 := hcBS ⟨1, hm2⟩ hS1
    have hc0 : cB ⟨0, hm_pos⟩ ≠ 0 := by
      intro h0
      have hd := hcBd ⟨0, hm_pos⟩ ⟨1, hm2⟩ (by intro h; simp at h) (h0.trans hc1.symm)
      simp [h0] at hd
    exact ⟨hm2, hc1, hc0⟩
  have hhubL_nb : isTriHub G (e ⟨m - 1, by omega⟩).1 →
      ∃ h2 : 2 ≤ m, cB ⟨m - 2, by omega⟩ = 0 ∧ cB ⟨m - 1, by omega⟩ ≠ 0 := by
    intro hhubL
    obtain ⟨u, huB, hLu⟩ := triHub_has_B_neighbor G ord hsub hzero hhubL
    have h' := (he ⟨m - 1, by omega⟩ (e.symm ⟨u, huB⟩)).mp (by change G.Adj (e ⟨m - 1, by omega⟩).1 (e (e.symm ⟨u, huB⟩)).1; rw [e.apply_symm_apply]; exact hLu)
    have hm2 : 2 ≤ m := by dsimp at h'; omega
    have hS2 : S ⟨m - 2, by omega⟩ = true := by simp [S, hhubL]; omega
    have hc2 : cB ⟨m - 2, by omega⟩ = 0 := hcBS ⟨m - 2, by omega⟩ hS2
    have hcL : cB ⟨m - 1, by omega⟩ ≠ 0 := by
      intro hL
      have hd := hcBd ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (hc2.trans hL.symm)
      simp [hc2] at hd; omega
    exact ⟨hm2, hc2, hcL⟩
  let c : V → Fin 4 := fun x =>
    if hx : inB G ord x then cB (e.symm ⟨x, hx⟩)
    else if htri : isTriLeaf G x then
      let v := Classical.choose htri.2
      let y := Classical.choose (Classical.choose_spec htri.2)
      if ord x < ord y then 0
      else if cB (e.symm ⟨v, inB_of_deg_three G ord (Classical.choose_spec (Classical.choose_spec htri.2)).1⟩) = 1
           then 2 else 1
    else 0
  have hc_ne3 : ∀ x : V, c x ≠ 3 := by
    intro x; dsimp [c]
    split_ifs with hx htri hord hc1
    · exact hcBne3 _
    · decide
    · decide
    · decide
    · decide
  have htri_hub_info : ∀ {x : V} (hx : isTriLeaf G x),
      let v := Classical.choose hx.2
      let y := Classical.choose (Classical.choose_spec hx.2)
      let hvB : inB G ord v := inB_of_deg_three G ord (Classical.choose_spec (Classical.choose_spec hx.2)).1
      G.degree v = 3 ∧ G.Adj v x ∧ G.Adj x y ∧ G.Adj y v ∧
      G.neighborFinset x = {v, y} ∧ G.neighborFinset y = {v, x} ∧
      isTriLeaf G y ∧ c v ≠ 0 ∧ (∀ w, G.Adj v w → w ≠ x → w ≠ y → c w = 0) := by
    intro x hx
    have hspec' := Classical.choose_spec (Classical.choose_spec hx.2)
    rcases hspec' with ⟨hv3, hvx, hxy, hyv⟩
    have hinfo := triLeaf_info G hsub hzero hv3 hvx hxy hyv
    have hvB : inB G ord (Classical.choose hx.2) := inB_of_deg_three G ord hv3
    let iv := e.symm ⟨_, hvB⟩
    have hv_eq : (e iv).1 = Classical.choose hx.2 := congrArg Subtype.val (e.apply_symm_apply ⟨_, hvB⟩)
    have hvhub : isTriHub G (e iv).1 := by rw [hv_eq]; exact ⟨hv3, x, _, hvx, hxy, hyv⟩
    have hiv := htri_end iv hvhub
    have hcv_eq : c (Classical.choose hx.2) = cB iv := by dsimp only [c, iv]; simp only [hvB, ↓reduceDIte]
    have hcv_ne0 : c (Classical.choose hx.2) ≠ 0 := by
      rw [hcv_eq]
      rcases hiv with h0 | hL
      · have hiv0 : iv = ⟨0, hm_pos⟩ := Fin.ext h0
        rw [hiv0]; exact (hhub0_nb (by rwa [← hiv0])).2.2
      · have hivL : iv = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hivL]; exact (hhubL_nb (by rwa [← hivL])).2.2
    refine ⟨hv3, hvx, hxy, hyv, hinfo.2.2.1, hinfo.2.2.2.1, hinfo.2.2.2.2.2, hcv_ne0, ?_⟩
    intro w hvw hwx hwy
    let y := Classical.choose (Classical.choose_spec hx.2)
    obtain ⟨u, huB, hvu⟩ := triHub_has_B_neighbor G ord hsub hzero ⟨hv3, x, y, hvx, hxy, hyv⟩
    have hux : u ≠ x := by rintro rfl; exact huB.1 hinfo.2.2.2.2.1
    have huy : u ≠ y := by rintro rfl; exact huB.1 hinfo.2.2.2.2.2
    have hnv : G.neighborFinset (Classical.choose hx.2) = {x, y, u} :=
      neighborFinset_eq_triple_of_deg_eq_three G hv3 hxy.ne hux.symm huy.symm hvx hyv.symm hvu
    have hwmem : w ∈ ({x, y, u} : Finset V) := by rw [← hnv, mem_neighborFinset]; exact hvw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
    have hwu : w = u := by
      rcases hwmem with rfl | rfl | rfl
      · exact absurd rfl hwx
      · exact absurd rfl hwy
      · rfl
    subst hwu
    have hcu : c w = cB (e.symm ⟨w, huB⟩) := by dsimp only [c]; simp only [huB, ↓reduceDIte]
    rw [hcu]
    have h' := (he iv (e.symm ⟨w, huB⟩)).mp (by change G.Adj (e iv).1 (e (e.symm ⟨w, huB⟩)).1; rw [hv_eq, e.apply_symm_apply]; exact hvw)
    rcases hiv with h0 | hL
    · have hiv0 : iv = ⟨0, hm_pos⟩ := Fin.ext h0
      obtain ⟨h1, hc1, _⟩ := hhub0_nb (by rwa [← hiv0])
      have hw1 : e.symm ⟨w, huB⟩ = ⟨1, h1⟩ := Fin.ext (by dsimp; omega)
      rw [hw1]; exact hc1
    · have hivL : iv = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      obtain ⟨h2, hc2, _⟩ := hhubL_nb (by rwa [← hivL])
      have hw2 : e.symm ⟨w, huB⟩ = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hw2]; exact hc2
  have htri_partner_unique : ∀ {x v y : V} (hx : isTriLeaf G x),
      G.degree v = 3 → G.Adj v x → G.Adj x y → G.Adj y v →
      Classical.choose hx.2 = v ∧ Classical.choose (Classical.choose_spec hx.2) = y := by
    intro x v y hx hv3 hvx hxy hyv
    have h1 := htri_hub_info hx
    have hinfo := triLeaf_info G hsub hzero hv3 hvx hxy hyv
    have hveq : Classical.choose hx.2 = v := by
      have hmem : Classical.choose hx.2 ∈ ({v, y} : Finset V) := by
        rw [← hinfo.2.2.1, mem_neighborFinset]; exact h1.2.1.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact h
      · exfalso; have h1d := h1.1; rw [h] at h1d; omega
    refine ⟨hveq, ?_⟩
    have hmem : Classical.choose (Classical.choose_spec hx.2) ∈ ({v, y} : Finset V) := by
      rw [← hinfo.2.2.1, mem_neighborFinset]; exact h1.2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exfalso; have hadj := h1.2.2.2.1; rw [h, hveq] at hadj; exact hadj.ne rfl
    · exact h
  -- Helper: if isTwinDrop z, its neighbors are all in B and none have color 0
  have hdrop_nb_ne0 : ∀ {z w : V}, isTwinDrop G ord z → G.Adj z w → c w ≠ 0 := by
    intro z w ⟨a, haz, hlt⟩ hzw
    have hakeep : isTwinKeep G ord a := ⟨z, haz, hlt⟩
    have haB : inB G ord a := inB_of_twinKeep G ord hsub hzero hK23 hakeep
    have haw : G.Adj a w := (haz.2.2.2.2 w).mpr hzw
    have hwB : inB G ord w := by
      refine ⟨?_, ?_⟩
      · intro hwtri
        rcases hwtri with ⟨_, v, y, hv, hvw, hwy, hyv⟩
        have hinfo := triLeaf_info G hsub hzero hv hvw hwy hyv
        have hamem : a ∈ ({v, y} : Finset V) := by rw [← hinfo.2.2.1, mem_neighborFinset]; exact haw.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hamem
        rcases hamem with rfl | rfl
        · have := haz.2.1; omega
        · exact not_triLeaf_and_twin G hsub hzero hinfo.2.2.2.2.2 (twin_symm G haz)
      · rintro ⟨a2, ha2w, hlt2⟩
        have ha2keep : isTwinKeep G ord a2 := ⟨w, ha2w, hlt2⟩
        have haa2 : G.Adj a a2 := ((ha2w.2.2.2.2 a).mpr haw.symm).symm
        exact twinKeep_not_adj G ord hakeep ha2keep haa2
    have hSa : S (e.symm ⟨a, haB⟩) = true := by
      simp only [S, decide_eq_true_eq]; left
      rwa [show (e (e.symm ⟨a, haB⟩)).1 = a from congrArg Subtype.val (e.apply_symm_apply _)]
    have hca : cB (e.symm ⟨a, haB⟩) = 0 := hcBS _ hSa
    intro hcw0
    have hcwB : cB (e.symm ⟨w, hwB⟩) = 0 := by dsimp only [c] at hcw0; simp only [hwB, ↓reduceDIte] at hcw0; exact hcw0
    have hne : e.symm ⟨a, haB⟩ ≠ e.symm ⟨w, hwB⟩ := by
      intro h; have := congrArg (fun k => (e k).1) h
      simp at this; exact haw.ne this
    have h' := (he (e.symm ⟨a, haB⟩) (e.symm ⟨w, hwB⟩)).mp (by change G.Adj (e (e.symm ⟨a, haB⟩)).1 (e (e.symm ⟨w, hwB⟩)).1; rw [e.apply_symm_apply, e.apply_symm_apply]; exact haw)
    have hd := hcBd (e.symm ⟨a, haB⟩) (e.symm ⟨w, hwB⟩) hne (hca.trans hcwB.symm)
    simp [hca] at hd; omega
  -- Now verify the (1, 2, 2, 4) packing condition for all u != w!
  refine ⟨c, fun u w huw hceq => ?_⟩
  by_cases hc0 : c u = 0
  · simp only [hc0, ↓reduceIte]
    apply one_lt_edist_of_not_adj G huw
    intro hadj
    by_cases huB : inB G ord u
    · by_cases hwB : inB G ord w
      · have hcuB : cB (e.symm ⟨u, huB⟩) = 0 := by dsimp only [c] at hc0; simp only [huB, ↓reduceDIte] at hc0; exact hc0
        have hcwB : cB (e.symm ⟨w, hwB⟩) = 0 := by have h := hceq.symm.trans hc0; dsimp only [c] at h; simp only [hwB, ↓reduceDIte] at h; exact h
        have hne : e.symm ⟨u, huB⟩ ≠ e.symm ⟨w, hwB⟩ := fun h => huw (by simpa using congrArg (fun k => (e k).1) h)
        have h' := (he (e.symm ⟨u, huB⟩) (e.symm ⟨w, hwB⟩)).mp (by change G.Adj (e (e.symm ⟨u, huB⟩)).1 (e (e.symm ⟨w, hwB⟩)).1; rw [e.apply_symm_apply, e.apply_symm_apply]; exact hadj)
        have hd := hcBd (e.symm ⟨u, huB⟩) (e.symm ⟨w, hwB⟩) hne (hcuB.trans hcwB.symm)
        simp [hcuB] at hd; omega
      · have hnot : isTriLeaf G w ∨ isTwinDrop G ord w := by unfold inB at hwB; tauto
        rcases hnot with hwtri | hwdrop
        · have hwi := htri_hub_info hwtri
          have humem : u ∈ ({Classical.choose hwtri.2, Classical.choose (Classical.choose_spec hwtri.2)} : Finset V) := by
            rw [← hwi.2.2.2.2.1, mem_neighborFinset]; exact hadj.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at humem
          rcases humem with rfl | rfl
          · exact hwi.2.2.2.2.2.2.2.1 hc0
          · exact huB.1 hwi.2.2.2.2.2.2.1
        · exact hdrop_nb_ne0 hwdrop hadj.symm hc0
    · have hnot : isTriLeaf G u ∨ isTwinDrop G ord u := by unfold inB at huB; tauto
      rcases hnot with hutri | hudrop
      · have hui := htri_hub_info hutri
        have hord_u : ord u < ord (Classical.choose (Classical.choose_spec hutri.2)) := by
          have hc' : c u = 0 := hc0
          dsimp [c] at hc'; simp only [huB, hutri, ↓reduceDIte] at hc'
          split_ifs at hc' with h1 _
          · exact h1
          · contradiction
          · contradiction
        have hwmem : w ∈ ({Classical.choose hutri.2, Classical.choose (Classical.choose_spec hutri.2)} : Finset V) := by
          rw [← hui.2.2.2.2.1, mem_neighborFinset]; exact hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
        rcases hwmem with rfl | rfl
        · exact hui.2.2.2.2.2.2.2.1 (hceq.symm.trans hc0)
        · have hwtri := hui.2.2.2.2.2.2.1
          have hcw0 : c (Classical.choose (Classical.choose_spec hutri.2)) = 0 := hceq.symm.trans hc0
          have hwB : ¬ inB G ord (Classical.choose (Classical.choose_spec hutri.2)) := fun h => h.1 hwtri
          have hp := htri_partner_unique hwtri hui.1 hui.2.2.2.1.symm hui.2.2.1.symm hui.2.1.symm
          dsimp [c] at hcw0; simp only [hwB, hwtri, ↓reduceDIte, hp.2] at hcw0
          split_ifs at hcw0 with hlt _
          · exact lt_asymm hord_u hlt
          · contradiction
          · contradiction
      · exact hdrop_nb_ne0 hudrop hadj (hceq.symm.trans hc0)
  · have hc3 : c u ≠ 3 := hc_ne3 u
    simp only [hc0, hc3, ↓reduceIte]
    -- Helper: any triLeaf with c != 0 has no same-color vertex at dist <= 2!
    have htri_far : ∀ z p, z ≠ p → ¬ inB G ord z → isTriLeaf G z → c z ≠ 0 → c z = c p →
        (2 : ℕ∞) < G.edist z p := by
      intro z p hzp hzB hzt hcz0 hczp
      have hzi := htri_hub_info hzt
      have hord_z : ¬ ord z < ord (Classical.choose (Classical.choose_spec hzt.2)) := by
        intro hlt; apply hcz0; dsimp only [c]; simp only [hzB, hzt, hlt, ↓reduceDIte, ↓reduceIte]
      have hcy0 : c (Classical.choose (Classical.choose_spec hzt.2)) = 0 := by
        have hyt := hzi.2.2.2.2.2.2.1
        have hyB : ¬ inB G ord (Classical.choose (Classical.choose_spec hzt.2)) := fun h => h.1 hyt
        have hp := htri_partner_unique hyt hzi.1 hzi.2.2.2.1.symm hzi.2.2.1.symm hzi.2.1.symm
        have hlt : ord (Classical.choose (Classical.choose_spec hzt.2)) < ord z :=
          lt_of_le_of_ne (not_lt.mp hord_z) (ord.injective.ne hzi.2.2.1.ne.symm)
        dsimp only [c]; simp only [hyB, hyt, hp.2, hlt, ↓reduceDIte, ↓reduceIte]
      have hcz_ne_v : c z ≠ c (Classical.choose hzt.2) := by
        have hvB : inB G ord (Classical.choose hzt.2) := inB_of_deg_three G ord hzi.1
        have hcv_eq : c (Classical.choose hzt.2) = cB (e.symm ⟨_, hvB⟩) := by dsimp only [c]; simp only [hvB, ↓reduceDIte]
        have hcz_eq : c z = if cB (e.symm ⟨_, hvB⟩) = 1 then 2 else 1 := by
          dsimp only [c]; simp only [hzB, hzt, hord_z, ↓reduceDIte, ↓reduceIte]
        rw [hcv_eq, hcz_eq]
        split_ifs with h1
        · rw [h1]; decide
        · intro h; exact h1 h.symm
      apply two_lt_edist_of_no_short_path G hzp
      · intro hadj
        have hpmem : p ∈ ({Classical.choose hzt.2, Classical.choose (Classical.choose_spec hzt.2)} : Finset V) := by
          rw [← hzi.2.2.2.2.1, mem_neighborFinset]; exact hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpmem
        rcases hpmem with rfl | rfl
        · exact hcz_ne_v hczp
        · exact hcz0 (hczp.trans hcy0)
      · rintro q ⟨hzq, hqp⟩
        have hqmem : q ∈ ({Classical.choose hzt.2, Classical.choose (Classical.choose_spec hzt.2)} : Finset V) := by
          rw [← hzi.2.2.2.2.1, mem_neighborFinset]; exact hzq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
        rcases hqmem with rfl | rfl
        · by_cases hpy : p = Classical.choose (Classical.choose_spec hzt.2)
          · subst hpy; exact hcz0 (hczp.trans hcy0)
          · exact hcz0 (hczp.trans (hzi.2.2.2.2.2.2.2.2 p hqp hzp.symm hpy))
        · have hpmem : p ∈ ({Classical.choose hzt.2, z} : Finset V) := by
            rw [← hzi.2.2.2.2.2.1, mem_neighborFinset]; exact hqp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpmem
          rcases hpmem with rfl | rfl
          · exact hcz_ne_v hczp
          · exact hzp rfl
    by_cases huB : inB G ord u
    · by_cases hwB : inB G ord w
      · have hcuB : cB (e.symm ⟨u, huB⟩) = c u := by dsimp only [c]; simp only [huB, ↓reduceDIte]
        have hcwB : cB (e.symm ⟨w, hwB⟩) = c w := by dsimp only [c]; simp only [hwB, ↓reduceDIte]
        have hne : e.symm ⟨u, huB⟩ ≠ e.symm ⟨w, hwB⟩ := fun h => huw (by simpa using congrArg (fun k => (e k).1) h)
        have hd := hcBd (e.symm ⟨u, huB⟩) (e.symm ⟨w, hwB⟩) hne (hcuB.trans (hceq.trans hcwB.symm))
        simp only [hcuB, hc0, ↓reduceIte] at hd
        have hle := hpath_dist ⟨u, huB⟩ ⟨w, hwB⟩
        exact lt_of_lt_of_le (by exact_mod_cast hd) hle
      · have hwtri : isTriLeaf G w := by
          have hnot : isTriLeaf G w ∨ isTwinDrop G ord w := by unfold inB at hwB; tauto
          rcases hnot with h | h
          · exact h
          · exfalso; apply hc0; rw [hceq]
            have hnt : ¬ isTriLeaf G w := fun ht => let ⟨a, haw, _⟩ := h; not_triLeaf_and_twin G hsub hzero ht haw
            dsimp only [c]; simp only [hwB, hnt, ↓reduceDIte]
        rw [SimpleGraph.edist_comm]
        exact htri_far w u huw.symm hwB hwtri (by rwa [← hceq]) hceq.symm
    · have hutri : isTriLeaf G u := by
        have hnot : isTriLeaf G u ∨ isTwinDrop G ord u := by unfold inB at huB; tauto
        rcases hnot with h | h
        · exact h
        · exfalso; apply hc0
          have hnt : ¬ isTriLeaf G u := fun ht => let ⟨a, hau, _⟩ := h; not_triLeaf_and_twin G hsub hzero ht hau
          dsimp only [c]; simp only [huB, hnt, ↓reduceDIte]
      exact htri_far u w huw huB hutri hc0 hceq


private lemma color_cycle_8609 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (hK23 : ¬ ∃ u v, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧ G.neighborFinset u = G.neighborFinset v)
    (ord : V ≃ Fin (Fintype.card V))
    [DecidablePred (inB G ord)]
    (hm : 3 ≤ Fintype.card {z : V // inB G ord z})
    (e : Fin (Fintype.card {z : V // inB G ord z}) ≃ {z : V // inB G ord z})
    (he : ∀ i j : Fin (Fintype.card {z : V // inB G ord z}),
      (G.induce {z : V | inB G ord z}).Adj (e i) (e j) ↔
        (i.val + 1) % Fintype.card {z : V // inB G ord z} = j.val ∨
        (j.val + 1) % Fintype.card {z : V // inB G ord z} = i.val)
    (hHedist : ∀ u v : {z : V // inB G ord z},
      (G.induce {z : V | inB G ord z}).edist u v = G.edist u.1 v.1) :
    ∃ color : V → Fin 4,
      ∀ u v, u ≠ v → color u = color v →
        (if color u = 0 then (1 : ℕ∞) else if color u = 3 then 4 else 2) < G.edist u v := by
  classical
  let B := {z : V // inB G ord z}
  let H : SimpleGraph B := G.induce {z : V | inB G ord z}
  let m := Fintype.card {z : V // inB G ord z}
  have hno_triLeaf : ∀ x : V, ¬ isTriLeaf G x := by
    rintro x ⟨_, v, y, hv3, hvx, hxy, hyv⟩
    have hvB : inB G ord v := inB_of_deg_three G ord hv3
    have hd1 : H.degree ⟨v, hvB⟩ ≤ 1 := H_deg_le_one_of_triHub G ord hsub hzero ⟨v, hvB⟩ ⟨hv3, x, y, hvx, hxy, hyv⟩
    let iv := e.symm ⟨v, hvB⟩
    let iP : Fin m := ⟨(iv.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    let iN : Fin m := ⟨(iv.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hnePN : e iP ≠ e iN := by
      intro h; have heq := congrArg Fin.val (e.injective h)
      dsimp [iP, iN] at heq
      have hiv := iv.isLt
      by_cases h0 : iv.val = 0
      · rw [h0] at heq
        have e1 : (0 + m - 1) % m = m - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have e2 : (0 + 1) % m = 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
        omega
      · have e1 : (iv.val + m - 1) % m = iv.val - 1 := by
          rw [show iv.val + m - 1 = (iv.val - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [e1] at heq
        by_cases hlast : iv.val + 1 = m
        · rw [hlast, Nat.mod_self] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
    have hP : H.Adj (e iv) (e iP) := (he iv iP).mpr (Or.inr (by
      dsimp [iP]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [show iv.val + m - 1 + 1 = iv.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt iv.isLt]))
    have hN : H.Adj (e iv) (e iN) := (he iv iN).mpr (Or.inl rfl)
    have hsub2 : ({e iP, e iN} : Finset B) ⊆ H.neighborFinset (e iv) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub2
    rw [Finset.card_pair hnePN, e.apply_symm_apply] at hcard
    change (H.neighborFinset ⟨v, hvB⟩).card ≤ 1 at hd1
    omega
  have hcyc_dist : ∀ u v : B, (cycDist m (e.symm u).val (e.symm v).val : ℕ∞) ≤ G.edist u.1 v.1 := by
    intro u v
    rw [← hHedist u v, SimpleGraph.edist_eq_sInf]
    apply le_sInf
    rintro d ⟨p, rfl⟩
    have hstep : ∀ x y : B, H.Adj x y → cycDist m (e.symm x).val (e.symm y).val ≤ 1 := by
      intro x y hxy
      have h' := (he (e.symm x) (e.symm y)).mp (by change G.Adj (e (e.symm x)).1 (e (e.symm y)).1; rw [e.apply_symm_apply, e.apply_symm_apply]; exact hxy)
      dsimp [cycDist]
      have hx := (e.symm x).isLt; have hy := (e.symm y).isLt
      rcases h' with h1 | h2
      · rw [mod_succ_eq_iff hx hy] at h1; rcases h1 with h | ⟨h1, h2⟩ <;> omega
      · rw [mod_succ_eq_iff hy hx] at h2; rcases h2 with h | ⟨h1, h2⟩ <;> omega
    exact Nat.cast_le.mpr (cycDist_le_walk_length (fun x : B => (e.symm x).val) (fun x => (e.symm x).isLt) hstep p)
  let S : Fin m → Bool := fun i => decide (isTwinKeep G ord (e i).1)
  have hS_ind : ∀ i : Fin m, ¬ (S i = true ∧ S ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = true) := by
    intro i ⟨h1, h2⟩
    simp only [S, decide_eq_true_eq] at h1 h2
    have hadj : G.Adj (e i).1 (e ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).1 :=
      (he i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).mpr (Or.inl rfl)
    exact twinKeep_not_adj G ord h1 h2 hadj
  obtain ⟨cB, hcBS, hcBd⟩ := color_fin_cycle hm S hS_ind
  let c : V → Fin 4 := fun x => if hx : inB G ord x then cB (e.symm ⟨x, hx⟩) else 0
  have hdrop_nb_ne0 : ∀ {z w : V}, isTwinDrop G ord z → G.Adj z w → c w ≠ 0 := by
    intro z w ⟨a, haz, hlt⟩ hzw
    have hakeep : isTwinKeep G ord a := ⟨z, haz, hlt⟩
    have haB : inB G ord a := inB_of_twinKeep G ord hsub hzero hK23 hakeep
    have haw : G.Adj a w := (haz.2.2.2.2 w).mpr hzw
    have hwB : inB G ord w := by
      refine ⟨hno_triLeaf w, ?_⟩
      rintro ⟨a2, ha2w, hlt2⟩
      exact twinKeep_not_adj G ord hakeep ⟨w, ha2w, hlt2⟩ (((ha2w.2.2.2.2 a).mpr haw.symm).symm)
    have hSa : S (e.symm ⟨a, haB⟩) = true := by
      simp only [S, decide_eq_true_eq]
      rwa [show (e (e.symm ⟨a, haB⟩)).1 = a from congrArg Subtype.val (e.apply_symm_apply _)]
    have hca : cB (e.symm ⟨a, haB⟩) = 0 := hcBS _ hSa
    intro hcw0
    have hcwB : cB (e.symm ⟨w, hwB⟩) = 0 := by simpa [c, hwB] using hcw0
    have hne : e.symm ⟨a, haB⟩ ≠ e.symm ⟨w, hwB⟩ := fun h => haw.ne (by simpa using congrArg (fun k => (e k).1) h)
    have h' := (he (e.symm ⟨a, haB⟩) (e.symm ⟨w, hwB⟩)).mp (by change G.Adj (e (e.symm ⟨a, haB⟩)).1 (e (e.symm ⟨w, hwB⟩)).1; rw [e.apply_symm_apply, e.apply_symm_apply]; exact haw)
    have hd := hcBd (e.symm ⟨a, haB⟩) (e.symm ⟨w, hwB⟩) hne (hca.trans hcwB.symm)
    simp only [hca, ↓reduceIte, cycDist] at hd
    have ha_lt := (e.symm ⟨a, haB⟩).isLt; have hw_lt := (e.symm ⟨w, hwB⟩).isLt
    rcases h' with h1 | h2
    · rw [mod_succ_eq_iff ha_lt hw_lt] at h1; rcases h1 with h | ⟨h1, h2⟩ <;> omega
    · rw [mod_succ_eq_iff hw_lt ha_lt] at h2; rcases h2 with h | ⟨h1, h2⟩ <;> omega
  refine ⟨c, fun u w huw hceq => ?_⟩
  by_cases huB : inB G ord u
  · by_cases hwB : inB G ord w
    · have hcu : c u = cB (e.symm ⟨u, huB⟩) := by simp [c, huB]
      have hcw : c w = cB (e.symm ⟨w, hwB⟩) := by simp [c, hwB]
      have hne : e.symm ⟨u, huB⟩ ≠ e.symm ⟨w, hwB⟩ := fun h => huw (by simpa using congrArg (fun k => (e k).1) h)
      have hd := hcBd (e.symm ⟨u, huB⟩) (e.symm ⟨w, hwB⟩) hne (hcu.symm.trans (hceq.trans hcw))
      rw [hcu]
      have hle := hcyc_dist ⟨u, huB⟩ ⟨w, hwB⟩
      exact lt_of_lt_of_le (by split_ifs at hd ⊢ <;> exact_mod_cast hd) hle
    · have hwdrop : isTwinDrop G ord w := Or.resolve_left (by unfold inB at hwB; tauto) (hno_triLeaf w)
      have hcw0 : c w = 0 := by simp [c, hwB]
      have hcu0 : c u = 0 := hceq.trans hcw0
      simp only [hcu0, ↓reduceIte]
      exact one_lt_edist_of_not_adj G huw (fun hadj => hdrop_nb_ne0 hwdrop hadj.symm hcu0)
  · have hudrop : isTwinDrop G ord u := Or.resolve_left (by unfold inB at huB; tauto) (hno_triLeaf u)
    have hcu0 : c u = 0 := by simp [c, huB]
    simp only [hcu0, ↓reduceIte]
    exact one_lt_edist_of_not_adj G huw (fun hadj => hdrop_nb_ne0 hudrop hadj (hceq.symm.trans hcu0))



private lemma color_connected_8609 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hsub : ∀ v, G.degree v ≤ 3)
    (hzero : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (hg3 : ∀ v, G.degree v = 3 →
      (∃ a b, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v) ∨
      (∃ a b c, v ≠ b ∧ a ≠ c ∧ G.Adj v a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c v)) :
    ∃ color : V → Fin 4,
      ∀ u v, u ≠ v → color u = color v →
        (if color u = 0 then (1 : ℕ∞) else if color u = 3 then 4 else 2) < G.edist u v := by
  classical
  by_cases hK23 : ∃ u v, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧ G.neighborFinset u = G.neighborFinset v
  · obtain ⟨u, v, huv, hu, hv, hnb⟩ := hK23
    exact color_K23 G hconn hsub hzero huv hu hv hnb
  let ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let B := {z : V // inB G ord z}
  let H : SimpleGraph B := G.induce {z : V | inB G ord z}
  have hHconn : H.Connected := H_connected G ord hconn hsub hzero hK23
  have hHdeg : ∀ x : B, H.degree x ≤ 2 := H_deg_le_two G ord hsub hzero hg3
  have hHedist : ∀ u v : B, H.edist u v = G.edist u.1 v.1 := H_edist_eq G ord hsub hzero hK23
  rcases connected_deg_le_two_path_or_cycle H hHconn hHdeg with ⟨e, he⟩ | ⟨hm, e, he⟩
  · let m := Fintype.card B
    have hm_pos : 0 < m := Fintype.card_pos_iff.mpr hHconn.nonempty
    have htri_end : ∀ i : Fin m, isTriHub G (e i).1 → i.val = 0 ∨ i.val + 1 = m := by
      intro i hi
      have hd1 : H.degree (e i) ≤ 1 := H_deg_le_one_of_triHub G ord hsub hzero (e i) hi
      by_contra hmid
      push Not at hmid
      let iL : Fin m := ⟨i.val - 1, by omega⟩
      let iR : Fin m := ⟨i.val + 1, by omega⟩
      have hneLR : e iL ≠ e iR := by intro h; have := congrArg Fin.val (e.injective h); dsimp [iL, iR] at this; omega
      have hL : H.Adj (e i) (e iL) := (he i iL).mpr (Or.inr (by simp [iL]; omega))
      have hR : H.Adj (e i) (e iR) := (he i iR).mpr (Or.inl (by simp [iR]))
      have hsub2 : ({e iL, e iR} : Finset B) ⊆ H.neighborFinset (e i) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
      have hcard := Finset.card_le_card hsub2
      rw [Finset.card_pair hneLR] at hcard
      change (H.neighborFinset (e i)).card ≤ 1 at hd1
      omega
    have hpath_dist : ∀ u v : B, (((e.symm u).val : ℤ) - (e.symm v).val).natAbs ≤ G.edist u.1 v.1 := by
      intro u v
      rw [← hHedist u v, SimpleGraph.edist_eq_sInf]
      apply le_sInf
      rintro d ⟨p, rfl⟩
      have hstep : ∀ x y : B, H.Adj x y → (((e.symm x).val : ℤ) - (e.symm y).val).natAbs ≤ 1 := by
        intro x y hxy
        have h' := (he (e.symm x) (e.symm y)).mp (by simpa using hxy)
        omega
      exact Nat.cast_le.mpr (natAbs_sub_le_walk_length (fun x : B => ((e.symm x).val : ℤ)) hstep p)
    by_cases hspec : m = 4 ∧ isTriHub G (e ⟨0, hm_pos⟩).1 ∧ isTriHub G (e ⟨m - 1, by omega⟩).1
    · exact color_path_spec4 G hsub hzero hK23 ord e he hm_pos htri_end hpath_dist hspec.1 hspec.2.1 hspec.2.2
    · exact color_path_normal G hsub hzero hK23 ord e he hm_pos htri_end hpath_dist hspec
  · exact color_cycle_8609 G hsub hzero hK23 ord hm e he hHedist

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro V _ _ G _ hsub hzero hg3 _
  classical
  have hcomp : ∀ C : G.ConnectedComponent,
      ∃ c : {x : V // G.connectedComponentMk x = C} → Fin 4,
        ∀ u v, u ≠ v → c u = c v →
          (if c u = 0 then (1 : ℕ∞) else if c u = 3 then 4 else 2) <
            (G.induce {x : V | G.connectedComponentMk x = C}).edist u v := by
    intro C
    let GC := G.induce {x : V | G.connectedComponentMk x = C}
    have hconnC : GC.Connected := connected_induce_component G C
    have hdegC : ∀ u : {x : V // G.connectedComponentMk x = C}, GC.degree u = G.degree u.1 :=
      fun u => degree_induce_component G C u
    have hsubC : ∀ u, GC.degree u ≤ 3 := fun u => by rw [hdegC]; exact hsub u.1
    have hzeroC : ∀ u v, GC.Adj u v → GC.degree u = 3 → GC.degree v ≠ 3 := by
      intro u v huv hu; rw [hdegC] at hu ⊢; exact hzero u.1 v.1 huv hu
    have hg3C : ∀ u, GC.degree u = 3 →
        (∃ a b, GC.Adj u a ∧ GC.Adj a b ∧ GC.Adj b u) ∨
        (∃ a b c, u ≠ b ∧ a ≠ c ∧ GC.Adj u a ∧ GC.Adj a b ∧ GC.Adj b c ∧ GC.Adj c u) := by
      intro u hu
      rw [hdegC] at hu
      rcases hg3 u.1 hu with ⟨a, b, hua, hab, hbu⟩ | ⟨a, b, c, hub, hac, hua, hab, hbc, hcu⟩
      · have haC : G.connectedComponentMk a = C := (ConnectedComponent.eq.mpr hua.reachable.symm).trans u.2
        have hbC : G.connectedComponentMk b = C := (ConnectedComponent.eq.mpr hbu.reachable).trans u.2
        exact Or.inl ⟨⟨a, haC⟩, ⟨b, hbC⟩, hua, hab, hbu⟩
      · have haC : G.connectedComponentMk a = C := (ConnectedComponent.eq.mpr hua.reachable.symm).trans u.2
        have hbC : G.connectedComponentMk b = C := (ConnectedComponent.eq.mpr (hua.reachable.trans hab.reachable).symm).trans u.2
        have hcC : G.connectedComponentMk c = C := (ConnectedComponent.eq.mpr hcu.reachable).trans u.2
        exact Or.inr ⟨⟨a, haC⟩, ⟨b, hbC⟩, ⟨c, hcC⟩,
          fun h => hub (congrArg Subtype.val h), fun h => hac (congrArg Subtype.val h),
          hua, hab, hbc, hcu⟩
    exact color_connected_8609 GC hconnC hsubC hzeroC hg3C
  choose cC hcC using hcomp
  refine ⟨fun x => cC (G.connectedComponentMk x) ⟨x, rfl⟩, fun u v huv hceq => ?_⟩
  by_cases hsame : G.connectedComponentMk u = G.connectedComponentMk v
  · let C := G.connectedComponentMk u
    have huC : G.connectedComponentMk u = C := rfl
    have hvC : G.connectedComponentMk v = C := hsame.symm
    have hcast : ∀ (C1 C2 : G.ConnectedComponent) (h : C1 = C2) (y : V) (hy : G.connectedComponentMk y = C1),
        cC C1 ⟨y, hy⟩ = cC C2 ⟨y, hy.trans h⟩ := by rintro _ _ rfl _ _; rfl
    have hceq' : cC C ⟨u, huC⟩ = cC C ⟨v, hvC⟩ := by
      dsimp only at hceq
      exact hceq.trans (hcast (G.connectedComponentMk v) C hvC v rfl)
    have hd := hcC C ⟨u, huC⟩ ⟨v, hvC⟩ (fun h => huv (congrArg Subtype.val h)) hceq'
    rwa [induce_edist_eq G C ⟨u, huC⟩ ⟨v, hvC⟩] at hd
  · have htop : G.edist u v = ⊤ :=
      SimpleGraph.edist_eq_top_of_not_reachable (fun hr => hsame (ConnectedComponent.eq.mpr hr))
    rw [htop]
    split_ifs <;> decide
