import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
    let onTriangle : V → Prop := fun v =>
      ∃ a b : V, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v
    let onFourCycle : V → Prop := fun v =>
      ∃ a b c : V,
        v ≠ b ∧ a ≠ c ∧ G.Adj v a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c v
    let radius : Fin 4 → ℕ∞ := fun i =>
      if i = 0 then 1 else if i = 3 then 4 else 2
    (∀ v, G.degree v ≤ 3) →
    (∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3) →
    (∀ v, G.degree v = 3 → onTriangle v ∨ onFourCycle v) →
    (∃ v, G.degree v = 3 ∧ ¬ onTriangle v) →
    ∃ color : V → Fin 4,
      ∀ u v, u ≠ v → color u = color v → radius (color u) < G.edist u v
