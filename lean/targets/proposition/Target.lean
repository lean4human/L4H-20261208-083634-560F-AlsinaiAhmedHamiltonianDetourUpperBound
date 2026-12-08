import Mathlib

/-- Edge lengths of simple paths joining the given vertices. -/
def AlsinaiAhmed41.pathLengths {V : Type*} (G : SimpleGraph V) (u v : V) : Set ℕ :=
  {k | ∃ p : G.Walk u v, p.IsPath ∧ p.length = k}

/-- The detour distance is the greatest simple path length, with zero diagonal. -/
noncomputable def AlsinaiAhmed41.detourDistance {V : Type*} (G : SimpleGraph V)
    (u v : V) : ℕ := by
  classical
  exact if u = v then 0 else sSup (AlsinaiAhmed41.pathLengths G u v)

/-- A nonempty proper set as in Definition 1.1. -/
def AlsinaiAhmed41.IsDDD {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ w ∉ S, ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      AlsinaiAhmed41.detourDistance G w u ≠ AlsinaiAhmed41.detourDistance G w v

/-- The cardinalities of DDD sets maximal under inclusion. -/
def AlsinaiAhmed41.maximalDDDOrders {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℕ :=
  {k | ∃ S : Finset V, Maximal (AlsinaiAhmed41.IsDDD G) S ∧ S.card = k}

/-- The upper detour different-distance number of a finite graph of order at least two. -/
noncomputable def AlsinaiAhmed41.upperDetourDifferentDistanceNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ :=
  sSup (AlsinaiAhmed41.maximalDDDOrders G)

/-- Alsinai and Ahmed, Conjecture 4.1, arXiv:2611.26653v1, page 13. -/
def wishpool_target_prop : Prop := by
  classical
  exact ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    G.IsHamiltonian → 5 ≤ Fintype.card V →
      AlsinaiAhmed41.upperDetourDifferentDistanceNumber G ≤ max 2 (Fintype.card V / 3)
