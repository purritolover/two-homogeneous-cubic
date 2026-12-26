import P51.FinalN
import P51.Len4
import P51.KCz

/-! # Problems 5.1 and 5.2 of arXiv:2511.02892, without assumptions -/

namespace P51

theorem open_all : Open := ⟨lenL1, marks_all⟩

/-- A colouring is `k`-homogeneous if it is proper and exactly `k` colours appear in the open neighbourhood of every vertex.
The statements below use Mathlib and this definition only. -/
theorem homogeneous_colouring_four :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsRegularOfDegree 3 →
      (∃ c : V → ℕ, IsHomogeneousColoring G 2 c) → ∃ c : V → Fin 4, IsHomogeneousColoring G 2 c :=
  final_5_1 open_all

theorem homogeneous_colouring_bridgeless :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N < Fintype.card V → G.Connected → G.IsRegularOfDegree 3 →
      (∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)) → ∃ c : V → ℕ, IsHomogeneousColoring G 2 c :=
  final_5_2 open_all

end P51

#print axioms P51.homogeneous_colouring_four
#print axioms P51.homogeneous_colouring_bridgeless
