/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.BruhatTits.RootDatum.Levi
import TauCeti.GroupTheory.BruhatTits.SL2

/-!
# Levi subgroups of vectors for `SL₂` and for roots of type `A₂`

The root datum of `SL₂(K)` has a one-dimensional coroot space. The Levi subgroup of a nonzero vector
`v` is the diagonal torus, which is not the parabolic subgroup of `v`, and that of `0` is `SL₂(K)`.

For the roots `e_i - e_j` of type `A₂`, let `ς` be the linear map
`(x₀, x₁, x₂) ↦ (-x₂, -x₁, -x₀)`, through which Frobenius acts for an unramified unitary group in
three variables. The vector `(2, 1, 0)` is not fixed by `ς`, but the vector and its image are both
regular, so they have the same Levi subgroup `T`.
-/

open TauCeti.DynkinType
open scoped MatrixGroups

namespace TauCeti.BruhatTits.RootDatum

section SL2

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {K : Type*} [Field K]
  {v : Fin 1 → R}

/-- The Levi subgroup of a nonzero vector is the diagonal torus. -/
example (hv : v ≠ 0) :
    (sl2 R K).leviOfVector v = _root_.Matrix.SpecialLinearGroup.diagonalTorus K 2 := by
  rw [leviOfVector_eq_T fun _ ↦ sl2RootPairing_root'_eq_zero_iff.not.mpr hv, sl2_T]

/-- The Levi subgroup of a nonzero vector is not its parabolic subgroup. -/
example (hv : v ≠ 0) : (sl2 R K).leviOfVector v ≠ (sl2 R K).parabolicOfVector v := fun h ↦
  hv (sl2RootPairing_root'_eq_zero_iff.mp (leviOfVector_eq_parabolicOfVector_iff.mp h 0))

/-- The Levi subgroup of a vector is `SL₂(K)` only for the vector `0`. -/
example : (sl2 R K).leviOfVector v = ⊤ ↔ v = 0 := by
  simp only [(isGenerating_sl2 R K).leviOfVector_eq_top_iff, sl2RootPairing_root'_eq_zero_iff]
  exact forall_const _

end SL2

section A2

variable {G M : Type*} [Group G] [AddCommGroup M] [Module ℝ M]

/-- The vector `(2, 1, 0)` and its image under `ς` have the same Levi subgroup `T`, although `ς`
moves the vector. -/
example (P : RootPairing {p : Fin 3 × Fin 3 // p.1 ≠ p.2} ℝ M (Fin 3 → ℝ))
    (hP : ∀ p y, P.root' p y = y p.val.1 - y p.val.2) (D : RootDatum P G)
    (ς : (Fin 3 → ℝ) → Fin 3 → ℝ) (hς : ∀ y, ς y = ![-y 2, -y 1, -y 0]) :
    ς ![2, 1, 0] ≠ ![2, 1, 0] ∧ D.leviOfVector ![2, 1, 0] = D.T ∧
      D.leviOfVector (ς ![2, 1, 0]) = D.T := by
  refine ⟨fun h ↦ ?_, leviOfVector_eq_T ?_, leviOfVector_eq_T ?_⟩
  · simpa [hς] using congrFun h 0
  all_goals
    rintro ⟨⟨i, j⟩, hij⟩
    rw [hP]
    fin_cases i <;> fin_cases j <;> simp [hς] at hij ⊢ <;> norm_num

end A2

end TauCeti.BruhatTits.RootDatum
