/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Map
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Center
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.QuadraticForm
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.SepClosed

/-!
# The quadratic form of `Spin₇(ℂ)`

`TauCeti.sumSquaresSeven` is the sum of seven squares `x₁² + ⋯ + x₇²` on `ℂ⁷`, Mathlib's
`QuadraticMap.weightedSumSquares` with all weights `1`. Its Spin group `spinGroup sumSquaresSeven`
is the complex group `Spin₇(ℂ)`, and the double cover
`CliffordAlgebra.spinToSpecialOrthogonal sumSquaresSeven` is the projection `Spin₇(ℂ) → SO₇(ℂ)`.

Although it is written as a sum of squares, the form is isotropic over `ℂ` (its value at
`e₁ + i e₂` is `1 + i² = 0`; in general `QuadraticForm.not_anisotropic_of_isSepClosed`): it is the
split form of rank seven, and `spinGroup sumSquaresSeven` is the complex group, not the compact
group `Spin(7)`.

This file records the facts that make it a model of `Spin₇(ℂ)`:

* its polar form is `(x, y) ↦ 2 (x₁ y₁ + ⋯ + x₇ y₇)` (`TauCeti.polar_sumSquaresSeven`), so it is
  nondegenerate (`TauCeti.nondegenerate_sumSquaresSeven`);
* every nondegenerate quadratic form on a seven-dimensional complex vector space is isometric to it
  (`QuadraticForm.equivalent_sumSquaresSeven_iff_finrank_eq`), so the Spin group of any such form
  is isomorphic to `spinGroup sumSquaresSeven`
  (`QuadraticForm.nonempty_spinGroup_mulEquiv_spinGroup_sumSquaresSeven`), so the isomorphism
  class of `spinGroup sumSquaresSeven`, and every group-theoretic property invariant under
  isomorphism, does not depend on the choice of form (coordinate formulas such as
  `TauCeti.sumSquaresSeven_apply` of course do);
* the center of `spinGroup sumSquaresSeven` is `{1, -1}`
  (`TauCeti.mem_center_spinGroup_sumSquaresSeven_iff`), the kernel of the projection to
  `SO₇(ℂ)`. This is the group in which a central twist `η` of a `Spin₇(ℂ)`-valued homomorphism
  takes its values.

The projection is surjective with kernel `{1, -1}` by the general theory: it is the extension
`CliffordAlgebra.spinDoubleCover sumSquaresSeven nondegenerate_sumSquaresSeven`.

## References

* G. Chenevier and W. T. Gan, *Spin(7) is unacceptable*, §§3–4, where homomorphisms into the
  compact group `Spin(7)` that are conjugate element by element but not globally are constructed;
  composing with the inclusion of `Spin(7)` into its complexification `Spin₇(ℂ)` passes to the
  complex group modelled here.
-/

public section

open Module QuadraticMap

namespace TauCeti

/-- The sum of seven squares `x₁² + ⋯ + x₇²` on `ℂ⁷`, whose Spin group is `Spin₇(ℂ)`. -/
noncomputable def sumSquaresSeven : QuadraticForm ℂ (Fin 7 → ℂ) :=
  weightedSumSquares ℂ (1 : Fin 7 → ℂ)

/-- `TauCeti.sumSquaresSeven` is the weighted sum of squares with all weights `1`. -/
theorem sumSquaresSeven_def : sumSquaresSeven = weightedSumSquares ℂ (1 : Fin 7 → ℂ) := (rfl)

/-- The value of the sum of seven squares. -/
@[simp]
theorem sumSquaresSeven_apply (x : Fin 7 → ℂ) : sumSquaresSeven x = ∑ i, x i * x i := by
  simp [sumSquaresSeven_def, weightedSumSquares_apply]

/-- The polar form of the sum of seven squares is twice the standard bilinear form. -/
@[simp]
theorem polar_sumSquaresSeven (x y : Fin 7 → ℂ) :
    polar sumSquaresSeven x y = 2 * ∑ i, x i * y i := by
  rw [sumSquaresSeven_def, ← Matrix.toQuadraticForm'_diagonal, Matrix.diagonal_one',
    polar_toQuadraticForm'_one, dotProduct]

/-- The sum of seven squares is nondegenerate. -/
@[simp]
theorem nondegenerate_sumSquaresSeven : sumSquaresSeven.Nondegenerate :=
  nondegenerate_weightedSumSquares_iff.mpr fun _ => isRegular_one

/-- The central elements of `Spin₇(ℂ) = spinGroup sumSquaresSeven` are `1` and `-1`. -/
theorem mem_center_spinGroup_sumSquaresSeven_iff (z : spinGroup sumSquaresSeven) :
    z ∈ Subgroup.center (spinGroup sumSquaresSeven) ↔
      (z : CliffordAlgebra sumSquaresSeven) = 1 ∨ (z : CliffordAlgebra sumSquaresSeven) = -1 :=
  sumSquaresSeven.mem_center_spinGroup_iff nondegenerate_sumSquaresSeven
    (by rw [finrank_fin_fun]; decide) z

end TauCeti

namespace QuadraticForm

open TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A nondegenerate complex quadratic form is isometric to the sum of seven squares exactly when
its space has dimension seven. -/
theorem equivalent_sumSquaresSeven_iff_finrank_eq (Q : QuadraticForm ℂ V) (hQ : Q.Nondegenerate) :
    Q.Equivalent sumSquaresSeven ↔ finrank ℂ V = 7 := by
  refine ⟨fun ⟨e⟩ => by rw [e.toLinearEquiv.finrank_eq, finrank_fin_fun], fun hV => ?_⟩
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by rw [hV]; decide)
  rw [sumSquaresSeven_def]
  exact (equivalent_weightedSumSquares_one_iff_finrank_eq Q hQ 7).2 hV

/-- The Spin group of a nondegenerate quadratic form on a seven-dimensional complex vector space
is isomorphic to `Spin₇(ℂ) = spinGroup sumSquaresSeven`. -/
theorem nonempty_spinGroup_mulEquiv_spinGroup_sumSquaresSeven (Q : QuadraticForm ℂ V)
    (hQ : Q.Nondegenerate) (hV : finrank ℂ V = 7) :
    Nonempty (spinGroup Q ≃* spinGroup sumSquaresSeven) :=
  let ⟨e⟩ := (equivalent_sumSquaresSeven_iff_finrank_eq Q hQ).2 hV
  ⟨e.spinGroupEquiv⟩

end QuadraticForm
