/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Lebesgue measure on complex matrices in real coordinates

The complex `m × n` matrices form a real vector space with the basis `Matrix.realStdBasis` of the
matrix units `E_ab` and their multiples `i E_ab`. In its coordinates `x`, a matrix has the entries
`x (0, a, b) + x (1, a, b) i`, and reading a matrix in these coordinates preserves Lebesgue measure.

## Main definitions and results

* `Matrix.realStdBasis`: the real basis of the complex matrices.
* `Matrix.realStdBasis_apply`, `Matrix.realStdBasis_equivFun_symm_apply`: its vectors and the
  matrix with given coordinates.
* `Matrix.volume_preserving_realStdBasis_equivFun_symm`: the coordinates preserve Lebesgue measure.

## Provenance

Adapted from the coordinates `e` in the proof of `New.RealPlace.exists_real_coordinates` in
`src/New/Spanning/Bessel/SobolevBound.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright
2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), for rectangular matrices
of any finite index types and with the measure preserved by a product decomposition.
-/

public section

open MeasureTheory TauCeti

namespace Matrix

variable (m n : Type*) [Fintype m] [Fintype n]

/-- The real basis of the complex `m × n` matrices: the matrix units `E_ab` at the indices
`(0, a, b)` and their products `i E_ab` with `i` at the indices `(1, a, b)`. -/
noncomputable def realStdBasis : Module.Basis (Fin 2 × m × n) ℝ (Matrix m n ℂ) :=
  Complex.basisOneI.smulTower (stdBasis ℂ m n)

variable {m n}

/-- The vector of index `(i, a, b)` is the matrix unit at `(a, b)` with entry `1` or `I`. -/
@[simp]
theorem realStdBasis_apply [DecidableEq m] [DecidableEq n] (i : Fin 2) (a : m) (b : n) :
    realStdBasis m n (i, a, b) = single a b (Complex.basisOneI i) := by
  simp [realStdBasis, Module.Basis.smulTower_apply, stdBasis_eq_single, smul_single]

/-- The matrix with real coordinates `x` has the entries `x (0, a, b) + x (1, a, b) i`. -/
@[simp]
theorem realStdBasis_equivFun_symm_apply (x : Fin 2 × m × n → ℝ) (a : m) (b : n) :
    (realStdBasis m n).equivFun.symm x a b = x (0, a, b) + x (1, a, b) * Complex.I := by
  classical
  simp [Module.Basis.equivFun_symm_apply, realStdBasis_apply, Fintype.sum_prod_type,
    Matrix.sum_apply, single_apply, ite_and]

/-- Reading the complex matrices in the coordinates of `Matrix.realStdBasis` preserves Lebesgue
measure. -/
theorem volume_preserving_realStdBasis_equivFun_symm :
    MeasurePreserving (realStdBasis m n).equivFun.symm volume volume := by
  have h₁ := measurePreserving_curry fun (_ : Fin 2) (_ : m × n) ↦ (volume : Measure ℝ)
  have h₂ := volume_preserving_finTwoArrow (m × n → ℝ)
  have h₃ := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (m × n)).symm
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (m × n))
  have h₄ := volume_preserving_pi fun _ : m × n ↦
    Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have h₅ := measurePreserving_curry fun (_ : m) (_ : n) ↦ (volume : Measure ℂ)
  simp only [← volume_pi] at h₁ h₅
  refine ((volume_preserving_ofMeasurableEquiv m n ℂ).comp
    (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁))))).congr ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (LinearMap.continuous_of_finiteDimensional
      (realStdBasis m n).equivFun.symm.toLinearMap).measurable
  · ext a b
    rw [realStdBasis_equivFun_symm_apply]
    simp [Complex.ext_iff, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

end Matrix
