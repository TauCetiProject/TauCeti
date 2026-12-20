/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Change

import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Real linear change of normalized periods

For normalized period pairs `(τ, 1)` and `(σ, 1)`, `PeriodPair.periodChange` fixes `1` and
sends `τ` to `σ`. The imaginary parts of the parameters determine its real determinant.

## Main declarations

* `UpperHalfPlane.periodChange_apply` gives the coordinate formula for the normalized pairs.
* `UpperHalfPlane.det_periodChange` gives the real determinant as the ratio of imaginary parts.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §1.2.
* The coordinate and determinant formulas follow [GenusOneSmoothPeriodMarking]
  from Lean Low-Dimensional Topology (Apache 2.0).

[GenusOneSmoothPeriodMarking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOneSmoothPeriodMarking.lean#L26-L59
-/

public section

noncomputable section

namespace UpperHalfPlane

/-- The period change fixes the period `1`. -/
@[simp]
theorem periodChange_one (τ σ : ℍ) : τ.periodPair.periodChange σ.periodPair 1 = 1 := by
  simpa only [periodPair_ω₂] using τ.periodPair.periodChange_ω₂ σ.periodPair

/-- The period change sends the period `τ` to `σ`. -/
@[simp]
theorem periodChange_coe (τ σ : ℍ) : τ.periodPair.periodChange σ.periodPair (τ : ℂ) = σ := by
  simpa only [periodPair_ω₁] using τ.periodPair.periodChange_ω₁ σ.periodPair

/-- In the target basis, the period change has the same real coordinates that `z` has
in the source basis. -/
theorem periodChange_apply (τ σ : ℍ) (z : ℂ) :
    τ.periodPair.periodChange σ.periodPair z =
      (z.re - z.im / τ.im * τ.re) • (1 : ℂ) + (z.im / τ.im) • (σ : ℂ) := by
  have hz : (z.re - z.im / τ.im * τ.re) • (1 : ℂ) + (z.im / τ.im) • (τ : ℂ) = z := by
    apply Complex.ext
    · simp
    · simp [τ.im_pos.ne']
  simpa only [map_add, map_smul, periodChange_one, periodChange_coe] using
    congrArg (τ.periodPair.periodChange σ.periodPair) hz.symm

/-- The real determinant of the period change is the ratio of the two imaginary parts. -/
theorem det_periodChange (τ σ : ℍ) :
    LinearMap.det (τ.periodPair.periodChange σ.periodPair).toLinearEquiv.toLinearMap =
      σ.im / τ.im := by
  rw [LinearMap.det_complex]
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    periodChange_one, Complex.one_re, Complex.one_im, one_mul, mul_zero, sub_zero,
    periodChange_apply τ σ Complex.I, Complex.add_im, Complex.smul_im, smul_eq_mul, zero_add,
    Complex.I_im, coe_im, one_div_mul_eq_div]

/-- The period change from a parameter to itself fixes each point. -/
theorem periodChange_self_apply (τ : ℍ) (z : ℂ) :
    τ.periodPair.periodChange τ.periodPair z = z := by
  simp

end UpperHalfPlane
