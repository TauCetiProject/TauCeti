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

For normalized period pairs `(τ, 1)` and `(σ, 1)`, the period change sends each period to
its counterpart and maps the integral lattices onto one another. The imaginary parts of the
parameters determine its real determinant.

## Main declarations

* `UpperHalfPlane.periodChange` is the real linear equivalence sending `1` to `1` and
  `τ` to `σ`. Its coordinate and determinant formulas are
  `UpperHalfPlane.periodChange_apply` and `UpperHalfPlane.det_periodChange`.
* `UpperHalfPlane.map_lattice_periodChange` gives the image of the integral lattice.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §1.2.
* The coordinate and determinant formulas follow [GenusOneSmoothPeriodMarking]
  from Lean Low-Dimensional Topology (Apache 2.0).

[GenusOneSmoothPeriodMarking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOneSmoothPeriodMarking.lean#L26-L59
-/

public section

noncomputable section

namespace UpperHalfPlane

/-- The real linear equivalence taking `1` to `1` and `τ` to `σ`. -/
def periodChange (τ σ : ℍ) : ℂ ≃L[ℝ] ℂ :=
  τ.periodPair.periodChange σ.periodPair

/-- The period change from `τ` to `σ` is the change between the normalized period pairs
`(τ, 1)` and `(σ, 1)`. -/
theorem periodChange_def (τ σ : ℍ) :
    τ.periodChange σ = τ.periodPair.periodChange σ.periodPair := by
  rfl

/-- The period change fixes the period `1`. -/
@[simp]
theorem periodChange_one (τ σ : ℍ) : τ.periodChange σ 1 = 1 := by
  simpa only [periodChange, periodPair_ω₂] using τ.periodPair.periodChange_ω₂ σ.periodPair

/-- The period change sends the period `τ` to `σ`. -/
@[simp]
theorem periodChange_coe (τ σ : ℍ) : τ.periodChange σ (τ : ℂ) = σ := by
  simpa only [periodChange, periodPair_ω₁] using τ.periodPair.periodChange_ω₁ σ.periodPair

/-- In the target basis, the period change has the same real coordinates that `z` has
in the source basis. -/
theorem periodChange_apply (τ σ : ℍ) (z : ℂ) :
    τ.periodChange σ z =
      (z.re - z.im / τ.im * τ.re) • (1 : ℂ) + (z.im / τ.im) • (σ : ℂ) := by
  have hz : (z.re - z.im / τ.im * τ.re) • (1 : ℂ) + (z.im / τ.im) • (τ : ℂ) = z := by
    apply Complex.ext
    · simp
    · simp [τ.im_pos.ne']
  simpa only [map_add, map_smul, periodChange_one, periodChange_coe] using
    congrArg (τ.periodChange σ) hz.symm

/-- The real determinant of the period change is the ratio of the two imaginary parts. -/
theorem det_periodChange (τ σ : ℍ) :
    LinearMap.det (τ.periodChange σ).toLinearEquiv.toLinearMap = σ.im / τ.im := by
  rw [LinearMap.det_complex]
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    periodChange_one, Complex.one_re, Complex.one_im, one_mul, mul_zero, sub_zero,
    periodChange_apply τ σ Complex.I, Complex.add_im, Complex.smul_im, smul_eq_mul, zero_add,
    Complex.I_im, coe_im, one_div_mul_eq_div]

/-- The period change from a parameter to itself is the identity. -/
@[simp]
theorem periodChange_self (τ : ℍ) : τ.periodChange τ = ContinuousLinearEquiv.refl ℝ ℂ :=
  τ.periodPair.periodChange_self

/-- The period change from a parameter to itself fixes each point. -/
theorem periodChange_self_apply (τ : ℍ) (z : ℂ) : τ.periodChange τ z = z := by
  simp

/-- Successive period changes compose to the direct period change. -/
@[simp]
theorem periodChange_trans (τ σ ρ : ℍ) :
    (τ.periodChange σ).trans (σ.periodChange ρ) = τ.periodChange ρ :=
  τ.periodPair.periodChange_trans σ.periodPair ρ.periodPair

/-- Applying successive period changes gives the direct period change on each point. -/
@[simp]
theorem periodChange_comp_apply (τ σ ρ : ℍ) (z : ℂ) :
    σ.periodChange ρ (τ.periodChange σ z) = τ.periodChange ρ z :=
  τ.periodPair.periodChange_comp_apply σ.periodPair ρ.periodPair z

/-- The inverse period change interchanges the source and target parameters. -/
@[simp]
theorem periodChange_symm (τ σ : ℍ) : (τ.periodChange σ).symm = σ.periodChange τ :=
  τ.periodPair.periodChange_symm σ.periodPair

/-- The period change maps the source integral lattice onto the target integral lattice. -/
theorem map_lattice_periodChange (τ σ : ℍ) :
    τ.periodPair.lattice.map ((τ.periodChange σ).toLinearEquiv.restrictScalars ℤ).toLinearMap =
      σ.periodPair.lattice :=
  τ.periodPair.map_lattice_periodChange σ.periodPair

end UpperHalfPlane
