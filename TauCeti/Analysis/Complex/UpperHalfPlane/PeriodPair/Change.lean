/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

import TauCeti.Algebra.Module.ZLattice.Family.Fibration

/-!
# Real linear change of periods

Two period pairs determine a real linear equivalence carrying the ordered periods and
their integral lattices to one another. This is `TauCeti.torusFamilyParallelTransport`
for the family of integral period maps `PeriodPair.periodMap`. For normalized pairs
`(τ, 1)` and `(σ, 1)`, the imaginary parts of the parameters determine the real
determinant of this map.

## Main declarations

* `PeriodPair.periodChange` is the real linear equivalence sending each period of a
  pair to the corresponding period of the target pair.
* `PeriodPair.map_lattice_periodChange` gives the image of the integral lattice.
* `UpperHalfPlane.periodChange` is the real linear equivalence sending `1` to `1` and
  `τ` to `σ`. Its coordinate and determinant formulas are
  `UpperHalfPlane.periodChange_apply` and `UpperHalfPlane.det_periodChange`.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §1.2.
* The real basis transport and its lattice compatibility follow [OriginalGenusOneParameterSupport].
  The coordinate and determinant formulas follow [GenusOneSmoothPeriodMarking].
  Both are from Lean Low-Dimensional Topology (Apache 2.0).

[OriginalGenusOneParameterSupport]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalGenusOneParameterSupport.lean#L25-L43
[GenusOneSmoothPeriodMarking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOneSmoothPeriodMarking.lean#L26-L59
-/

public section

noncomputable section

open Module TauCeti

namespace PeriodPair

/-- The real linear equivalence carrying each period of `L` to the corresponding period of
`L'`. -/
def periodChange (L L' : PeriodPair) : ℂ ≃L[ℝ] ℂ :=
  torusFamilyParallelTransport periodMap injective_periodMap L L'

/-- The period change takes the first period to the first period. -/
@[simp]
theorem periodChange_ω₁ (L L' : PeriodPair) : L.periodChange L' L.ω₁ = L'.ω₁ := by
  simpa only [periodChange, periodMap_one_zero] using
    torusFamilyParallelTransport_period periodMap injective_periodMap L L' (1, 0)

/-- The period change takes the second period to the second period. -/
@[simp]
theorem periodChange_ω₂ (L L' : PeriodPair) : L.periodChange L' L.ω₂ = L'.ω₂ := by
  simpa only [periodChange, periodMap_zero_one] using
    torusFamilyParallelTransport_period periodMap injective_periodMap L L' (0, 1)

/-- The period change takes each real basis vector to its counterpart. -/
@[simp]
theorem periodChange_basis (L L' : PeriodPair) (i : Fin 2) :
    L.periodChange L' (L.basis i) = L'.basis i := by
  fin_cases i <;> simp

/-- The period change from a pair to itself is the identity. -/
@[simp]
theorem periodChange_self (L : PeriodPair) : L.periodChange L = ContinuousLinearEquiv.refl ℝ ℂ :=
  torusFamilyParallelTransport_self periodMap injective_periodMap L

/-- Successive period changes compose to the direct period change. -/
theorem periodChange_trans (L L' L'' : PeriodPair) :
    (L.periodChange L').trans (L'.periodChange L'') = L.periodChange L'' :=
  torusFamilyParallelTransport_trans periodMap injective_periodMap L L' L''

/-- Applying successive period changes gives the direct period change on each point. -/
@[simp]
theorem periodChange_comp_apply (L L' L'' : PeriodPair) (z : ℂ) :
    L'.periodChange L'' (L.periodChange L' z) = L.periodChange L'' z := by
  rw [← ContinuousLinearEquiv.trans_apply, periodChange_trans]

/-- The inverse period change interchanges the two period pairs. -/
@[simp]
theorem periodChange_symm (L L' : PeriodPair) : (L.periodChange L').symm = L'.periodChange L :=
  torusFamilyParallelTransport_symm periodMap injective_periodMap L L'

/-- The period change maps the source integral lattice onto the target integral lattice. -/
theorem map_lattice_periodChange (L L' : PeriodPair) :
    L.lattice.map ((L.periodChange L').toLinearEquiv.restrictScalars ℤ).toLinearMap =
      L'.lattice := by
  rw [← L.range_periodMap, ← L'.range_periodMap, ← LinearMap.range_comp]
  refine congrArg LinearMap.range (LinearMap.ext fun l ↦ ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, periodChange, torusFamilyParallelTransport_period]

end PeriodPair

namespace UpperHalfPlane

/-- The real linear equivalence taking `1` to `1` and `τ` to `σ`. -/
def periodChange (τ σ : ℍ) : ℂ ≃L[ℝ] ℂ :=
  τ.periodPair.periodChange σ.periodPair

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
  have harea (z : ℍ) : Complex.basisOneI.det ![1, (z : ℂ)] = z.im := by
    simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, Complex.coe_basisOneI_repr]
  have hmap : (τ.periodChange σ).toLinearEquiv.toLinearMap ∘ ![1, (τ : ℂ)] =
      ![1, (σ : ℂ)] := by
    funext i
    fin_cases i <;> simp
  apply (eq_div_iff τ.im_pos.ne').2
  rw [← harea τ, ← Complex.basisOneI.det_comp, hmap, harea]

/-- The period change from a parameter to itself is the identity. -/
@[simp]
theorem periodChange_self (τ : ℍ) : τ.periodChange τ = ContinuousLinearEquiv.refl ℝ ℂ :=
  τ.periodPair.periodChange_self

/-- The period change from a parameter to itself fixes each point. -/
theorem periodChange_self_apply (τ : ℍ) (z : ℂ) : τ.periodChange τ z = z := by
  simp

/-- Successive period changes compose to the direct period change. -/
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
