/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

/-!
# Real linear change of periods

## Main declarations

* `UpperHalfPlane.periodChange` is the real linear equivalence sending `1` to `1` and
  `τ` to `σ`, with determinant `Im σ / Im τ`.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §1.2.
* The use of a real period basis follows [OriginalGenusOneParameterSupport].
  The determinant formula is also in [GenusOneSmoothPeriodMarking]. Both are from
  Lean Low-Dimensional Topology (Apache 2.0).

[OriginalGenusOneParameterSupport]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalGenusOneParameterSupport.lean#L25-L35
[GenusOneSmoothPeriodMarking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOneSmoothPeriodMarking.lean#L54-L163
-/

public section

noncomputable section

open Module

namespace UpperHalfPlane

/-- The real linear equivalence taking `1` to `1` and `τ` to `σ`. -/
def periodChange (τ σ : ℍ) : ℂ ≃L[ℝ] ℂ :=
  (τ.periodPair.basis.equiv σ.periodPair.basis (Equiv.refl _)).toContinuousLinearEquiv

/-- The period change fixes the period `1`. -/
@[simp]
theorem periodChange_one (τ σ : ℍ) : τ.periodChange σ 1 = 1 := by
  simpa only [periodChange, LinearEquiv.coe_toContinuousLinearEquiv', Equiv.refl_apply,
    PeriodPair.basis_one, periodPair_ω₂] using
    Basis.equiv_apply τ.periodPair.basis 1 σ.periodPair.basis (Equiv.refl _)

/-- The period change sends the period `τ` to `σ`. -/
@[simp]
theorem periodChange_coe (τ σ : ℍ) : τ.periodChange σ (τ : ℂ) = σ := by
  simpa only [periodChange, LinearEquiv.coe_toContinuousLinearEquiv', Equiv.refl_apply,
    PeriodPair.basis_zero, periodPair_ω₁] using
    Basis.equiv_apply τ.periodPair.basis 0 σ.periodPair.basis (Equiv.refl _)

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
theorem periodChange_self (τ : ℍ) : τ.periodChange τ = ContinuousLinearEquiv.refl ℝ ℂ := by
  ext z
  simp [periodChange]

/-- The period change from a parameter to itself fixes each point. -/
theorem periodChange_self_apply (τ : ℍ) (z : ℂ) : τ.periodChange τ z = z := by
  simp

/-- Successive period changes compose to the direct period change. -/
theorem periodChange_trans (τ σ ρ : ℍ) :
    (τ.periodChange σ).trans (σ.periodChange ρ) = τ.periodChange ρ := by
  ext z
  simp only [ContinuousLinearEquiv.trans_apply, periodChange,
    LinearEquiv.coe_toContinuousLinearEquiv']
  rw [← LinearEquiv.trans_apply, Basis.equiv_trans, Equiv.trans_refl]

/-- Applying successive period changes gives the direct period change on each point. -/
@[simp]
theorem periodChange_comp_apply (τ σ ρ : ℍ) (z : ℂ) :
    σ.periodChange ρ (τ.periodChange σ z) = τ.periodChange ρ z := by
  rw [← ContinuousLinearEquiv.trans_apply, periodChange_trans]

/-- The inverse period change interchanges the source and target parameters. -/
@[simp]
theorem periodChange_symm (τ σ : ℍ) : (τ.periodChange σ).symm = σ.periodChange τ := by
  ext z
  simp [periodChange, Basis.equiv_symm]

end UpperHalfPlane
