/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Pointwise Beltrami coefficients under complex coordinate changes

The real derivative of `φ ∘ f ∘ ψ` is obtained by composing the real derivative of `f`
with complex multiplications on the source and target. With positive real Jacobian and
nonzero coordinate derivatives, the source coordinate change multiplies the Beltrami
coefficient by a complex unit, and the target coordinate change leaves it invariant.

## Main declarations

* `HasFDerivAt.toLinearMap_fderiv_comp_hasDerivAt`: the chain rule in real linear maps.
* `HasFDerivAt.det_fderiv_comp_hasDerivAt_pos`: positivity of the recharted Jacobian.
* `HasFDerivAt.coe_beltramiCoeff_comp_hasDerivAt`: the coefficient transformation law.
* `HasFDerivAt.norm_coe_beltramiCoeff_comp_hasDerivAt`: invariance of the coefficient
  norm.
-/

public section

open scoped ComplexConjugate

/-- The real derivative of `φ ∘ f ∘ ψ` is the real derivative of `f` composed on each side with
multiplication by the corresponding complex derivative. This holds also for zero derivatives. -/
theorem HasFDerivAt.toLinearMap_fderiv_comp_hasDerivAt
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z))) :
    (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap =
      (LinearMap.mul ℝ ℂ b).comp (F.toLinearMap.comp (LinearMap.mul ℝ ℂ a)) := by
  have hchain := ((hφ.hasFDerivAt.restrictScalars ℝ).comp z
    (hf.comp z (hψ.hasFDerivAt.restrictScalars ℝ))).fderiv
  rw [hchain]
  ext v
  simp [mul_comm]

/-- The real Jacobian of `φ ∘ f ∘ ψ` is positive when that of `f` is positive
and both complex coordinate derivatives are nonzero. -/
theorem HasFDerivAt.det_fderiv_comp_hasDerivAt_pos
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hF : 0 < F.toLinearMap.det) :
    0 < (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap.det := by
  rw [hf.toLinearMap_fderiv_comp_hasDerivAt hψ hφ]
  have hmul (c : ℂ) (hc : c ≠ 0) : 0 < (LinearMap.mul ℝ ℂ c).det := by
    rw [← LinearMap.restrictScalars_mul (S := ℂ)]
    exact LinearMap.det_restrictScalars_pos_iff_injective.mpr
      (fun _ _ h ↦ mul_left_cancel₀ hc h)
  exact (LinearMap.mul ℝ ℂ b).det_comp_pos _ (hmul b hb)
    (F.toLinearMap.det_comp_pos _ hF (hmul a ha))

/-- The pointwise Beltrami coefficient of `φ ∘ f ∘ ψ` differs from the
coefficient of `f` by the source phase `conj a / a`. -/
theorem HasFDerivAt.coe_beltramiCoeff_comp_hasDerivAt
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z)))
    (hF : 0 < F.toLinearMap.det) (h : 0 < (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap.det) :
    ((fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap.beltramiCoeff h : ℂ) =
      (conj a / a) * (F.toLinearMap.beltramiCoeff hF : ℂ) := by
  let L := F.toLinearMap
  let M := (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap
  have hL_eq : L.conjCoeff = (L.beltramiCoeff hF : ℂ) * L.complexCoeff := by
    rw [L.beltramiCoeff_def, div_mul_cancel₀ _ (L.complexCoeff_ne_zero hF)]
  have hM_eq :
      M.conjCoeff = (conj a / a * (L.beltramiCoeff hF : ℂ)) * M.complexCoeff := by
    simp only [M, hf.toLinearMap_fderiv_comp_hasDerivAt hψ hφ]
    exact LinearMap.conjCoeff_mul_comp_comp_mul hL_eq a b
  have hcoeff : (M.beltramiCoeff h : ℂ) = (conj a / a) * (L.beltramiCoeff hF : ℂ) := by
    rw [M.beltramiCoeff_def, hM_eq, mul_div_cancel_right₀ _ (M.complexCoeff_ne_zero h)]
  simpa only [M, L] using hcoeff

/-- The pointwise norm of the Beltrami coefficient is invariant under complex
changes of source and target coordinates. -/
theorem HasFDerivAt.norm_coe_beltramiCoeff_comp_hasDerivAt
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hF : 0 < F.toLinearMap.det) :
    ‖((fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap.beltramiCoeff
      (hf.det_fderiv_comp_hasDerivAt_pos hψ hφ ha hb hF) : ℂ)‖ =
      ‖(F.toLinearMap.beltramiCoeff hF : ℂ)‖ := by
  rw [hf.coe_beltramiCoeff_comp_hasDerivAt hψ hφ hF _, norm_mul, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.2 ha), one_mul]
