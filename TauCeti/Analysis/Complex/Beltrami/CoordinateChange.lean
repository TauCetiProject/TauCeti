/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.Gram
import TauCeti.LinearAlgebra.Complex.MulLeft

/-!
# Pointwise Beltrami coefficients under complex coordinate changes

The real derivative of `φ ∘ f ∘ ψ` is obtained by composing the real derivative of `f`
with complex multiplications on the source and target. With positive real Jacobian and
nonzero coordinate derivatives, the source coordinate change multiplies the Beltrami
coefficient by a complex unit, and the target coordinate change leaves it invariant. These laws
also compare the pullback Gram coefficients computed with independent positive rescalings of
the two target metrics.

## Main declarations

* `HasFDerivAt.toLinearMap_fderiv_comp_hasDerivAt`: the chain rule in real linear maps.
* `HasFDerivAt.det_fderiv_comp_hasDerivAt_pos`: positivity of the recharted Jacobian.
* `HasFDerivAt.beltramiCoeff_comp_hasDerivAt`: the coefficient transformation law.
* `HasFDerivAt.norm_beltramiCoeff_comp_hasDerivAt`: invariance of the coefficient norm.
* `HasFDerivAt.bilinFormBeltramiCoeff_comp_hasDerivAt`: the phase law for the Gram coefficients
  computed with the two target metric representatives.
* `HasFDerivAt.norm_bilinFormBeltramiCoeff_comp_hasDerivAt`: invariance of the Gram coefficient
  norm.
-/

public section

open scoped ComplexConjugate InnerProductSpace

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
  exact (LinearMap.mul ℝ ℂ b).det_comp_pos _ (LinearMap.det_mul_complex_pos hb)
    (F.toLinearMap.det_comp_pos _ hF (LinearMap.det_mul_complex_pos ha))

/-- The pointwise Beltrami coefficient of `φ ∘ f ∘ ψ` differs from the
coefficient of `f` by the source phase `conj a / a`. -/
theorem HasFDerivAt.beltramiCoeff_comp_hasDerivAt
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
theorem HasFDerivAt.norm_beltramiCoeff_comp_hasDerivAt
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hF : 0 < F.toLinearMap.det) :
    ‖((fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap.beltramiCoeff
      (hf.det_fderiv_comp_hasDerivAt_pos hψ hφ ha hb hF) : ℂ)‖ =
      ‖(F.toLinearMap.beltramiCoeff hF : ℂ)‖ := by
  rw [hf.beltramiCoeff_comp_hasDerivAt hψ hφ hF _, norm_mul, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.2 ha), one_mul]

/-- The chart change phase law is independent of the two positive conformal
multiples of the Euclidean target form. -/
theorem HasFDerivAt.bilinFormBeltramiCoeff_comp_hasDerivAt
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hF : 0 < F.toLinearMap.det)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    LinearMap.BilinForm.beltramiCoeff ((c' • innerₗ ℂ).compl₁₂
        (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap) =
      (conj a / a) *
        LinearMap.BilinForm.beltramiCoeff ((c • innerₗ ℂ).compl₁₂ F.toLinearMap F.toLinearMap) := by
  have hM := hf.det_fderiv_comp_hasDerivAt_pos hψ hφ ha hb hF
  rw [LinearMap.bilinFormBeltramiCoeff_smul_innerₗ_compl₁₂ _ hM hc',
    LinearMap.bilinFormBeltramiCoeff_smul_innerₗ_compl₁₂ _ hF hc]
  exact hf.beltramiCoeff_comp_hasDerivAt hψ hφ hF hM

/-- The independently chosen positive target metric scales give the same norm of
the coefficient before and after the chart change. -/
theorem HasFDerivAt.norm_bilinFormBeltramiCoeff_comp_hasDerivAt
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hF : 0 < F.toLinearMap.det)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    ‖LinearMap.BilinForm.beltramiCoeff ((c' • innerₗ ℂ).compl₁₂
        (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap)‖ =
      ‖LinearMap.BilinForm.beltramiCoeff ((c • innerₗ ℂ).compl₁₂ F.toLinearMap F.toLinearMap)‖ := by
  have hM := hf.det_fderiv_comp_hasDerivAt_pos hψ hφ ha hb hF
  rw [LinearMap.bilinFormBeltramiCoeff_smul_innerₗ_compl₁₂ _ hM hc',
    LinearMap.bilinFormBeltramiCoeff_smul_innerₗ_compl₁₂ _ hF hc]
  exact hf.norm_beltramiCoeff_comp_hasDerivAt hψ hφ ha hb hF
