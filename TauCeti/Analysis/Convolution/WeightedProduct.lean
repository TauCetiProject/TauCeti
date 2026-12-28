/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# The kernel of a weighted product of two convolutions

Let `b` and `φ` be essentially bounded and let `τ`, `f` and `g` be integrable scalar functions on a
commutative group. By Fubini's theorem the integral `∫ x, b x * (φ ⋆ f) x * (τ ⋆ g) x` is the
integral of `f y * g z` against the kernel `(z, y) ↦ ∫ x, b x * φ (x - y) * τ (x - z)`. For
instance, `φ`, `τ`, `f` and `g` can be Schwartz functions.

* `MeasureTheory.integrable_prod_integral_mul_comp_sub_mul_comp_sub_mul_mul`: the product of this
  kernel with `f y * g z` is integrable.
* `MeasureTheory.integral_prod_integral_mul_comp_sub_mul_comp_sub_mul_mul`: the Fubini identity.
-/

public section

open ContinuousLinearMap
open scoped Convolution

namespace MeasureTheory

variable {𝕜 G : Type*} [RCLike 𝕜] [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] {b φ τ f g : G → 𝕜}
  {A B : ℝ}

/-- The integrand of the weighted product of two convolutions is integrable in all variables. -/
private theorem integrable_uncurry_mul_comp_sub_mul_comp_sub_mul_mul
    (hbm : AEStronglyMeasurable b μ) (hb : ∀ᵐ x ∂μ, ‖b x‖ ≤ A) (hφm : AEStronglyMeasurable φ μ)
    (hφ : ∀ᵐ x ∂μ, ‖φ x‖ ≤ B) (hτ : Integrable τ μ) (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (Function.uncurry fun (x : G) (p : G × G) ↦
      b x * φ (x - p.2) * τ (x - p.1) * f p.2 * g p.1) (μ.prod (μ.prod μ)) := by
  -- `g z * τ (x - z) * f y` is integrable in `(x, z, y)`, and the other factors are bounded.
  have hG : Integrable (fun p : G × G × G ↦ g p.2.1 * τ (p.1 - p.2.1) * f p.2.2)
      (μ.prod (μ.prod μ)) :=
    ((measurePreserving_prodAssoc μ μ μ).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).1
      ((hg.convolution_integrand (ContinuousLinearMap.mul 𝕜 𝕜) hτ).mul_prod hf)
  have hq : QuasiMeasurePreserving (fun p : G × G × G ↦ p.1 - p.2.2) (μ.prod (μ.prod μ)) μ :=
    (quasiMeasurePreserving_sub μ μ).comp
      ((QuasiMeasurePreserving.id μ).prodMap Measure.quasiMeasurePreserving_snd)
  have hbφ : AEStronglyMeasurable (fun p : G × G × G ↦ b p.1 * φ (p.1 - p.2.2))
      (μ.prod (μ.prod μ)) := hbm.comp_fst.mul (hφm.comp_quasiMeasurePreserving hq)
  refine (hG.bdd_mul (c := A * B) hbφ ?_).congr
    (.of_forall fun p ↦ by simp only [Function.uncurry]; ring)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb, hq.ae hφ] with p hp hp'
  exact (norm_mul_le _ _).trans (mul_le_mul hp hp' (norm_nonneg _) ((norm_nonneg _).trans hp))

/-- If `b` and `φ` are essentially bounded and `τ`, `f` and `g` are integrable, then the product of
the kernel `(z, y) ↦ ∫ x, b x * φ (x - y) * τ (x - z)` with `f y * g z` is integrable. -/
theorem integrable_prod_integral_mul_comp_sub_mul_comp_sub_mul_mul
    (hbm : AEStronglyMeasurable b μ) (hb : ∀ᵐ x ∂μ, ‖b x‖ ≤ A) (hφm : AEStronglyMeasurable φ μ)
    (hφ : ∀ᵐ x ∂μ, ‖φ x‖ ≤ B) (hτ : Integrable τ μ) (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun p : G × G ↦ (∫ x, b x * φ (x - p.2) * τ (x - p.1) ∂μ) * f p.2 * g p.1)
      (μ.prod μ) := by
  simpa only [Function.uncurry, integral_mul_const] using
    (integrable_uncurry_mul_comp_sub_mul_comp_sub_mul_mul
      hbm hb hφm hφ hτ hf hg).integral_prod_right

/-- **The kernel of a weighted product of two convolutions.** If `b` and `φ` are essentially bounded
and `τ`, `f` and `g` are integrable, then `∫ x, b x * (φ ⋆ f) x * (τ ⋆ g) x` is the integral of
`f y * g z` against the kernel `(z, y) ↦ ∫ x, b x * φ (x - y) * τ (x - z)`. -/
theorem integral_prod_integral_mul_comp_sub_mul_comp_sub_mul_mul
    (hbm : AEStronglyMeasurable b μ) (hb : ∀ᵐ x ∂μ, ‖b x‖ ≤ A) (hφm : AEStronglyMeasurable φ μ)
    (hφ : ∀ᵐ x ∂μ, ‖φ x‖ ≤ B) (hτ : Integrable τ μ) (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ p, (∫ x, b x * φ (x - p.2) * τ (x - p.1) ∂μ) * f p.2 * g p.1 ∂μ.prod μ =
      ∫ x, b x * (φ ⋆[lsmul 𝕜 𝕜, μ] f) x * (τ ⋆[lsmul 𝕜 𝕜, μ] g) x ∂μ := by
  have : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddRightInvariant μ
  calc _ = ∫ p, (∫ x, b x * φ (x - p.2) * τ (x - p.1) * f p.2 * g p.1 ∂μ) ∂μ.prod μ := by
        simp only [integral_mul_const]
    _ = ∫ x, ∫ p, b x * φ (x - p.2) * τ (x - p.1) * f p.2 * g p.1 ∂μ.prod μ ∂μ :=
        (integral_integral_swap (integrable_uncurry_mul_comp_sub_mul_comp_sub_mul_mul
          hbm hb hφm hφ hτ hf hg)).symm
    _ = _ := integral_congr_ae (.of_forall fun x ↦ ?_)
  beta_reduce
  have h := integral_prod_mul (μ := μ) (ν := μ) (fun z ↦ τ (x - z) * g z)
    (fun y ↦ φ (x - y) * f y)
  calc _ = ∫ p, b x * (τ (x - p.1) * g p.1 * (φ (x - p.2) * f p.2)) ∂μ.prod μ :=
        integral_congr_ae (.of_forall fun p ↦ by ring)
    _ = b x * ((∫ z, τ (x - z) * g z ∂μ) * ∫ y, φ (x - y) * f y ∂μ) := by
        rw [integral_const_mul]
        exact congrArg (b x * ·) h
    _ = _ := by
        simp only [convolution_lsmul_swap, smul_eq_mul]
        ring

end MeasureTheory
