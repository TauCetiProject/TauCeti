/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.PositiveDefinite.FourierAtom
import TauCeti.Analysis.PositiveDefinite.Integral

/-!
# Positive definiteness of integrable functions through the Fourier transform

A continuous integrable function on a finite-dimensional real inner product space is positive
definite if and only if its Fourier transform is nonnegative. On a product `V × W`, positive
definiteness of a continuous integrable `C` is equivalent to: for almost every spatial frequency
`ξ`, the partial Fourier transform `u ↦ 𝓕 (C(·, u)) ξ` agrees almost everywhere with a continuous
positive definite function on `W`.

## Main results

* `TauCeti.fourier_nonneg_of_isPositiveDefiniteSub`: a continuous positive definite function has
  nonnegative Fourier transform (Tau Ceti's `fourier_re_nonneg_of_posSemidef` and
  `fourier_im_eq_zero_of_map_neg_eq_conj`, combined in the order of `ℂ`).
* `TauCeti.isPositiveDefiniteSub_fourierInv_of_nonneg`: the inverse Fourier transform of a
  nonnegative function is positive definite.
* `TauCeti.isPositiveDefiniteSub_of_fourier_nonneg`: a continuous integrable function with
  nonnegative Fourier transform is positive definite, by Gaussian regularization.
* `TauCeti.ae_eq_fourierInv_fourier`: almost-everywhere Fourier inversion when the function and
  its transform are integrable.
* `TauCeti.fourier_prod_apply`: the Fourier transform on `V × W` is the iterated transform.
* `TauCeti.isPositiveDefiniteSub_iff_ae_exists_fourier_fst`: the partial-Fourier criterion on a
  product.

The results and their proofs follow `MSSS/RandomFields/SpaceTime.lean` of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).

## References

* T. Gneiting, *Nonseparable, stationary covariance functions for space–time data*, J. Amer.
  Statist. Assoc. 97 (2002), 590–600, Theorem 1.
-/

public section

noncomputable section

open MeasureTheory Set Complex Filter Topology
open scoped ComplexConjugate ComplexOrder FourierTransform RealInnerProductSpace SchwartzMap

namespace TauCeti

section FourierCriterion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A continuous positive definite function has nonnegative Fourier transform. -/
theorem fourier_nonneg_of_isPositiveDefiniteSub {F : V → ℂ} (hc : Continuous F)
    (hp : IsPositiveDefiniteSub F) : ∀ x, 0 ≤ 𝓕 F x := by
  intro x
  exact Complex.nonneg_iff.mpr ⟨fourier_re_nonneg_of_posSemidef F hp.posSemidef hc x,
    (fourier_im_eq_zero_of_map_neg_eq_conj F hp.map_neg x).symm⟩

/-- The inverse Fourier transform of a nonnegative function is positive definite (for a
non-integrable function it is `0`). -/
theorem isPositiveDefiniteSub_fourierInv_of_nonneg {f : V → ℂ} (hn : ∀ x, 0 ≤ f x) :
    IsPositiveDefiniteSub (𝓕⁻ f) := by
  by_cases hi : ¬Integrable f
  · have h0 : 𝓕⁻ f = fun _ ↦ 0 := funext fun v ↦ by
      rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq_zero_of_not_integrable hi, Pi.zero_apply]
    rw [h0]
    exact isPositiveDefiniteSub_iff_forall_sum_nonneg.mpr fun _ _ _ ↦ by simp
  rw [not_not] at hi
  have heq (v : V) : 𝓕⁻ f v = ∫ x, f x * fourierAtom (-x) v := by
    rw [Real.fourierInv_eq_fourier_neg, fourier_eq_integral_fourierAtom_mul]
    congr 1
    funext x
    rw [mul_comm, fourierAtom_apply, fourierAtom_apply,
      inner_neg_right, inner_neg_right, real_inner_comm x v]
  rw [funext heq]
  apply isPositiveDefiniteSub_integral
  · intro x
    have hp := (continuous_and_isPositiveDefiniteSub_fourierAtom (-x)).2
    have hswap (v : V) : fourierAtom v (-x) = fourierAtom (-x) v := by
      rw [fourierAtom_apply, fourierAtom_apply, real_inner_comm v (-x)]
    simpa only [hswap] using hp.const_mul (hn x)
  · intro v
    have hc : Continuous fun x : V ↦ fourierAtom (-x) v :=
      (continuous_and_isPositiveDefiniteSub_fourierAtom v).1.comp continuous_neg
    apply hi.norm.mono' (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    exact ae_of_all _ fun x ↦ by
      simp only [Pi.mul_apply, norm_mul, norm_fourierAtom, mul_one, le_refl]

/-- Fourier-side Gaussian damping is convolution with the reciprocal-scale Gaussian. -/
theorem fourierInv_fourier_mul_gaussian {f : V → ℂ} (hf : Integrable f) {c : ℝ} (hc : 0 < c)
    (v : V) :
    𝓕⁻ (fun w ↦ 𝓕 f w * Complex.exp ((-c⁻¹ * ‖w‖ ^ 2 : ℝ) : ℂ)) v =
      ∫ w : V, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ) *
        exp (-Real.pi ^ 2 * c * ‖v - w‖ ^ 2)) • f w := by
  let g (w : V) := exp (-(c⁻¹ : ℝ) * ‖w‖ ^ 2 + 2 * Real.pi * I * ⟪v, w⟫)
  have hg : Integrable g :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := ((c⁻¹ : ℝ) : ℂ)) (by simpa only [ofReal_re] using inv_pos.mpr hc) _ _
  calc
    _ = ∫ w, g w * 𝓕 f w := by
      rw [Real.fourierInv_eq_fourier_neg, fourier_eq_integral_fourierAtom_mul]
      congr 1
      funext w
      rw [fourierAtom_apply, inner_neg_right]
      simp only [g, ofReal_mul, ofReal_neg, ofReal_pow, exp_add, real_inner_comm w v]
      have hs : (-2 : ℂ) * Real.pi * I * - (⟪w, v⟫ : ℂ) =
          2 * Real.pi * I * (⟪w, v⟫ : ℂ) := by ring
      rw [hs]
      ring
    _ = ∫ w, 𝓕 g w * f w := by
      have hL : Continuous fun p : V × V ↦ (innerₗ V) p.1 p.2 := by
        simp only [innerₗ_apply_apply]
        fun_prop
      have h := (VectorFourier.integral_fourierIntegral_smul_eq_flip
        Real.continuous_fourierChar hL hg hf).symm
      rw [flip_innerₗ] at h
      exact h
    _ = _ := by
      apply integral_congr_ae <| ae_of_all _ fun w ↦ ?_
      simp only [g, smul_eq_mul]
      rw [fourier_gaussian_innerProductSpace'
        (b := ((c⁻¹ : ℝ) : ℂ)) (by simpa only [ofReal_re] using inv_pos.mpr hc)]
      simp only [ofReal_inv, div_inv_eq_mul, neg_mul]
      ring_nf

/-- A continuous integrable function with nonnegative Fourier transform is positive definite. -/
theorem isPositiveDefiniteSub_of_fourier_nonneg {f : V → ℂ} (hf : Integrable f) (hc : Continuous f)
    (hn : ∀ x, 0 ≤ 𝓕 f x) : IsPositiveDefiniteSub f := by
  let F (c : ℝ) (v : V) :=
    𝓕⁻ (fun w ↦ 𝓕 f w * Complex.exp ((-c⁻¹ * ‖w‖ ^ 2 : ℝ) : ℂ)) v
  refine IsPositiveDefiniteSub.of_tendsto (F := F) (l := atTop) ?_ fun v ↦ ?_
  · refine Eventually.of_forall fun c ↦ ?_
    exact isPositiveDefiniteSub_fourierInv_of_nonneg fun w ↦ by
      rw [← Complex.ofReal_exp]
      exact mul_nonneg (hn w) (Complex.zero_le_real.mpr (Real.exp_pos _).le)
  · -- Mathlib's Gaussian approximation recovers the original function pointwise.
    apply (Real.tendsto_integral_gaussian_smul' hf hc.continuousAt).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hcp
    exact (fourierInv_fourier_mul_gaussian hf hcp v).symm

/-- If a function and its Fourier transform are integrable, Fourier inversion holds almost
everywhere. -/
theorem ae_eq_fourierInv_fourier {f : V → ℂ} (hf : Integrable f) (hF : Integrable (𝓕 f)) :
    f =ᵐ[volume] 𝓕⁻ (𝓕 f) := by
  let u := hf.toL1 f
  let v := hF.toL1 (𝓕 f)
  have hv : (v : V → ℂ) =ᵐ[volume] 𝓕 f := hF.coeFn_toL1
  have huv : 𝓕 (u : 𝓢'(V, ℂ)) = (v : 𝓢'(V, ℂ)) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hf hf.coeFn_toL1,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae <| hv.mono fun x hx ↦ by dsimp only; rw [hx]
  -- TauCeti's tempered-distribution inversion gives an almost-everywhere identity.
  have h := hf.coeFn_toL1.symm.trans (Lp.ae_eq_fourierInv_of_fourier_eq huv)
  refine h.trans (ae_of_all _ fun x ↦ ?_)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    fourier_eq_integral_fourierAtom_mul, fourier_eq_integral_fourierAtom_mul]
  exact integral_congr_ae <| hv.mono fun y hy ↦ by dsimp only; rw [hy]

end FourierCriterion

section SpatialFourier

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- The spatial Fourier transform of an integrable function on a product is integrable
as a function of the temporal variable at each spatial frequency. -/
theorem integrable_fourier_fst {C : V × W → ℂ} (hi : Integrable C) (ξ : V) :
    Integrable (fun u ↦ 𝓕 (fun h ↦ C (h, u)) ξ) := by
  have hint : Integrable (fun z : V × W ↦ fourierAtom ξ z.1 * C z)
      ((volume : Measure V).prod (volume : Measure W)) := by
    rw [Measure.volume_eq_prod] at hi
    apply hi.norm.mono'
      (((continuous_fourierAtom ξ).comp continuous_fst).aestronglyMeasurable.mul
        hi.aestronglyMeasurable)
    exact ae_of_all _ fun x ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, norm_mul, norm_fourierAtom,
        one_mul, le_refl]
  simpa only [fourier_eq_integral_fourierAtom_mul] using hint.integral_prod_right

/-- The Fourier transform on a Hilbert product is the iterated Fourier transform in
the two factors. -/
theorem fourier_prod_apply {C : V × W → ℂ} (hC : Integrable C) (ξ : V) (τ : W) :
    𝓕 (C ∘ WithLp.ofLp (p := 2)) (WithLp.toLp 2 (ξ, τ)) =
      𝓕 (fun u ↦ 𝓕 (fun h ↦ C (h, u)) ξ) τ := by
  let e := MeasurableEquiv.toLp 2 (V × W)
  have hmul (z : V × W) :
      fourierAtom (WithLp.toLp 2 (ξ, τ)) (WithLp.toLp 2 z) =
        fourierAtom ξ z.1 * fourierAtom τ z.2 := by
    rw [fourierAtom_apply, fourierAtom_apply, fourierAtom_apply,
      ← Complex.exp_add]
    congr 1
    simp only [WithLp.prod_inner_apply, ofReal_add]
    ring
  rw [fourier_eq_integral_fourierAtom_mul,
    ← (WithLp.volume_preserving_toLp V W).integral_comp e.measurableEmbedding]
  have hi : Integrable
      (fun z : V × W ↦ fourierAtom τ z.2 * (fourierAtom ξ z.1 * C z))
      ((volume : Measure V).prod (volume : Measure W)) := by
    have hc : Continuous (fun z : V × W ↦ fourierAtom τ z.2) :=
      (continuous_fourierAtom τ).comp continuous_snd
    have hs : Continuous (fun z : V × W ↦ fourierAtom ξ z.1) :=
      (continuous_fourierAtom ξ).comp continuous_fst
    rw [Measure.volume_eq_prod] at hC
    apply hC.norm.mono' (hc.aestronglyMeasurable.mul
      (hs.aestronglyMeasurable.mul hC.aestronglyMeasurable))
    exact ae_of_all _ fun x ↦ by
      simp only [Pi.mul_apply, norm_mul, norm_fourierAtom, one_mul, le_refl]
  rw [Measure.volume_eq_prod]
  calc
    _ = ∫ z : V × W, fourierAtom τ z.2 * (fourierAtom ξ z.1 * C z)
        ∂((volume : Measure V).prod (volume : Measure W)) := by
      apply integral_congr_ae <| ae_of_all _ fun z ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hmul, mul_comm (fourierAtom ξ z.1), mul_assoc]
    _ = _ := by
      rw [integral_prod_symm _ hi, fourier_eq_integral_fourierAtom_mul]
      simp_rw [fourier_eq_integral_fourierAtom_mul, integral_const_mul]

/-- On a product, the partial Fourier transform `u ↦ 𝓕 (C(·, u)) ξ` of a continuous integrable
positive definite `C` agrees, for almost every `ξ`, almost everywhere with a continuous positive
definite function. -/
theorem ae_exists_fourier_fst_of_isPositiveDefiniteSub {C : V × W → ℂ} (hc : Continuous C)
    (hi : Integrable C) (h : IsPositiveDefiniteSub C) :
    ∀ᵐ ξ : V, ∃ F : W → ℂ, Continuous F ∧ IsPositiveDefiniteSub F ∧
      (fun u ↦ 𝓕 (fun h ↦ C (h, u)) ξ) =ᵐ[volume] F := by
  let e := WithLp.addEquiv 2 (V × W)
  let G : WithLp 2 (V × W) → ℂ := C ∘ e
  let P (ξ : V) (u : W) := 𝓕 (fun h ↦ C (h, u)) ξ
  have hGc : Continuous G := hc.comp (WithLp.prod_continuous_ofLp 2 V W)
  have hGi : Integrable G := (WithLp.volume_preserving_ofLp V W).integrable_comp_of_integrable hi
  have hG (ξ : V) (τ : W) : 𝓕 G (e.symm (ξ, τ)) = 𝓕 (P ξ) τ := fourier_prod_apply hi ξ τ
  have hpd : IsPositiveDefiniteSub G := h.comp_addMonoidHom e.toAddMonoidHom
  have hint := integrable_fourier_of_posSemidef G hpd.posSemidef hGi hGc
  have hprod : Integrable (fun q : V × W ↦ 𝓕 G (e.symm q))
      ((volume : Measure V).prod (volume : Measure W)) := by
    rw [← Measure.volume_eq_prod]
    exact (WithLp.volume_preserving_toLp V W).integrable_comp_of_integrable hint
  filter_upwards [hprod.prod_right_ae] with ξ hξ
  have hfft : Integrable (𝓕 (P ξ)) := hξ.congr <| ae_of_all _ (hG ξ)
  have hn (τ : W) : 0 ≤ 𝓕 (P ξ) τ := by
    rw [← hG]
    exact fourier_nonneg_of_isPositiveDefiniteSub hGc hpd _
  exact ⟨𝓕⁻ (𝓕 (P ξ)), hfft.continuous_fourierInv,
    isPositiveDefiniteSub_fourierInv_of_nonneg hn,
    ae_eq_fourierInv_fourier (integrable_fourier_fst hi ξ) hfft⟩

/-- On a product, a continuous integrable `C` is positive definite if, for almost every `ξ`, the
partial Fourier transform `u ↦ 𝓕 (C(·, u)) ξ` agrees almost everywhere with a continuous positive
definite function. -/
theorem isPositiveDefiniteSub_of_ae_exists_fourier_fst {C : V × W → ℂ} (hc : Continuous C)
    (hi : Integrable C)
    (h : ∀ᵐ ξ : V, ∃ F : W → ℂ, Continuous F ∧ IsPositiveDefiniteSub F ∧
      (fun u ↦ 𝓕 (fun h ↦ C (h, u)) ξ) =ᵐ[volume] F) :
    IsPositiveDefiniteSub C := by
  let e := WithLp.addEquiv 2 (V × W)
  let G : WithLp 2 (V × W) → ℂ := C ∘ e
  have hGc : Continuous G := hc.comp (WithLp.prod_continuous_ofLp 2 V W)
  have hGi : Integrable G := (WithLp.volume_preserving_ofLp V W).integrable_comp_of_integrable hi
  have hneg (τ : W) : ∀ᵐ ξ : V, 0 ≤ 𝓕 G (e.symm (ξ, τ)) := by
    filter_upwards [h] with ξ hξ
    obtain ⟨F, hFc, hF, heq⟩ := hξ
    rw [show 𝓕 G (e.symm (ξ, τ)) = _ from fourier_prod_apply hi ξ τ, Real.fourier_congr_ae heq]
    exact fourier_nonneg_of_isPositiveDefiniteSub hFc hF τ
  -- a continuous function that is nonnegative almost everywhere is nonnegative
  have hpt (τ : W) (ξ : V) : 0 ≤ 𝓕 G (e.symm (ξ, τ)) := by
    have hcont : Continuous (fun ξ : V ↦ 𝓕 G (e.symm (ξ, τ))) :=
      hGi.continuous_fourier.comp ((WithLp.prod_continuous_toLp 2 V W).comp
        (continuous_id.prodMk continuous_const))
    have hcl : IsClosed {ξ : V | 0 ≤ 𝓕 G (e.symm (ξ, τ))} := isClosed_le continuous_const hcont
    have hmem : ξ ∈ closure {ξ : V | 0 ≤ 𝓕 G (e.symm (ξ, τ))} :=
      (Measure.dense_of_ae (hneg τ)).closure_eq ▸ mem_univ ξ
    rwa [hcl.closure_eq] at hmem
  have hGpd : IsPositiveDefiniteSub G := by
    apply isPositiveDefiniteSub_of_fourier_nonneg hGi hGc
    intro w
    exact (e.symm_apply_apply w) ▸ hpt (e w).2 (e w).1
  convert hGpd.comp_addMonoidHom e.symm.toAddMonoidHom using 1
  funext x
  simp only [G, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, e.apply_symm_apply]

/-- **Partial-Fourier criterion** on a product: a continuous integrable `C` on `V × W` is
positive definite if and only if, for almost every `ξ`, the partial Fourier transform
`u ↦ 𝓕 (C(·, u)) ξ` agrees almost everywhere with a continuous positive definite function. -/
theorem isPositiveDefiniteSub_iff_ae_exists_fourier_fst {C : V × W → ℂ} (hc : Continuous C)
    (hi : Integrable C) :
    IsPositiveDefiniteSub C ↔
      ∀ᵐ ξ : V, ∃ F : W → ℂ, Continuous F ∧ IsPositiveDefiniteSub F ∧
        (fun u ↦ 𝓕 (fun h ↦ C (h, u)) ξ) =ᵐ[volume] F :=
  ⟨ae_exists_fourier_fst_of_isPositiveDefiniteSub hc hi,
    isPositiveDefiniteSub_of_ae_exists_fourier_fst hc hi⟩

end SpatialFourier

end TauCeti
