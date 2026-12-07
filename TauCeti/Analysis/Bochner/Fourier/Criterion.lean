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
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L1Inversion
import TauCeti.Analysis.Fourier.Prod
import TauCeti.Analysis.PositiveDefinite.FourierAtom
import TauCeti.Analysis.PositiveDefinite.Integral
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.MeasureTheory.Measure.OpenPos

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
  nonnegative Fourier transform is positive definite, by Gaussian regularization
  (`TauCeti.fourierInv_fourier_mul_gaussian`).
* `TauCeti.isPositiveDefiniteSub_iff_fourier_nonneg`: the full Fourier criterion.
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
open scoped ComplexConjugate ComplexOrder FourierTransform RealInnerProductSpace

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
    exact isPositiveDefiniteSub_zero
  rw [not_not] at hi
  have hkernel (v x : V) : 𝐞 ⟪x, v⟫ • f x = f x * fourierAtom (-x) v := by
    rw [fourierAtom_eq_fourierChar, inner_neg_right, neg_neg, real_inner_comm v x,
      Circle.smul_def, smul_eq_mul, mul_comm]
  have heq (v : V) : 𝓕⁻ f v = ∫ x, f x * fourierAtom (-x) v := by
    simp only [Real.fourierInv_eq, hkernel]
  rw [funext heq]
  apply isPositiveDefiniteSub_integral
  · intro x
    exact (IsPositiveDefiniteSub.of_posSemidef (posSemidef_fourierAtom (-x))).const_mul (hn x)
  · intro v
    exact (hi.fourierChar_smul (φ := fun x ↦ ⟪x, v⟫) (by fun_prop)).congr
      (ae_of_all _ (hkernel v))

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

/-- A continuous integrable function is positive definite exactly when its Fourier transform
is nonnegative everywhere. -/
theorem isPositiveDefiniteSub_iff_fourier_nonneg {f : V → ℂ} (hf : Integrable f)
    (hc : Continuous f) : IsPositiveDefiniteSub f ↔ ∀ x, 0 ≤ 𝓕 f x :=
  ⟨fourier_nonneg_of_isPositiveDefiniteSub hc, isPositiveDefiniteSub_of_fourier_nonneg hf hc⟩

end FourierCriterion

section SpatialFourier

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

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
  have hGc : Continuous G := by
    simpa only [G, e, Function.comp_def, WithLp.addEquiv_apply] using
      hc.comp (WithLp.prod_continuous_ofLp 2 V W)
  have hGi : Integrable G := hi.comp_withLp_addEquiv
  have hG (ξ : V) (τ : W) : 𝓕 G (e.symm (ξ, τ)) = 𝓕 (P ξ) τ :=
    Real.fourier_comp_addEquiv_symm_apply hi ξ τ
  have hpd : IsPositiveDefiniteSub G := (e.isPositiveDefiniteSub_comp_iff).mpr h
  have hint := integrable_fourier_of_posSemidef G hpd.posSemidef hGi hGc
  have hprod : Integrable (fun q : V × W ↦ 𝓕 G (e.symm q))
      ((volume : Measure V).prod (volume : Measure W)) := by
    rw [← Measure.volume_eq_prod]
    simpa only [e, WithLp.addEquiv_symm_apply, Function.comp_def] using
      (WithLp.volume_preserving_toLp V W).integrable_comp_of_integrable hint
  filter_upwards [hprod.prod_right_ae] with ξ hξ
  have hfft : Integrable (𝓕 (P ξ)) := hξ.congr <| ae_of_all _ (hG ξ)
  have hn (τ : W) : 0 ≤ 𝓕 (P ξ) τ := by
    rw [← hG]
    exact fourier_nonneg_of_isPositiveDefiniteSub hGc hpd _
  exact ⟨𝓕⁻ (𝓕 (P ξ)), hfft.continuous_fourierInv,
    isPositiveDefiniteSub_fourierInv_of_nonneg hn,
    ((Real.integrable_fourier_fst hi ξ).fourierInv_fourier_ae_eq hfft).symm⟩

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
  have hGc : Continuous G := by
    simpa only [G, e, Function.comp_def, WithLp.addEquiv_apply] using
      hc.comp (WithLp.prod_continuous_ofLp 2 V W)
  have hGi : Integrable G := hi.comp_withLp_addEquiv
  have hneg (τ : W) : ∀ᵐ ξ : V, 0 ≤ 𝓕 G (e.symm (ξ, τ)) := by
    filter_upwards [h] with ξ hξ
    obtain ⟨F, hFc, hF, heq⟩ := hξ
    exact (fourier_nonneg_of_isPositiveDefiniteSub hFc hF τ).trans_eq
      ((Real.fourier_comp_addEquiv_symm_apply hi ξ τ).trans (Real.fourier_congr_ae heq τ)).symm
  -- a continuous function that is nonnegative almost everywhere is nonnegative
  have hpt (τ : W) (ξ : V) : 0 ≤ 𝓕 G (e.symm (ξ, τ)) := by
    have hcont : Continuous (fun ξ : V ↦ 𝓕 G (e.symm (ξ, τ))) := by
      simpa only [e, WithLp.addEquiv_symm_apply, Function.comp_def, id_eq] using
        hGi.continuous_fourier.comp ((WithLp.prod_continuous_toLp 2 V W).comp
          (continuous_id.prodMk continuous_const))
    exact (Continuous.ae_le_iff_le volume continuous_const hcont).mp (hneg τ) ξ
  have hGpd : IsPositiveDefiniteSub G := by
    apply isPositiveDefiniteSub_of_fourier_nonneg hGi hGc
    intro w
    have h := hpt (e w).2 (e w).1
    rwa [Prod.mk.eta, e.symm_apply_apply] at h
  exact (e.isPositiveDefiniteSub_comp_iff).mp hGpd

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
