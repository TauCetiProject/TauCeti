/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Analytic.ExponentialIntegral
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The derivative of the mean under a tilted measure

Let `g` be bounded. The mean of `φ` under the tilted measure `μ.tilted (f + t g)` is differentiable
in `t`, and its derivative is the covariance of `g` and `φ` under this measure:
`d/dt ⟨φ⟩ = ⟨g φ⟩ - ⟨g⟩ ⟨φ⟩`. For `n` independent samples ("replicas") of the tilted measure and a
function `φ` of all of them, this becomes `d/dt ⟨φ⟩ = ⟨(∑ r, g (σ r) - n ⟨g⟩) φ⟩`.

If `exp ∘ f` is not integrable, all the tilted measures are zero, and the formulas are still true.

## Main results

* `MeasureTheory.hasDerivAt_integral_tilted_add_mul`: the derivative of the mean.
* `MeasureTheory.hasDerivAt_integral_pi_tilted_add_mul`: the derivative of the mean over replicas.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace MeasureTheory

variable {α F : Type*} {mα : MeasurableSpace α} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure α} {f g : α → ℝ} {K : ℝ}

/-- The derivative at `0` of `∫ exp (t g) φ`, for a bounded function `g`. -/
private theorem hasDerivAt_integral_exp_mul_smul (hg : AEStronglyMeasurable g μ)
    (hgK : ∀ᵐ x ∂μ, |g x| ≤ K) {φ : α → F} (hφ : Integrable φ μ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, exp (t * g x) • φ x ∂μ) (∫ x, g x • φ x ∂μ) 0 := by
  have hi : Integrable (fun x ↦ (innerSL ℝ (g x)).smulRight (φ x)) μ := by
    refine (hφ.norm.const_mul K).mono' ((StrongDual.smulRightL ℝ ℝ F).aestronglyMeasurable_comp₂
      ((innerSL ℝ).continuous.comp_aestronglyMeasurable hg) hφ.aestronglyMeasurable) ?_
    filter_upwards [hgK] with x hx
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  simpa [ContinuousLinearMap.integral_apply hi, mul_comm] using
    (TauCeti.hasFDerivAt_integral_exp_inner_smul hg hgK hφ 0).hasDerivAt

/-- The derivative at `0` of the mean of `φ` under `μ.tilted (t g)`, for a bounded `g` and a
probability measure `μ`. -/
private theorem hasDerivAt_integral_tilted_mul [IsProbabilityMeasure μ]
    (hg : AEStronglyMeasurable g μ) (hgK : ∀ᵐ x ∂μ, |g x| ≤ K) {φ : α → F} (hφ : Integrable φ μ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, φ x ∂μ.tilted fun x ↦ t * g x)
      (∫ x, g x • φ x ∂μ - (∫ x, g x ∂μ) • ∫ x, φ x ∂μ) 0 := by
  have hN := hasDerivAt_integral_exp_mul_smul hg hgK hφ
  have hZ : HasDerivAt (fun t : ℝ ↦ ∫ x, exp (t * g x) ∂μ) (∫ x, g x ∂μ) 0 := by
    simpa using hasDerivAt_integral_exp_mul_smul hg hgK (integrable_const (1 : ℝ))
  have h := (hZ.inv (by simp)).smul hN
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  · simp [sub_eq_add_neg]
  · simp only [integral_tilted, div_eq_inv_mul, mul_smul, integral_smul, Pi.smul_apply',
      Pi.inv_apply]

/-- **The derivative of a mean under a tilted measure.** For a bounded function `g`, the mean of `φ`
under `μ.tilted (f + t g)` has the derivative `⟨g φ⟩ - ⟨g⟩ ⟨φ⟩` in `t`, where `⟨·⟩` is the mean
under the same measure. Nothing is assumed on `f`: if `exp ∘ f` is not integrable, all these
measures are zero. -/
theorem hasDerivAt_integral_tilted_add_mul (hg : AEStronglyMeasurable g μ)
    (hgK : ∀ᵐ x ∂μ, |g x| ≤ K) {φ : α → F} {t₀ : ℝ}
    (hφ : Integrable φ (μ.tilted fun x ↦ f x + t₀ * g x)) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, φ x ∂μ.tilted fun x ↦ f x + t * g x)
      (∫ x, g x • φ x ∂(μ.tilted fun x ↦ f x + t₀ * g x) -
        (∫ x, g x ∂μ.tilted fun x ↦ f x + t₀ * g x) • ∫ x, φ x ∂μ.tilted fun x ↦ f x + t₀ * g x)
      t₀ := by
  set ν := μ.tilted fun x ↦ f x + t₀ * g x with hν
  have hint (s t : ℝ) (h : Integrable (fun x ↦ exp (f x + s * g x)) μ) :
      Integrable (fun x ↦ exp (f x + t * g x)) μ := by
    have hb : ∀ᵐ x ∂μ, ‖exp ((t - s) * g x)‖ ≤ exp (|t - s| * K) := by
      filter_upwards [hgK] with x hx
      rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
      calc (t - s) * g x ≤ |t - s| * |g x| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ |t - s| * K := by gcongr
    refine (h.mul_bdd (continuous_exp.comp_aestronglyMeasurable (hg.const_mul (t - s))) hb).congr
      (.of_forall fun x ↦ ?_)
    simp only [← exp_add]
    ring_nf
  by_cases h₀ : Integrable (fun x ↦ exp (f x + t₀ * g x)) μ
  · have ht (t : ℝ) : (μ.tilted fun x ↦ f x + t * g x) = ν.tilted fun x ↦ (t - t₀) * g x := by
      rw [hν, tilted_tilted h₀]
      congr 1 with x
      simp only [Pi.add_apply]
      ring
    have hνμ : ν ≪ μ := tilted_absolutelyContinuous _ _
    simp only [ht]
    rcases eq_zero_or_neZero μ with hμ | hμ
    · simp [hν, hμ, hasDerivAt_const]
    have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted h₀
    have h := hasDerivAt_integral_tilted_mul (hg.mono_ac hνμ) (hνμ.ae_le hgK) hφ
    rw [← sub_self t₀] at h
    exact h.comp_sub_const t₀ t₀
  · have ht (t : ℝ) : (μ.tilted fun x ↦ f x + t * g x) = 0 :=
      tilted_of_not_integrable fun h ↦ h₀ (hint t t₀ h)
    simp [hν, ht, hasDerivAt_const]

variable {R : Type*} [Fintype R]

/-- **The derivative of a mean over replicas.** Let `⟨·⟩` be the mean over independent samples
`σ r`, `r : R`, of the tilted measure `μ.tilted (f + t g)`, where `g` is bounded. The derivative of
`⟨φ⟩` in `t` is `⟨(∑ r, g (σ r) - n ⟨g⟩) φ⟩`, where `n` is the number of samples. Nothing is assumed
on `f`. -/
theorem hasDerivAt_integral_pi_tilted_add_mul (hg : AEStronglyMeasurable g μ)
    (hgK : ∀ᵐ x ∂μ, |g x| ≤ K) {φ : (R → α) → F} {t₀ : ℝ}
    (hφ : Integrable φ (Measure.pi fun _ ↦ μ.tilted fun x ↦ f x + t₀ * g x)) :
    HasDerivAt (fun t : ℝ ↦ ∫ σ, φ σ ∂Measure.pi fun _ ↦ μ.tilted fun x ↦ f x + t * g x)
      (∫ σ, (∑ r, g (σ r) - Fintype.card R * ∫ x, g x ∂μ.tilted fun x ↦ f x + t₀ * g x) • φ σ
        ∂Measure.pi fun _ ↦ μ.tilted fun x ↦ f x + t₀ * g x) t₀ := by
  by_cases hσ : SigmaFinite μ; swap
  · have h0 := Measure.tilted_of_not_sigmaFinite hσ
    rcases isEmpty_or_nonempty R with hR | ⟨⟨r⟩⟩
    · simp [h0, hasDerivAt_const]
    · have hp : (Measure.pi fun _ : R ↦ (0 : Measure α)) = 0 :=
        Measure.pi_eq_zero_of_eq_zero (k := r) rfl
      simp [h0, hp, hasDerivAt_const]
  set ν := μ.tilted fun x ↦ f x + t₀ * g x with hν
  have hνμ : ν ≪ μ := tilted_absolutelyContinuous _ _
  have hpi (t : ℝ) : (Measure.pi fun _ : R ↦ μ.tilted fun x ↦ f x + t * g x) =
      (Measure.pi fun _ : R ↦ μ).tilted fun σ ↦ ∑ r, f (σ r) + t * ∑ r, g (σ r) := by
    simp only [Measure.pi_tilted, Finset.sum_add_distrib, Finset.mul_sum]
  have hgr (r : R) : AEStronglyMeasurable (fun σ : R → α ↦ g (σ r)) (Measure.pi fun _ ↦ μ) :=
    hg.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ r)
  have hgKr : ∀ᵐ σ ∂Measure.pi fun _ : R ↦ μ, ∀ r, |g (σ r)| ≤ K :=
    ae_all_iff.2 fun r ↦ (Measure.quasiMeasurePreserving_eval (fun _ : R ↦ μ) r).ae hgK
  have hGK : ∀ᵐ σ ∂Measure.pi fun _ : R ↦ μ, |∑ r, g (σ r)| ≤ Fintype.card R * K := by
    filter_upwards [hgKr] with σ hσ
    have h := (Finset.abs_sum_le_sum_abs (fun r ↦ g (σ r)) Finset.univ).trans
      (Finset.sum_le_sum fun r _ ↦ hσ r)
    simpa using h
  have hG : AEStronglyMeasurable (fun σ : R → α ↦ ∑ r, g (σ r)) (Measure.pi fun _ ↦ μ) :=
    Finset.aestronglyMeasurable_fun_sum _ fun r _ ↦ hgr r
  have h := hasDerivAt_integral_tilted_add_mul (f := fun σ : R → α ↦ ∑ r, f (σ r)) (t₀ := t₀)
    hG hGK (φ := φ) (by rwa [← hpi])
  simp only [← hpi] at h
  refine h.congr_deriv ?_
  have hac : (Measure.pi fun _ : R ↦ ν) ≪ Measure.pi fun _ ↦ μ := by
    rw [hν, hpi]
    exact tilted_absolutelyContinuous _ _
  have hGφ : Integrable (fun σ ↦ (∑ r, g (σ r)) • φ σ) (Measure.pi fun _ ↦ ν) :=
    hφ.bdd_smul _ (hG.mono_ac hac) (hac.ae_le hGK)
  have hsub := integral_sub hGφ (hφ.smul (Fintype.card R * ∫ x, g x ∂ν))
  simp only [Pi.smul_apply, ← sub_smul, integral_smul] at hsub
  rw [hsub]
  congr 2
  -- the mean of the sum over the replicas
  rcases isEmpty_or_nonempty R with hR | ⟨⟨r⟩⟩
  · simp
  rcases eq_zero_or_isProbabilityMeasure ν with h0 | h1
  · have hp : (Measure.pi fun _ : R ↦ ν) = 0 := Measure.pi_eq_zero_of_eq_zero (k := r) h0
    simp only [← hν, hp]
    simp [h0]
  rw [integral_finsetSum _ fun r _ ↦ .of_bound ((hgr r).mono_ac hac) K
    (hac.ae_le (hgKr.mono fun σ hσ ↦ hσ r))]
  simp [integral_comp_eval (μ := fun _ : R ↦ ν) (hg.mono_ac hνμ)]

end MeasureTheory
