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

Let `g` be `μ`-almost everywhere strongly measurable and essentially bounded, and let `φ` be
integrable for the tilted measure `μ.tilted (f + t₀ g)`. Then the mean of `φ` under
`μ.tilted (f + t g)` is differentiable in `t` at `t₀`, and its derivative is the covariance of `g`
and `φ` under this measure: `d/dt ⟨φ⟩ = ⟨g φ⟩ - ⟨g⟩ ⟨φ⟩`. For `n` independent samples ("replicas")
of the tilted measure and a function `φ` of all of them that is integrable for their joint law at
`t₀`, this becomes
`d/dt ⟨φ⟩ = ⟨(∑ r, g (σ r) - n ⟨g⟩) φ⟩`.

If `exp ∘ f` is not integrable, all the tilted measures are zero, and the formulas are still true.

## Main results

* `MeasureTheory.AEStronglyMeasurable.hasDerivAt_integral_tilted_add_mul`: the derivative of the
  mean.
* `MeasureTheory.AEStronglyMeasurable.hasDerivAt_integral_pi_tilted_add_mul`: the derivative of the
  mean over replicas.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace MeasureTheory

variable {α F : Type*} {mα : MeasurableSpace α} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure α} {f g : α → ℝ} {K : ℝ}

/-- The derivative at `0` of the mean of `φ` under `μ.tilted (t g)`, for a bounded `g` and a
probability measure `μ`. -/
private theorem hasDerivAt_integral_tilted_mul [IsProbabilityMeasure μ]
    (hg : AEStronglyMeasurable g μ) (hgK : ∀ᵐ x ∂μ, |g x| ≤ K) {φ : α → F} (hφ : Integrable φ μ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, φ x ∂μ.tilted fun x ↦ t * g x)
      (∫ x, g x • φ x ∂μ - (∫ x, g x ∂μ) • ∫ x, φ x ∂μ) 0 := by
  have hN := hg.hasDerivAt_integral_exp_mul_smul hgK hφ 0
  have hZ : HasDerivAt (fun t : ℝ ↦ ∫ x, exp (t * g x) ∂μ) (∫ x, g x ∂μ) 0 := by
    simpa using hg.hasDerivAt_integral_exp_mul_smul hgK (integrable_const (1 : ℝ)) 0
  have h := (hZ.inv (by simp)).smul hN
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  · simp [sub_eq_add_neg]
  · simp only [integral_tilted, div_eq_inv_mul, mul_smul, integral_smul, Pi.smul_apply',
      Pi.inv_apply]

/-- **The derivative of a mean under a tilted measure.** Let `g` be `μ`-almost everywhere
strongly measurable and essentially bounded, and let `φ` be integrable for `μ.tilted (f + t₀ g)`.
The mean of `φ` under `μ.tilted (f + t g)` has the derivative `⟨g φ⟩ - ⟨g⟩ ⟨φ⟩` at `t = t₀`, where
`⟨·⟩` is the mean under `μ.tilted (f + t₀ g)`. Nothing is assumed on `f`: if `exp ∘ f`
is not integrable, all these measures are zero. -/
theorem AEStronglyMeasurable.hasDerivAt_integral_tilted_add_mul (hg : AEStronglyMeasurable g μ)
    (hgK : ∀ᵐ x ∂μ, |g x| ≤ K) {φ : α → F} {t₀ : ℝ}
    (hφ : Integrable φ (μ.tilted fun x ↦ f x + t₀ * g x)) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, φ x ∂μ.tilted fun x ↦ f x + t * g x)
      (∫ x, g x • φ x ∂(μ.tilted fun x ↦ f x + t₀ * g x) -
        (∫ x, g x ∂μ.tilted fun x ↦ f x + t₀ * g x) • ∫ x, φ x ∂μ.tilted fun x ↦ f x + t₀ * g x)
      t₀ := by
  set ν := μ.tilted fun x ↦ f x + t₀ * g x with hν
  have hint (s t : ℝ) (h : Integrable (fun x ↦ exp (f x + s * g x)) μ) :
      Integrable (fun x ↦ exp (f x + t * g x)) μ := by
    refine (TauCeti.integrable_exp_inner_smul hg hgK h (t - s)).congr (.of_forall fun x ↦ ?_)
    simp only [Real.inner_apply, smul_eq_mul, ← exp_add]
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
`σ r`, `r : R`, of the tilted measure `μ.tilted (f + t g)`, where `g` is `μ`-almost everywhere
strongly measurable and essentially bounded. Let `φ` be integrable for the joint law of the samples
at `t = t₀`. The derivative of `⟨φ⟩` at `t₀` is `⟨(∑ r, g (σ r) - n ⟨g⟩) φ⟩`, where `n` is the
number of samples. Nothing is assumed on `f`. -/
theorem AEStronglyMeasurable.hasDerivAt_integral_pi_tilted_add_mul (hg : AEStronglyMeasurable g μ)
    (hgK : ∀ᵐ x ∂μ, |g x| ≤ K) {φ : (R → α) → F} {t₀ : ℝ}
    (hφ : Integrable φ (Measure.pi fun _ ↦ μ.tilted fun x ↦ f x + t₀ * g x)) :
    HasDerivAt (fun t : ℝ ↦ ∫ σ, φ σ ∂Measure.pi fun _ ↦ μ.tilted fun x ↦ f x + t * g x)
      (∫ σ, (∑ r, g (σ r) - Fintype.card R * ∫ x, g x ∂μ.tilted fun x ↦ f x + t₀ * g x) • φ σ
        ∂Measure.pi fun _ ↦ μ.tilted fun x ↦ f x + t₀ * g x) t₀ := by
  by_cases hσ : SigmaFinite μ; swap
  · have h0 := Measure.tilted_of_not_sigmaFinite hσ
    rcases isEmpty_or_nonempty R with hR | hR <;> simp [h0, hasDerivAt_const]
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
  have h := hG.hasDerivAt_integral_tilted_add_mul (f := fun σ : R → α ↦ ∑ r, f (σ r)) (t₀ := t₀)
    hGK (φ := φ) (by rwa [← hpi])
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
