/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.HigherPole.DelangeWeight
public import TauCeti.NumberTheory.LSeries.HigherPole.SquaredSinc
import TauCeti.Analysis.Convolution.AtInfinity

/-!
# Squared-sinc smoothing of Delange's model

`TauCeti.HigherPoleTauberian.tendsto_integral_delangeWeight_mul_pow_mul_squaredSinc`
gives the limit of the squared-sinc smoothing of the normalised profile `w_k(t) t^k`
on the positive half-line. There the profile is the regularised lower incomplete Gamma
function `P(k + 1, t)` by `delangeWeight_mul_pow_eq_regularizedGamma`.
The kernel has mass one for positive bandwidth (`squaredSinc_mass`), so the limit is one,
a special case of `MeasureTheory.tendsto_convolution_atTop`. Restoring the leading
factor `A/k!` gives the model term in the smoothed Delange–Ikehara limit.

## References

* H. Delange, *Généralisation du théorème de Ikehara*, Ann. Sci. École Norm. Sup. (3) 71 (1954),
  213–242, §3.3.5.
-/

public section

open Filter MeasureTheory Set Real
open scoped Convolution Topology

namespace TauCeti.HigherPoleTauberian

/-- The squared-sinc smoothing of the normalized model profile is integrable at each center. -/
theorem integrableOn_delangeWeight_mul_pow_mul_squaredSinc (k : ℕ) (ell T : ℝ) :
    IntegrableOn (fun t ↦ delangeWeight k t * t ^ k * squaredSinc ell (t - T)) (Ioi 0) := by
  have hkernel : Integrable (fun t ↦ squaredSinc ell (t - T)) :=
    (measurePreserving_sub_right volume T).integrable_comp_of_integrable
      (integrable_squaredSinc ell)
  have hmodel : Continuous (fun t : ℝ ↦ delangeWeight k t * t ^ k) :=
    (continuous_delangeWeight k).mul (continuous_id.pow k)
  refine (hkernel.integrableOn (s := Ioi 0)).bdd_mul (c := 1) hmodel.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (mul_nonneg (delangeWeight_nonneg ht.le) (pow_nonneg ht.le _))]
  exact (delangeWeight_mul_pow_lt_one ht.le).le

/-- The squared-sinc smoothing of the normalised model tends to one for each positive
bandwidth (Delange, 1954, §3.3.5). -/
theorem tendsto_integral_delangeWeight_mul_pow_mul_squaredSinc (k : ℕ) {ell : ℝ}
    (hell : 0 < ell) :
    Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0, delangeWeight k t * t ^ k * squaredSinc ell (t - T))
      atTop (𝓝 1) := by
  let f : ℝ → ℝ := (Ioi 0).indicator (fun t ↦ delangeWeight k t * t ^ k)
  have hf : AEStronglyMeasurable f volume :=
    ((continuous_delangeWeight k).mul (continuous_id.pow k)).aestronglyMeasurable.indicator
      measurableSet_Ioi
  have hbound : ∀ᵐ t ∂volume, ‖f t‖ ≤ 1 := .of_forall fun t ↦ by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [f, indicator_of_mem ht, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (delangeWeight_nonneg ht.le) (pow_nonneg ht.le _))]
      exact (delangeWeight_mul_pow_lt_one ht.le).le
    · simp only [f, indicator_of_notMem ht, norm_zero, zero_le_one]
  have hlim : Tendsto f atTop (𝓝 1) := (tendsto_delangeWeight_mul_pow_atTop k).congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht' : t ∈ Ioi (0 : ℝ) := ht
    exact (indicator_of_mem ht' (fun u ↦ delangeWeight k u * u ^ k)).symm
  have h := tendsto_convolution_atTop (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_squaredSinc ell) hf hbound hlim
  rw [squaredSinc_mass hell, ContinuousLinearMap.lsmul_apply, one_smul] at h
  refine h.congr fun T ↦ ?_
  rw [convolution_lsmul_swap, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hsymm : squaredSinc ell (T - t) = squaredSinc ell (t - T) := by
    simpa only [neg_sub] using squaredSinc_neg_right ell (t - T)
  simp only [f, hsymm, indicator_apply, smul_eq_mul, ite_mul, zero_mul,
    mul_comm (squaredSinc ell (t - T))]

variable {ell ω : ℝ}

/-- For positive bandwidth `ell` and `|ω| ≥ 2 * ell`, the squared-sinc average of `cos (ω * t)`
still tends to zero as the center tends to infinity when the kernel is restricted to positive
time and multiplied by the normalized Delange weight. -/
theorem tendsto_integral_cos_mul_delangeWeight_mul_pow_mul_squaredSinc (k : ℕ)
    (hell : 0 < ell) (hω : 2 * ell ≤ |ω|) :
    Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0,
      cos (ω * t) * (delangeWeight k t * t ^ k * squaredSinc ell (t - T))) atTop (𝓝 0) := by
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_integral_delangeWeight_mul_pow_mul_squaredSinc k hell)
  rw [sub_self] at hlim
  refine squeeze_zero_norm (fun T ↦ ?_) hlim
  let K := fun t ↦ squaredSinc ell (t - T)
  let W := (Ioi (0 : ℝ)).indicator (fun t ↦ delangeWeight k t * t ^ k * K t)
  have hK : Integrable K := (integrable_squaredSinc ell).comp_sub_right T
  have hW : Integrable W :=
    (integrableOn_delangeWeight_mul_pow_mul_squaredSinc k ell T).integrable_indicator
      measurableSet_Ioi
  have hle : W ≤ K := by
    refine Set.indicator_le' (fun t ht ↦ ?_) (fun t _ ↦ squaredSinc_nonneg hell.le _)
    exact mul_le_of_le_one_left (squaredSinc_nonneg hell.le _)
      (delangeWeight_mul_pow_lt_one ht.le).le
  have hc : Continuous (fun t ↦ cos (ω * t)) := by fun_prop
  have hb : ∀ᵐ t ∂volume, ‖cos (ω * t)‖ ≤ 1 :=
    .of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  -- The positive difference K - W controls the error even after modulation.
  have h := norm_integral_le_of_norm_le
    (f := fun t ↦ cos (ω * t) * K t - cos (ω * t) * W t) (hK.sub' hW) (by
      filter_upwards [hb] with t ht
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hle t))]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (hle t)) ht)
  rw [integral_sub (hK.bdd_mul hc.aestronglyMeasurable hb)
    (hW.bdd_mul hc.aestronglyMeasurable hb), integral_sub hK hW] at h
  simp only [K, W, ← indicator_mul_right _ (fun t ↦ cos (ω * t)),
    integral_indicator measurableSet_Ioi,
    integral_cos_mul_squaredSinc_sub_eq_zero hell hω, zero_sub, norm_neg,
    integral_sub_right_eq_self (squaredSinc ell) T, squaredSinc_mass hell] at h
  exact h

/-- At or above the cutoff frequency, the smoothing of the oscillating model is integrable
at every center and tends to the constant term as the center tends to infinity. -/
theorem integrableOn_and_tendsto_integral_oscillating_model (k : ℕ)
    (hell : 0 < ell) (hω : 2 * ell ≤ |ω|) (a C δ : ℝ) :
    let α := fun t ↦ (C + δ * cos (ω * t)) * exp (a * t) * t ^ k
    (∀ T : ℝ, IntegrableOn (fun t ↦
      delangeWeight k t * exp (-a * t) * α t * squaredSinc ell (t - T)) (Ioi 0)) ∧
    Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0,
      delangeWeight k t * exp (-a * t) * α t * squaredSinc ell (t - T)) atTop (𝓝 C) := by
  intro α
  let m := fun T t ↦ delangeWeight k t * t ^ k * squaredSinc ell (t - T)
  have hm (T : ℝ) : IntegrableOn (m T) (Ioi 0) :=
    integrableOn_delangeWeight_mul_pow_mul_squaredSinc k ell T
  have hc (T : ℝ) : IntegrableOn (fun t ↦ cos (ω * t) * m T t) (Ioi 0) := by
    refine (hm T).bdd_mul (c := 1) (by fun_prop) (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_cos_le_one _
  have heq (T t : ℝ) :
      delangeWeight k t * exp (-a * t) * α t * squaredSinc ell (t - T) =
        C * m T t + δ * (cos (ω * t) * m T t) := by
    dsimp only [α, m]
    rw [neg_mul, exp_neg]
    field_simp
  simp_rw [heq]
  refine ⟨fun T ↦ ((hm T).const_mul C).fun_add ((hc T).const_mul δ), ?_⟩
  have h := ((tendsto_integral_delangeWeight_mul_pow_mul_squaredSinc k hell).const_mul C).add
    ((tendsto_integral_cos_mul_delangeWeight_mul_pow_mul_squaredSinc k hell hω).const_mul δ)
  rw [mul_one, mul_zero, add_zero] at h
  refine h.congr fun T ↦ ?_
  rw [integral_add ((hm T).const_mul C) ((hc T).const_mul δ), integral_const_mul,
    integral_const_mul]

end TauCeti.HigherPoleTauberian
