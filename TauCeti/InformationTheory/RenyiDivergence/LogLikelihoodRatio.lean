/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.RenyiDivergence.Basic
public import TauCeti.Probability.Moments.Basic
import TauCeti.InformationTheory.RenyiDivergence.Monotone

/-!
# Rényi divergence as a cumulant-generating function quotient

For `P ≪ Q` the Hellinger integral of positive order `α` is the exponential moment of
the log-likelihood ratio `llr P Q` under `P` at rate `α - 1`. Mathlib's `MeasureTheory.exp_neg_llr`
identifies the reverse density under `P`, so the formula also applies when the moment is infinite.
For probability measures `P ≪ Q`, a positive order `α ≠ 1` and a finite moment,
`renyiDiv_eq_ofReal_cgf_div` expresses the Rényi divergence in terms of the cumulant-generating
function.

For probability measures, infinite relative entropy forces every higher divergence to be infinite,
by monotonicity in the order (`TauCeti.klDiv_le_renyiDiv`). If some higher divergence is finite,
`TauCeti.tendsto_cgf_div_nhdsGT_zero` identifies the right limit at one with the mean
log-likelihood ratio, again giving relative entropy. These cases constitute
`MeasureTheory.Measure.tendsto_renyiDiv_nhdsGT_one`, which extends to finite measures by
normalization.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  arXiv:1206.2459v2, Theorem 3 and Theorem 5, equation (18).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} {α : ℝ}

/-- For positive orders and `P ≪ Q`, the Hellinger integral is the exponential moment of
the log-likelihood ratio under `P`, including when this moment is infinite. -/
theorem hellingerIntegral_eq_lintegral_exp_llr [SigmaFinite P] [SigmaFinite Q] (hα : 0 < α)
    (hPQ : P ≪ Q) :
    hellingerIntegral α P Q =
      ∫⁻ x, ENNReal.ofReal (exp ((α - 1) * llr P Q x)) ∂P := by
  rw [← hellingerIntegral_one_sub α Q P,
    hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl (sub_lt_self _ hα))]
  refine lintegral_congr_ae ?_
  filter_upwards [exp_neg_llr hPQ, Q.rnDeriv_lt_top P] with x hx hfin
  have heq : (α - 1) * llr P Q x = -llr P Q x * (1 - α) := by ring
  rw [heq, Real.exp_mul, ← ENNReal.ofReal_rpow_of_pos (exp_pos _), hx,
    ENNReal.ofReal_toReal hfin.ne]

/-- If `P ≪ Q` and the exponential moment is finite, the Rényi divergence of probability measures at
an order `α > 0`, `α ≠ 1`, is the truncated quotient of the cumulant-generating function of the
log-likelihood ratio by its argument `α - 1`. -/
theorem renyiDiv_eq_ofReal_cgf_div [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hα : 0 < α)
    (hα₁ : α ≠ 1) (hPQ : P ≪ Q)
    (hint : Integrable (fun x ↦ exp ((α - 1) * llr P Q x)) P) :
    renyiDiv α P Q = ENNReal.ofReal (cgf (llr P Q) P (α - 1) / (α - 1)) := by
  have hH : hellingerIntegral α P Q = ENNReal.ofReal (mgf (llr P Q) P (α - 1)) := by
    rw [hellingerIntegral_eq_lintegral_exp_llr hα hPQ, mgf,
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (exp_pos _).le)]
  have hpos := mgf_pos' (NeZero.ne P) hint
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα.ne' hα₁, hH,
    ENNReal.toReal_ofReal hpos.le, cgf]
  · rw [hH]
    exact ENNReal.ofReal_ne_zero_iff.mpr hpos
  · rw [hH]
    exact ENNReal.ofReal_ne_top

/-- Above order one, the Rényi divergence of finite measures, the first one nonzero, is finite
exactly when the first is absolutely continuous with respect to the second and the corresponding
positive exponential moment of the log-likelihood ratio exists under the first. -/
theorem renyiDiv_ne_top_iff_of_one_lt [IsFiniteMeasure P] [NeZero P] [IsFiniteMeasure Q]
    (hα : 1 < α) :
    renyiDiv α P Q ≠ ∞ ↔ P ≪ Q ∧ Integrable (fun x ↦ exp ((α - 1) * llr P Q x)) P := by
  have hpos := zero_lt_one.trans hα
  rw [renyiDiv_ne_top_iff hpos.ne' hα.ne', and_iff_right
    ((hellingerIntegral_eq_zero_iff_of_one_le hα.le).not.mpr (NeZero.ne P))]
  by_cases hac : P ≪ Q
  · rw [and_iff_right hac, hellingerIntegral_eq_lintegral_exp_llr hpos hac]
    exact lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (.of_forall fun _ ↦ (exp_pos _).le)
  · simp [hac, hellingerIntegral_eq_top_of_not_absolutelyContinuous hα hac]

/-- The limit of the Rényi divergence of probability measures as the order decreases to one. -/
private theorem tendsto_renyiDiv_nhdsGT_one_of_isProbabilityMeasure (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : klDiv P Q = ∞ ∨ ∃ β, 1 < β ∧ renyiDiv β P Q ≠ ∞) :
    Tendsto (fun α ↦ renyiDiv α P Q) (𝓝[>] 1) (𝓝 (klDiv P Q)) := by
  by_cases htop : klDiv P Q = ∞
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    exact le_antisymm (klDiv_le_renyiDiv (le_of_lt hα)) (htop ▸ le_top)
  obtain ⟨β, hβ, hfin⟩ := h.resolve_left htop
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp htop
  have hexp := ((renyiDiv_ne_top_iff_of_one_lt hβ).mp hfin).2
  have hshift : Tendsto (fun α : ℝ ↦ α - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (continuousAt_id (x := (1 : ℝ))).tendsto.sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with α hα using sub_pos.mpr hα
  rw [klDiv_of_ac_of_integrable hac hint, probReal_univ, probReal_univ, add_sub_cancel_right]
  have hlim := tendsto_cgf_div_nhdsGT_zero hint (sub_pos.mpr hβ) hexp
  refine (ENNReal.tendsto_ofReal (hlim.comp hshift)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hβ] with α hα
  exact (renyiDiv_eq_ofReal_cgf_div (zero_lt_one.trans hα.1) hα.1.ne' hac
    (integrable_exp_mul_of_nonneg_of_le hexp (sub_nonneg.mpr hα.1.le)
      (sub_le_sub hα.2 le_rfl))).symm

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- As the order decreases to one, the Rényi divergence of `P` from `Q` tends to the divergence of
order one, provided the latter is infinite or some higher order has finite divergence. This
hypothesis forces the normalization of `P` to be nonzero, so `P` is a finite nonzero measure. For
probability measures the limit is the relative entropy `klDiv P Q`, by `renyiDiv_one`. -/
theorem tendsto_renyiDiv_nhdsGT_one (P Q : Measure X)
    (h : renyiDiv 1 P Q = ∞ ∨ ∃ β, 1 < β ∧ renyiDiv β P Q ≠ ∞) :
    Tendsto (fun α ↦ renyiDiv α P Q) (𝓝[>] 1) (𝓝 (renyiDiv 1 P Q)) := by
  have hP : (P univ)⁻¹ • P ≠ 0 := by
    intro h0
    have hone : renyiDiv 1 P Q ≠ ∞ := by
      rw [← renyiDiv_inv_measure_univ_smul_of_ne_zero one_ne_zero, h0,
        renyiDiv_one_zero_measure_left]
      exact measure_ne_top _ _
    obtain ⟨β, hβ, hfin⟩ := h.resolve_left hone
    refine hfin ?_
    rw [← renyiDiv_inv_measure_univ_smul_of_ne_zero (zero_lt_one.trans hβ).ne', h0,
      renyiDiv_zero_measure_left hβ.ne']
  have : IsFiniteMeasure P := ⟨lt_top_iff_ne_top.mpr fun htop ↦ hP (by simp [htop])⟩
  have : NeZero P := ⟨fun h0 ↦ hP (by simp [h0])⟩
  by_cases hQtop : Q univ = ∞
  · simp only [renyiDiv_eq_top_of_measure_univ_eq_top _ P hQtop]
    exact tendsto_const_nhds
  have : IsFiniteMeasure Q := ⟨Ne.lt_top hQtop⟩
  rcases eq_zero_or_neZero Q with rfl | hQ
  · simp
  simp only [← renyiDiv_inv_measure_univ_smul _ P Q, renyiDiv_one] at h ⊢
  exact tendsto_renyiDiv_nhdsGT_one_of_isProbabilityMeasure _ _ h

end MeasureTheory.Measure
