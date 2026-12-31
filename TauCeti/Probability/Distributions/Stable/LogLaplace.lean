/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.LevyMeasure.Triplet
public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.RightInverse

/-!
# Identifying the spectrally positive stable law by its Laplace exponent

For `1 < α ≤ 2`, the Laplace exponent `s ↦ s ^ α` singles out a probability measure on
the whole real line. Its Nolan parameters are those of
`TauCeti.Probability.cgf_id_stableMeasure_stableScale`. The right inverse of this exponent
determines the first-passage transform of the associated Lévy process. The same scale
gives the jump density with coefficient `1 / Γ(-α)` by Euler's reflection formula.

See I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of
conditioned Galton–Watson trees*, Séminaire de Probabilités XLV (2013), p. 546, (6)–(7).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace TauCeti.Probability

variable {α : ℝ}

/-- **Characterization of the normalized stable law.** The Laplace exponent at strictly
positive arguments suffices. Finiteness of the exponential moments follows from the formula,
since the exponent would be zero at any argument without a finite moment. -/
theorem eq_stableMeasure_iff_logLaplace {μ : Measure ℝ} (hα : α ∈ Ioc 1 2) :
    μ = stableMeasure α 1 (stableScale α) (stableLocation α) ↔
      ∀ s : ℝ, 0 < s → logLaplace μ s = s ^ α := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ ?_⟩
  · rw [h, logLaplace_def, cgf_id_stableMeasure_stableScale hα hs.le]
  have : NeZero μ := ⟨by
    rintro rfl
    simpa [logLaplace_def] using h 1 one_pos⟩
  have := isProbabilityMeasure_stableMeasure (α := α) ⟨zero_lt_one.trans hα.1, hα.2⟩
    (β := 1) (by simp) (stableScale α) (stableLocation α)
  refine Measure.ext_of_eqOn_logLaplace (fun s hs ↦ ?_)
    (fun s hs ↦ integrable_exp_mul_stableMeasure abs_one _ _ (by linarith)) ?_
  · by_contra hn
    have he := h s hs
    rw [logLaplace_def, cgf_undef (X := id) hn] at he
    exact (Real.rpow_pos_of_pos hs α).ne he
  · intro s hs
    rw [h s hs, logLaplace_def, cgf_id_stableMeasure_stableScale hα (mem_Ioi.mp hs).le]

/-- For a power Laplace exponent, the nonnegative root is unique. -/
theorem _root_.TauCeti.logLaplaceRightInv_of_eq_rpow {μ : Measure ℝ} (hα : α ≠ 0)
    (h : ∀ s : ℝ, 0 ≤ s → logLaplace μ s = s ^ α) {q : ℝ} (hq : 0 ≤ q) :
    logLaplaceRightInv μ q = q ^ α⁻¹ := by
  rw [logLaplaceRightInv_def, ← csSup_singleton (q ^ α⁻¹)]
  congr 1
  ext s
  simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun ⟨hs, he⟩ ↦ ?_, ?_⟩
  · rw [h s hs] at he
    exact (Real.eq_rpow_inv hs hq hα).2 he
  · rintro rfl
    have hs := Real.rpow_nonneg hq α⁻¹
    exact ⟨hs, by rw [h _ hs, Real.rpow_inv_rpow hq hα]⟩

/-- The largest nonnegative root of the normalized stable Laplace exponent at `q ≥ 0`
is `q ^ (1 / α)`, including at `q = 0`. -/
theorem logLaplaceRightInv_stableMeasure (hα : α ∈ Ioc 1 2) {q : ℝ} (hq : 0 ≤ q) :
    logLaplaceRightInv (stableMeasure α 1 (stableScale α) (stableLocation α)) q = q ^ α⁻¹ := by
  refine logLaplaceRightInv_of_eq_rpow (zero_lt_one.trans hα.1).ne' ?_ hq
  intro s hs
  rw [logLaplace_def, cgf_id_stableMeasure_stableScale hα hs]

/-- Euler's reflection formula gives the normalization of the positive jump density. -/
private theorem stableScale_rpow_mul_levyCoeff (hα : α ∈ Ioc 1 2) :
    (stableScale α : ℝ) ^ α * (Real.Gamma (1 + α) * Real.sin (π * α / 2) / π * 2) =
      (Real.Gamma (-α))⁻¹ := by
  have hg := Real.Gamma_mul_Gamma_one_sub (-α)
  rw [sub_neg_eq_add, mul_neg, Real.sin_neg] at hg
  have hpos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith [hα.1])
  have hsin : Real.sin (π * α) = 2 * Real.sin (π * α / 2) * Real.cos (π * α / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [stableScale_rpow hα, (eq_div_iff hpos.ne').2 hg, inv_div, div_div_eq_mul_div, hsin]
  ring

/-- **Lévy measure in the Laplace normalization.** With scale `s_α` and skewness one,
the jump density is `x ^ (-(α + 1)) / Γ(-α)` on the positive half-line, independently
of the location. At `α = 2` the density vanishes since Lean gives `Γ(-2) = 0`. -/
theorem _root_.TauCeti.HasLevyTriplet.levyMeasure_of_stableMeasure_stableScale
    {T : LevyTriplet} {m : ℝ} (h : HasLevyTriplet (stableMeasure α 1 (stableScale α) m) T)
    (hα : 1 < α) :
    T.levyMeasure = volume.withDensity (fun x : ℝ ↦
      if 0 < x then ENNReal.ofReal (x ^ (-(α + 1)) / Real.Gamma (-α)) else 0) := by
  have hα : α ∈ Ioc 1 2 :=
    ⟨hα, (isProbabilityMeasure_stableMeasure_iff.1 h.isProbabilityMeasure).1.2⟩
  rw [h.levyMeasure_of_stableMeasure]
  rcases hα.2.eq_or_lt with rfl | hlt
  · have hg : Real.Gamma (-2) = 0 := by simpa using Real.Gamma_neg_nat_eq_zero 2
    simp [stableLevyMeasure_eq_zero_of_not, hg]
  have hs := coe_stableScale_pos hα
  rw [← map_const_mul_stableLevyMeasure _ _ hs,
    map_const_mul_stableLevyMeasure_eq_withDensity ⟨zero_lt_one.trans hα.1, hlt⟩
      (by simp) hs, sub_self, mul_zero, Real.toNNReal_zero, one_add_one_eq_two,
    mul_assoc _ _ (2 : ℝ), stableScale_rpow_mul_levyCoeff hα]
  congr 1 with x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, hx.not_gt]
  · simp
  · rw [powerLevyDensity_of_pos _ _ _ hx, ite_eq_left hx, ENNReal.ofNNReal_toNNReal,
      ← ENNReal.ofReal_mul' (by positivity), neg_add', div_eq_inv_mul]

end TauCeti.Probability
