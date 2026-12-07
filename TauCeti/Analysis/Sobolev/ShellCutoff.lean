/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Embedding

/-!
# The cutoff error at the critical Sobolev exponent

Let `E` have dimension `n`, and let `1/p⋆ + 1/n = 1/p`. A cutoff `χ` at scale `r`, whose derivative
has size at most `K / r` and is supported on the shell `r ≤ ‖x‖ ≤ 2r`, satisfies the
scale-invariant bound

`‖f ∇χ‖_p ≤ 2K |B₁|^{1/n} ‖f‖_{L^{p⋆}(‖x‖ ≥ r)}`

for every additive Haar measure
(`TauCeti.eLpNorm_smul_gradient_le_mul_eLpNorm_restrict_compl_ball`). It follows from Hölder's
inequality on the shell, whose measure is at most `(2r)ⁿ |B₁|`. Since the right side tends to zero
as `r → ∞` for `f ∈ L^{p⋆}`, this is the estimate that makes cutoff arguments work at the critical
exponent, where `f` itself need not lie in `Lᵖ`.
-/

public section

namespace TauCeti

open MeasureTheory Metric Module Set
open scoped ENNReal Gradient

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p pstar : ℝ≥0∞}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise, `f ∇χ` is dominated by `(K / r) f` on the shell `r ≤ ‖x‖ ≤ 2r` and vanishes off it,
when the derivative of `χ` has norm at most `K / r` and vanishes off that shell. -/
private theorem norm_smul_gradient_le_indicator {f χ : E → ℝ} {r K : ℝ} (hK : 0 ≤ K) (hr : 0 < r)
    (hin : ∀ x, ‖x‖ < r → fderiv ℝ χ x = 0) (hout : ∀ x, 2 * r < ‖x‖ → fderiv ℝ χ x = 0)
    (hbound : ∀ x, ‖fderiv ℝ χ x‖ ≤ K / r) (x : E) :
    ‖f x • ∇ χ x‖ ≤ ‖((K / r) • (closedBall 0 (2 * r) \ ball 0 r).indicator f) x‖ := by
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_gradient_eq_norm_fderiv,
    Real.norm_of_nonneg (div_nonneg hK hr.le)]
  by_cases hx : x ∈ closedBall 0 (2 * r) \ ball 0 r
  · rw [indicator_of_mem hx, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
  · have hzero : fderiv ℝ χ x = 0 := by
      simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_and, not_lt] at hx
      by_cases h : ‖x‖ < r
      · exact hin x h
      · exact hout x (lt_of_not_ge fun h' => hx h' (not_lt.1 h))
    rw [hzero, norm_zero, mul_zero]
    positivity

/-- **The cutoff error at the critical exponent.** Let `1/p⋆ + 1/n = 1/p`, where
`n` is the dimension of `E`, and let `χ` be a function whose derivative has norm at most `K / r`
and vanishes where `‖x‖ < r` and where `2 r < ‖x‖`. Then for every almost everywhere strongly
measurable `f`, `‖f ∇χ‖_p ≤ 2K |B₁|^{1/n} ‖f‖_{L^{p⋆}(‖x‖ ≥ r)}`, where `|B₁|` is the measure of
the unit ball. The constant does not depend on the scale `r`. -/
theorem eLpNorm_smul_gradient_le_mul_eLpNorm_restrict_compl_ball
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {f : E → ℝ}
    (hf : AEStronglyMeasurable f mu) {χ : E → ℝ} {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hin : ∀ x, ‖x‖ < r → fderiv ℝ χ x = 0) (hout : ∀ x, 2 * r < ‖x‖ → fderiv ℝ χ x = 0)
    (hbound : ∀ x, ‖fderiv ℝ χ x‖ ≤ K / r) :
    eLpNorm (fun x => f x • ∇ χ x) p mu ≤
      ENNReal.ofReal (2 * K) * mu (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹ *
        eLpNorm f pstar (mu.restrict (ball 0 r)ᶜ) := by
  have hm : AEStronglyMeasurable (fun x => f x • ∇ χ x) mu :=
    hf.smul (measurable_gradient χ).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hm]
    exact zero_le
  have hn0 : finrank ℝ E ≠ 0 := ne_zero_of_inv_add_inv_eq_inv hp0 hexp
  have hppstar : p ≤ pstar := by
    rw [← ENNReal.inv_le_inv, ← hexp]
    exact le_self_add
  -- The exponent of Hölder's inequality on the shell is `1/p - 1/p⋆ = 1/n`.
  have hexpR : 1 / p.toReal - 1 / pstar.toReal = (finrank ℝ E : ℝ)⁻¹ := by
    rw [one_div, one_div, ← toReal_inv_add_inv_eq_inv hp0 hexp]
    ring
  set S : Set E := closedBall 0 (2 * r) \ ball 0 r
  have hS : MeasurableSet S := measurableSet_closedBall.diff measurableSet_ball
  have hshell : mu S ≤ ENNReal.ofReal ((2 * r) ^ finrank ℝ E) * mu (ball 0 1) := by
    rw [← Measure.addHaar_closedBall mu (0 : E) (by positivity)]
    exact measure_mono sdiff_subset
  calc eLpNorm (fun x => f x • ∇ χ x) p mu
      ≤ eLpNorm ((K / r) • S.indicator f) p mu :=
        eLpNorm_mono hm (norm_smul_gradient_le_indicator hK hr hin hout hbound)
    _ = ENNReal.ofReal (K / r) * eLpNorm f p (mu.restrict S) := by
        rw [eLpNorm_const_smul, eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
          Real.eNorm_of_nonneg (by positivity)]
    _ ≤ ENNReal.ofReal (K / r) *
          (eLpNorm f pstar (mu.restrict S) * (mu S) ^ (finrank ℝ E : ℝ)⁻¹) := by
        gcongr
        have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hppstar (hf.restrict (s := S))
        rwa [hexpR, Measure.restrict_apply_univ] at h
    _ ≤ ENNReal.ofReal (K / r) * (eLpNorm f pstar (mu.restrict (ball 0 r)ᶜ) *
          (ENNReal.ofReal (2 * r) * mu (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹)) := by
        gcongr
        · exact sdiff_subset_compl _ _
        · calc mu S ^ (finrank ℝ E : ℝ)⁻¹
              ≤ (ENNReal.ofReal ((2 * r) ^ finrank ℝ E) * mu (ball 0 1)) ^
                  (finrank ℝ E : ℝ)⁻¹ := by gcongr
            _ = ENNReal.ofReal (2 * r) * mu (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹ := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.ofReal_pow (by positivity), ENNReal.pow_rpow_inv_natCast hn0]
    _ = ENNReal.ofReal (2 * K) * mu (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹ *
          eLpNorm f pstar (mu.restrict (ball 0 r)ᶜ) := by
        have h2K : ENNReal.ofReal (K / r) * ENNReal.ofReal (2 * r) = ENNReal.ofReal (2 * K) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        rw [← h2K]
        ring

end TauCeti
