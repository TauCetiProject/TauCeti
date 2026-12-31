/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.LawOfTheIteratedLogarithm.Kolmogorov
import TauCeti.Analysis.Asymptotics.Sum.Rpow
import TauCeti.Analysis.SpecialFunctions.Log.LogLog
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Weighted random signs in the law of the iterated logarithm

For independent signs with deterministic real weights, the variance clock is the sum of
the squared weights. The size of the last weight relative to this clock matters.

* `weighted_khinchin_lil` applies `ProbabilityTheory.iIndepFun.kolmogorov_lil` to signed weights.
* `tendsto_sum_rpow_atTop_and_tendsto_rpow_div_sqrt_div_log_log_zero` shows that for weights
  `(k + 1) ^ α` with `α ≥ -1/2`, the variance diverges and Kolmogorov's growth condition holds.
* `khinchin_lil_rpow` gives the resulting almost sure upper and lower limits for these weights.

For `α < -1/2` the variances stay bounded. The law then fails for `α = -1`: the variances stay
below `π ^ 2 / 6 < exp 1`, so the normalisation `√(2 * B n * log (log (B n)))` vanishes and every
quotient is `0`.

See `TauCeti.Examples.Probability.LawOfTheIteratedLogarithm` for the counterexample with
weights `2 ^ k`, where the normalised sums tend to zero on every sign path, and for the weights
`(2 ^ k)⁻¹`, where the variance stays bounded and every normalised sum is zero.

## Reference

A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101
(1929), 126–135, conditions I and II and display (2) on p. 126.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {B : ℕ → ℝ}

/-- For independent random signs, suppose the sum `B n` of the squared weights tends to
infinity and `w k / √(B (k + 1) / log log B (k + 1))` tends to zero. Then almost surely the
weighted sums divided by `√(2 B n log log B n)` have upper limit `1` and lower limit `-1`.
The weights may change sign. -/
theorem weighted_khinchin_lil (hlaw : ∀ k, HasLaw (X k) rademacherMeasure P)
    (hindep : iIndepFun X P) {w : ℕ → ℝ} (hB : ∀ n, B n = ∑ i ∈ range n, w i ^ 2)
    (htop : Tendsto B atTop atTop)
    (hm : Tendsto (fun k ↦ w k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P,
      limsup (fun n ↦ (((∑ i ∈ range n, w i * X i ω) /
        √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop = 1 ∧
      liminf (fun n ↦ (((∑ i ∈ range n, w i * X i ω) /
        √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop = -1 := by
  have hi : iIndepFun (fun k ω ↦ w k * X k ω) P :=
    hindep.comp (fun k x ↦ w k * x) (by intro k; fun_prop)
  refine hi.kolmogorov_lil (m := fun k ↦ |w k|)
    (fun k ↦ (hlaw k).aemeasurable.const_mul _) ?_ ?_ ?_ htop ?_
  · intro k
    rw [integral_const_mul, (hlaw k).integral_rademacherMeasure, mul_zero]
  · intro k
    filter_upwards [(hlaw k).ae_norm_eq_one_of_rademacherMeasure] with ω hω
    simp [abs_mul, ← Real.norm_eq_abs, hω]
  · intro n
    rw [hB]
    exact sum_congr rfl fun i _ ↦ by
      simp [mul_pow, integral_const_mul, (hlaw i).integral_pow_rademacherMeasure]
  · simpa only [abs_zero, abs_div, abs_of_nonneg (sqrt_nonneg _)] using hm.abs

open Asymptotics in
/-- For power weights with exponent at least `-1/2`, the variance clock diverges and
the last weight is negligible on Kolmogorov's scale. -/
theorem tendsto_sum_rpow_atTop_and_tendsto_rpow_div_sqrt_div_log_log_zero {α : ℝ} (hα : -1 / 2 ≤ α)
    (hB : ∀ n, B n = ∑ i ∈ range n, ((i : ℝ) + 1) ^ (α * 2)) :
    Tendsto B atTop atTop ∧
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ α /
      √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0) := by
  have htop : Tendsto B atTop atTop :=
    (tendsto_sum_range_add_one_rpow_atTop (by linarith)).congr fun n ↦ (hB n).symm
  refine ⟨htop, ?_⟩
  rcases le_total α 0 with hα0 | hα0
  · -- For `α ≤ 0` the weights are at most `1`. This covers the endpoint `α = -1/2`.
    exact tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := 1) (.of_forall fun k ↦ by positivity)
      (.of_forall fun k ↦ rpow_le_one_of_one_le_of_nonpos
        (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hα0)
      ((tendsto_sqrt_atTop.comp tendsto_div_log_log_atTop).comp
        (htop.comp (tendsto_add_atTop_nat 1)))
  let c := α * 2 + 1
  have hc : 0 < c := by unfold c; linarith
  have hθ : B =Θ[atTop] fun n : ℕ ↦ ((n : ℝ) + 1) ^ c := by
    have h := (isTheta_sum_Ico_rpow_rpow_add_one_iff.mpr
      (by linarith : -1 < α * 2)).comp_tendsto (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, sum_Ico_eq_sum_range, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one, add_comm (1 : ℝ), ← hB, c] using h
  -- Taking the c-th root of the upper bound gives log log (B n) = o(n + 1).
  have hlog : (fun n ↦ log (log (B n))) =o[atTop] fun n : ℕ ↦ (n : ℝ) + 1 := by
    have hroot := hθ.1.rpow (inv_pos.mpr hc).le (.of_forall fun _ ↦ by positivity)
    have h := (isLittleO_log_rpow_atTop (inv_pos.mpr hc)).comp_tendsto htop
    refine (isLittleO_log_id_atTop.comp_tendsto (tendsto_log_atTop.comp htop)).trans_isBigO ?_
    exact (h.trans_isBigO (hroot.congr_right fun _ ↦ rpow_rpow_inv (by positivity) hc.ne')).isBigO
  have hw : (fun n : ℕ ↦ (n : ℝ) ^ (α * 2)) =O[atTop] fun n : ℕ ↦ ((n : ℝ) + 1) ^ (α * 2) := by
    simpa only [Function.comp_def, one_mul, rpow_one, add_comm (1 : ℝ)] using
      (isTheta_one_add_rpow_rpow_atTop one_pos (α * 2)).2.comp_tendsto
        tendsto_natCast_atTop_atTop
  -- The matching lower bound absorbs the product in the squared ratio.
  have hsq : (fun n : ℕ ↦ (n : ℝ) ^ (α * 2) * log (log (B n))) =o[atTop] B := by
    refine ((hw.mul_isLittleO hlog).congr_right ?_).trans_isBigO hθ.2
    exact fun n ↦ (rpow_add_one (by positivity : (n : ℝ) + 1 ≠ 0) _).symm
  have hlim := hsq.tendsto_div_nhds_zero.sqrt.comp (tendsto_add_atTop_nat 1)
  rw [sqrt_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add_one]
  rw [rpow_mul (by positivity), rpow_two, ← div_div_eq_mul_div, sqrt_div (sq_nonneg _),
    sqrt_sq (by positivity)]

/-- Independent signs weighted by `(k + 1) ^ α` obey the law of the iterated logarithm
for every real exponent `α ≥ -1/2`, including constant weights at `α = 0`. -/
theorem khinchin_lil_rpow (hlaw : ∀ k, HasLaw (X k) rademacherMeasure P)
    (hindep : iIndepFun X P) {α : ℝ} (hα : -1 / 2 ≤ α)
    (hB : ∀ n, B n = ∑ i ∈ range n, ((i : ℝ) + 1) ^ (α * 2)) :
    ∀ᵐ ω ∂P,
      limsup (fun n ↦ (((∑ i ∈ range n, ((i : ℝ) + 1) ^ α * X i ω) /
        √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop = 1 ∧
      liminf (fun n ↦ (((∑ i ∈ range n, ((i : ℝ) + 1) ^ α * X i ω) /
        √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop = -1 := by
  obtain ⟨htop, hm⟩ :=
    tendsto_sum_rpow_atTop_and_tendsto_rpow_div_sqrt_div_log_log_zero hα hB
  refine weighted_khinchin_lil hlaw hindep ?_ htop hm
  intro n
  rw [hB]
  exact sum_congr rfl fun i _ ↦ by rw [rpow_mul (by positivity), rpow_two]

end TauCeti.Probability
