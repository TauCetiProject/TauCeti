/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Analysis.Asymptotics.Sum.Rpow
import TauCeti.Analysis.SpecialFunctions.Log.LogLog
import TauCeti.Probability.LawOfTheIteratedLogarithm.Kolmogorov

/-!
# Kolmogorov's law of the iterated logarithm for weighted signs

Let `ε 0, ε 1, …` be independent random signs, each taking the values `1` and `-1` with
probability `1 / 2`, and let `w k` be real weights. The weighted sum `∑ i < n, w i * ε i` has
variance `B n = ∑ i < n, w i ^ 2`, and its summands are bounded by `|w i|`. Kolmogorov's law of the
iterated logarithm therefore applies as soon as `B n → ∞` and
`|w k| = o(√(B (k + 1) / log (log (B (k + 1)))))`: almost surely the normalised sums
`(∑ i < n, w i * ε i) / √(2 * B n * log (log (B n)))` have upper limit `1` and lower limit `-1`.

For polynomial weights `w k = (k + 1) ^ α` the variance `B n = ∑ i < n, (i + 1) ^ (2 * α)` grows
like `n ^ (2 * α + 1) / (2 * α + 1)` when `α > -1 / 2` and like `log n` when `α = -1 / 2`, and the
condition on the weights holds. So the law holds for every `α ≥ -1 / 2`, although the summands are
not identically distributed. For `α < -1 / 2` the variances stay bounded and the law fails: for
`α = -1` they stay below `π ^ 2 / 6 < exp 1`, the normalisation `√(2 * B n * log (log (B n)))`
vanishes, and every quotient is `0`.

## Main results

* `TauCeti.Probability.kolmogorov_lil_weighted_rademacher`: Kolmogorov's law of the iterated
  logarithm for weighted signs;
* `TauCeti.Probability.kolmogorov_lil_rpow_mul_rademacher`: the law for the polynomial weights
  `(k + 1) ^ α`, `α ≥ -1 / 2`.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101 (1929),
  126–135.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : ℕ → Ω → ℝ} {B : ℕ → ℝ}

/-- **Kolmogorov's law of the iterated logarithm for weighted signs.** Let the `ε k` be
independent with the Rademacher law, let `w k` be real weights, and let
`B n = ∑ i < n, w i ^ 2`, the variance of `∑ i < n, w i * ε i`. If `B n → ∞` and
`|w k| / √(B (k + 1) / log (log (B (k + 1)))) → 0`, then almost surely the upper limit of
`(∑ i < n, w i * ε i) / √(2 * B n * log (log (B n)))` is `1` and its lower limit is `-1`, both
taken in `EReal`. -/
theorem kolmogorov_lil_weighted_rademacher {w : ℕ → ℝ}
    (hlaw : ∀ k, HasLaw (ε k) rademacherMeasure P) (hindep : iIndepFun ε P)
    (hB : ∀ n, B n = ∑ i ∈ range n, w i ^ 2) (hBtop : Tendsto B atTop atTop)
    (hw : Tendsto (fun k ↦ |w k| / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P,
      limsup (fun n ↦ (((∑ i ∈ range n, w i * ε i ω) / √(2 * B n * log (log (B n))) : ℝ) :
          EReal)) atTop = 1 ∧
        liminf (fun n ↦ (((∑ i ∈ range n, w i * ε i ω) / √(2 * B n * log (log (B n))) : ℝ) :
          EReal)) atTop = -1 := by
  have := (hlaw 0).isProbabilityMeasure
  refine iIndepFun.kolmogorov_lil (X := fun k ω ↦ w k * ε k ω) (m := fun k ↦ |w k|)
    (hindep.comp (fun k x ↦ w k * x) fun k ↦ measurable_const.mul measurable_id)
    (fun k ↦ (hlaw k).aemeasurable.const_mul (w k))
    (fun k ↦ by rw [integral_const_mul, (hlaw k).integral_rademacherMeasure, mul_zero])
    (fun k ↦ (hlaw k).ae_norm_eq_one_of_rademacherMeasure.mono fun ω h ↦ by
      rw [abs_mul, ← Real.norm_eq_abs (ε k ω), h, mul_one])
    (fun n ↦ ?_) hBtop hw
  rw [hB]
  refine sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_pow]
  rw [integral_const_mul, (hlaw i).integral_pow_rademacherMeasure]
  simp

/-- For `α ≥ 0` and `S = ∑ i < n, (i + 1) ^ (2 * α)`, the ratio
`n ^ α / √(S / log (log S))` in Kolmogorov's condition for the weight `n ^ α` is at most
`(2 * α + 1) * √(log n / n)`, by `n ^ (2 * α + 1) ≤ (2 * α + 1) * S` and
`log (log S) ≤ log S ≤ (2 * α + 1) * log n`. -/
private theorem rpow_div_sqrt_sum_rpow_div_log_log_le {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    (n : ℝ) ^ α / √((∑ i ∈ range n, ((i : ℝ) + 1) ^ (2 * α)) /
        log (log (∑ i ∈ range n, ((i : ℝ) + 1) ^ (2 * α)))) ≤
      (2 * α + 1) * √(log n / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set S := ∑ i ∈ range n, ((i : ℝ) + 1) ^ (2 * α)
  set L := log (log S)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hα1 : 0 < 2 * α + 1 := by linarith
  have hterm (i : ℕ) (hi : i ∈ range n) : ((i : ℝ) + 1) ^ (2 * α) ≤ (n : ℝ) ^ (2 * α) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast mem_range.1 hi) (by linarith)
  have hSn : (n : ℝ) ≤ S := by
    simpa using card_nsmul_le_sum (range n) _ 1 fun i _ ↦
      Real.one_le_rpow (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) (by linarith)
  have hS0 : 0 < S := hn0.trans_le hSn
  have hSup : S ≤ (n : ℝ) ^ (2 * α + 1) := by
    rw [Real.rpow_add_one hn0.ne']
    exact (sum_le_card_nsmul (range n) _ _ hterm).trans_eq (by
      rw [card_range, nsmul_eq_mul, mul_comm])
  have hSlow : (n : ℝ) ^ (2 * α + 1) ≤ (2 * α + 1) * S := by
    have := TauCeti.rpow_add_one_div_le_sum_range_add_one_rpow (by linarith : 0 ≤ 2 * α) n
    rw [div_le_iff₀ hα1] at this
    linarith
  have hLS : L ≤ (2 * α + 1) * log n := by
    refine (log_le_self (log_nonneg (le_trans (by exact_mod_cast hn) hSn))).trans ?_
    calc log S ≤ log ((n : ℝ) ^ (2 * α + 1)) := log_le_log hS0 hSup
      _ = (2 * α + 1) * log n := log_rpow hn0 _
  rcases le_or_gt L 0 with hL | hL
  · rw [sqrt_eq_zero'.2 (div_nonpos_of_nonneg_of_nonpos hS0.le hL), div_zero]
    positivity
  -- Compare the squares: `n ^ (2 * α) * L * n ≤ (2 * α + 1) ^ 2 * log n * S`.
  rw [div_le_iff₀ (sqrt_pos.2 (div_pos hS0 hL))]
  have hlhs : (n : ℝ) ^ α = √((n : ℝ) ^ (2 * α)) := by
    rw [mul_comm, Real.rpow_mul hn0.le, Real.rpow_two, sqrt_sq (by positivity)]
  rw [hlhs, ← sqrt_sq hα1.le, ← sqrt_mul (sq_nonneg _), ← sqrt_mul (by positivity)]
  refine sqrt_le_sqrt ?_
  have := mul_le_mul hSlow hLS hL.le (by positivity)
  rw [Real.rpow_add_one hn0.ne'] at this
  rw [show (2 * α + 1) ^ 2 * (log n / n) * (S / L) =
    (2 * α + 1) * S * ((2 * α + 1) * log n) / (n * L) by field_simp, le_div_iff₀ (by positivity)]
  linarith

/-- **Kolmogorov's law of the iterated logarithm for polynomially weighted signs.** Let the `ε k`
be independent with the Rademacher law, let `α ≥ -1 / 2` and let
`B n = ∑ i < n, (i + 1) ^ (2 * α)`, the variance of `∑ i < n, (i + 1) ^ α * ε i`. Then almost
surely the upper limit of `(∑ i < n, (i + 1) ^ α * ε i) / √(2 * B n * log (log (B n)))` is `1`
and its lower limit is `-1`, both taken in `EReal`. -/
theorem kolmogorov_lil_rpow_mul_rademacher {α : ℝ} (hα : -1 / 2 ≤ α)
    (hlaw : ∀ k, HasLaw (ε k) rademacherMeasure P) (hindep : iIndepFun ε P)
    (hB : ∀ n, B n = ∑ i ∈ range n, ((i : ℝ) + 1) ^ (2 * α)) :
    ∀ᵐ ω ∂P,
      limsup (fun n ↦ (((∑ i ∈ range n, ((i : ℝ) + 1) ^ α * ε i ω) /
          √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop = 1 ∧
        liminf (fun n ↦ (((∑ i ∈ range n, ((i : ℝ) + 1) ^ α * ε i ω) /
          √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop = -1 := by
  have hsq (i : ℕ) : (((i : ℝ) + 1) ^ α) ^ 2 = ((i : ℝ) + 1) ^ (2 * α) := by
    rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_two]
  have hBtop : Tendsto B atTop atTop :=
    (TauCeti.tendsto_sum_range_add_one_rpow_atTop (by linarith)).congr fun n ↦ (hB n).symm
  refine kolmogorov_lil_weighted_rademacher hlaw hindep (fun n ↦ by simp_rw [hsq, hB]) hBtop ?_
  refine Tendsto.congr (fun k ↦ by rw [abs_of_nonneg (by positivity)]) ?_
  rcases le_total α 0 with hα0 | hα0
  · -- For `α ≤ 0` the weights are at most `1`.
    exact tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := 1) (.of_forall fun k ↦ by positivity)
      (.of_forall fun k ↦ Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hα0)
      ((tendsto_sqrt_atTop.comp TauCeti.tendsto_div_log_log_atTop).comp
        (hBtop.comp (tendsto_add_atTop_nat 1)))
  -- For `α ≥ 0`, squeeze the ratio by `(2 * α + 1) * √(log (k + 1) / (k + 1)) → 0`.
  have hlog : Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hbound : Tendsto (fun k : ℕ ↦ (2 * α + 1) * √(log ((k : ℝ) + 1) / ((k : ℝ) + 1))) atTop
      (𝓝 0) := by
    simpa using ((continuous_sqrt.tendsto 0).comp (hlog.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))).const_mul (2 * α + 1)
  refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) hbound
  simpa [hB] using rpow_div_sqrt_sum_rpow_div_log_log_le hα0 (k + 1)

end TauCeti.Probability
