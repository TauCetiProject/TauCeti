/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.SpecialFunctions.Log.LogLog
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.StudentT.Moments
import TauCeti.Probability.LawOfTheIteratedLogarithm.ClusterSet
import TauCeti.Probability.LawOfTheIteratedLogarithm.InfiniteMoment
import TauCeti.Probability.LawOfTheIteratedLogarithm.Khinchin
import TauCeti.Probability.LawOfTheIteratedLogarithm.LowerHalf
import TauCeti.Probability.LawOfTheIteratedLogarithm.WeightedSigns

/-!
# Examples for the law of the iterated logarithm

The normalising function `TauCeti.iteratedLogScale v = √(2 * v * log (log v))` of the law of the
iterated logarithm is positive at `3` and at `exp (exp 1)`, vanishes at `2` and at `exp 1`, and
takes positive junk values at `1 / 100`, where `log (log v) > 0` although `v < 1`, and at `-2`,
where `v < 0` and `log (log v) = log (log 2) < 0`.

Let `S n = ∑ k < n, X k` be the partial sums of independent, identically distributed real random
variables, and let `a n = √(2 n log log n)`.

* For random signs, `0` is almost surely a cluster point of `S n / a n`, although the sequence
  returns infinitely often to every neighbourhood of `1` and of `-1`: the cluster set is an
  interval, not the pair of the two extreme limits. On the smaller scale `√n` the sums are almost
  surely unbounded in both directions.
* For centred Gaussian variables of variance `v` the cluster set is `[-√v, √v]`. For `v > 0`
  these variables are not bounded.
* For variables that vanish almost surely, the only cluster point is `0`.
* The Student t law with `3 / 2` degrees of freedom has mean `0` but `∫ |x| ^ (3 / 2) = ∞`, and for
  it `S n / a n` is almost surely unbounded: a finite first moment is not enough for the law of the
  iterated logarithm.

For weighted signs `w k * X k`, with `B n = ∑ k < n, w k ^ 2`, Kolmogorov's law of the iterated
logarithm asks that `B n → ∞` and that `|w k| = o(√(B (k + 1) / log (log (B (k + 1)))))`.

* Linear weights `w k = k + 1` satisfy both conditions, and the law holds on the scale
  `√(2 * B n * log (log (B n)))`, `B n = ∑ k < n, (k + 1) ^ 2`.
* Doubling weights `w k = 2 ^ k` have `B n = (4 ^ n - 1) / 3 → ∞` but violate the second condition,
  and the normalised sums tend to `0` almost surely, so the upper limit is `0`, not `1`: the
  condition on the weights cannot be dropped.
* Halving weights `w k = (2 ^ k)⁻¹` satisfy the second condition, through the vanishing of the
  normalisation, but `B n < 4 / 3`, and every normalised sum is `0`: the condition `B n → ∞`
  cannot be dropped.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.LawOfTheIteratedLogarithm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-! ### The normalising function -/

/-- `iteratedLogScale 3 = √(6 * log (log 3))`, which is positive since `3 > exp 1`. -/
example : iteratedLogScale 3 = √(6 * log (log 3)) ∧ 0 < iteratedLogScale 3 :=
  ⟨by rw [iteratedLogScale_def]; norm_num,
    iteratedLogScale_pos (exp_one_lt_d9.trans (by norm_num))⟩

/-- `iteratedLogScale (exp (exp 1)) = √(2 * exp (exp 1))`, since `log (log (exp (exp 1))) = 1`. -/
example : iteratedLogScale (exp (exp 1)) = √(2 * exp (exp 1)) := by
  simp [iteratedLogScale_def]

/-- `iteratedLogScale` vanishes at `exp 1` and at `2`, which lie in `[exp (-1), exp 1]`. -/
example : iteratedLogScale (exp 1) = 0 ∧ iteratedLogScale 2 = 0 := by
  have h := exp_lt_exp.2 (show (-1 : ℝ) < 1 by norm_num)
  have h1 : exp (-1) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  have h2 := exp_one_gt_d9
  exact ⟨(iteratedLogScale_eq_zero_iff (exp_pos 1).le).2 (Or.inr ⟨h.le, le_rfl⟩),
    (iteratedLogScale_eq_zero_iff zero_le_two).2 (Or.inr ⟨by linarith, by linarith⟩)⟩

/-- A junk value: `iteratedLogScale (1 / 100) > 0`, since `1 / 100 < exp (-1)`. -/
example : 0 < iteratedLogScale (1 / 100) := by
  refine (iteratedLogScale_pos_iff (by norm_num)).2 (Or.inl ⟨by norm_num, ?_⟩)
  rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos 1)]
  linarith [exp_one_lt_d9]

/-- On negative arguments `iteratedLogScale` is not identically `0`:
`iteratedLogScale (-2) = √(4 * log (log 2)⁻¹)`, which is positive since `log 2 < 1`. -/
example : iteratedLogScale (-2) = √(4 * log (log 2)⁻¹) ∧ 0 < iteratedLogScale (-2) := by
  have hL : log (log 2) < 0 := log_neg (log_pos one_lt_two) (by linarith [log_two_lt_d9])
  have heq : iteratedLogScale (-2) = √(4 * log (log 2)⁻¹) := by
    rw [iteratedLogScale_def, log_neg_eq_log, log_inv]
    ring_nf
  refine ⟨heq, heq ▸ sqrt_pos.2 ?_⟩
  rw [log_inv]
  linarith

/-! ### Random signs -/

/-- For sums of random signs, `0` is almost surely a cluster point of the normalised sums. -/
example (hlaw : ∀ k, HasLaw (X k) rademacherMeasure P) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P,
      MapClusterPt 0 atTop (fun n : ℕ ↦ (∑ k ∈ range n, X k ω) / √(2 * n * log (log n))) := by
  filter_upwards [khinchin_lil_clusterPt hlaw hindep] with ω hω
  exact (hω 0).2 (by norm_num)

/-- On the scale `√n` of the central limit theorem, sums of random signs are almost surely
unbounded in both directions. -/
example (hlaw : ∀ k, HasLaw (X k) rademacherMeasure P) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P,
      limsup (fun n : ℕ ↦ (((∑ k ∈ range n, X k ω) / √n : ℝ) : EReal)) atTop = ⊤ ∧
        liminf (fun n : ℕ ↦ (((∑ k ∈ range n, X k ω) / √n : ℝ) : EReal)) atTop = ⊥ :=
  ae_limsup_sum_div_sqrt_eq_top_and_liminf_eq_bot_of_identDistrib
    (fun k ↦ (hlaw k).identDistrib (hlaw 0)) (hlaw 0).integral_rademacherMeasure hindep
    (by simp [(hlaw 0).integral_pow_rademacherMeasure])

/-! ### Gaussian and degenerate variables -/

/-- For independent centred Gaussian variables of variance `v`, the cluster set of the normalised
sums is almost surely `[-√v, √v]`. -/
example {v : ℝ≥0} (hlaw : ∀ k, HasLaw (X k) (gaussianReal 0 v) P) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ,
      MapClusterPt c atTop (fun n : ℕ ↦ (∑ k ∈ range n, X k ω) / √(2 * n * log (log n))) ↔
        c ∈ Set.Icc (-√v) √v := by
  have hvar : ∫ ω, X 0 ω ^ 2 ∂P = v := by simpa using (hlaw 0).integral_sq_gaussianReal
  have h := hartman_wintner_clusterPt (fun k ↦ (hlaw k).identDistrib (hlaw 0))
    ((hlaw 0).memLp (memLp_id_gaussianReal 2)) (hlaw 0).integral_gaussianReal hindep
  rwa [hvar] at h

/-- For independent variables that vanish almost surely, the only cluster point is `0`. -/
example (hX : ∀ k, HasLaw (X k) (Measure.dirac 0) P) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ,
      MapClusterPt c atTop (fun n : ℕ ↦ (∑ k ∈ range n, X k ω) / √(2 * n * log (log n))) ↔
        c = 0 := by
  have h0 : X 0 =ᵐ[P] 0 := (hX 0).ae_eq_of_dirac
  have h := hartman_wintner_clusterPt (fun k ↦ (hX k).identDistrib (hX 0))
    ((memLp_congr_ae h0).2 MemLp.zero') (by simp [integral_congr_ae h0]) hindep
  have hsq : ∫ ω, X 0 ω ^ 2 ∂P = 0 := integral_eq_zero_of_ae (h0.mono fun ω hω ↦ by simp [hω])
  simpa [hsq] using h

/-! ### A law without moment of order `3 / 2` -/

/-- For independent variables with the Student t law of `3 / 2` degrees of freedom, which are
integrable with mean `0`, the normalised sums are almost surely unbounded. -/
example (hlaw : ∀ k, HasLaw (X k) (studentTMeasure (3 / 2)) P) (hindep : iIndepFun X P) :
    Integrable (X 0) P ∧ ∫ ω, X 0 ω ∂P = 0 ∧
      ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦
        ((|(∑ k ∈ range n, X k ω) / √(2 * n * log (log n))| : ℝ) : EReal)) atTop = ⊤ :=
  ⟨((hlaw 0).integrable_studentTMeasure_iff (by norm_num)).2 (by norm_num),
    (hlaw 0).integral_studentTMeasure,
    ae_limsup_abs_sum_div_sqrt_two_mul_log_log_eq_top (p := 3 / 2)
      (fun k ↦ (hlaw k).identDistrib (hlaw 0)) hindep (by norm_num) (by norm_num) fun h ↦
        lt_irrefl (3 / 2 : ℝ) (((hlaw 0).integrable_abs_rpow_studentTMeasure_iff
          (by norm_num) (by norm_num)).1 h)⟩

/-! ### Weighted signs -/

/-- For signs with linear weights `k + 1`, Kolmogorov's law of the iterated logarithm holds with
`B n = ∑ k < n, (k + 1) ^ 2`. -/
example (hlaw : ∀ k, HasLaw (X k) rademacherMeasure P) (hindep : iIndepFun X P) {B : ℕ → ℝ}
    (hB : ∀ n, B n = ∑ k ∈ range n, ((k : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂P,
      limsup (fun n ↦ (((∑ k ∈ range n, ((k : ℝ) + 1) * X k ω) /
          √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop = 1 ∧
        liminf (fun n ↦ (((∑ k ∈ range n, ((k : ℝ) + 1) * X k ω) /
          √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop = -1 := by
  simpa using kolmogorov_lil_rpow_mul_rademacher (α := 1) (by norm_num) hlaw hindep
    fun n ↦ by norm_num [hB]

/-- Doubling weights `2 ^ k` have accumulated variances `∑ k < n, (2 ^ k) ^ 2 = (4 ^ n - 1) / 3`. -/
theorem sum_two_pow_sq (n : ℕ) : ∑ k ∈ range n, ((2 : ℝ) ^ k) ^ 2 = (4 ^ n - 1) / 3 := by
  have h4 := geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1) n
  norm_num at h4
  rw [← h4]
  exact sum_congr rfl fun k _ ↦ by rw [pow_right_comm]; norm_num

/-- The accumulated variances `B n = (4 ^ n - 1) / 3` of the doubling weights `2 ^ k`, written in
terms of `2 ^ n`, and their divergence. -/
private theorem doubling_variance {B : ℕ → ℝ} (hB : ∀ n, B n = ((4 : ℝ) ^ n - 1) / 3) :
    (∀ n, B n = ((2 ^ n) ^ 2 - 1) / 3) ∧ Tendsto B atTop atTop := by
  refine ⟨fun n ↦ by rw [hB, pow_right_comm]; norm_num, ?_⟩
  rw [funext hB]
  exact (tendsto_atTop_add_const_right _ (-1)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))).atTop_div_const (by norm_num)

/-- For doubling weights `2 ^ k`, the accumulated variances `B n = (4 ^ n - 1) / 3` tend to
infinity, but Kolmogorov's condition fails: `2 ^ k / √(B (k + 1) / log (log (B (k + 1))))` tends
to infinity. -/
example {B : ℕ → ℝ} (hB : ∀ n, B n = ((4 : ℝ) ^ n - 1) / 3) :
    Tendsto B atTop atTop ∧
      Tendsto (fun k ↦ |(2 : ℝ) ^ k| / √(B (k + 1) / log (log (B (k + 1))))) atTop atTop := by
  obtain ⟨hB', hBtop⟩ := doubling_variance hB
  refine ⟨hBtop, ?_⟩
  -- `B (k + 1) ≤ 4 / 3 * (2 ^ k) ^ 2`, so the ratio is at least `√(3 / 4 * log (log (B (k + 1))))`.
  have hL : Tendsto (fun k ↦ log (log (B (k + 1)))) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp (hBtop.comp (tendsto_add_atTop_nat 1))
  refine tendsto_atTop_mono' atTop ?_ (tendsto_sqrt_atTop.comp (hL.const_mul_atTop
    (by norm_num : (0 : ℝ) < 3 / 4)))
  filter_upwards [hL.eventually_gt_atTop 0] with k hk
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hBpos : 0 < B (k + 1) := by
    rw [hB', pow_succ (2 : ℝ) k]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
  have hBk : 3 / 4 * B (k + 1) ≤ (2 ^ k) ^ 2 := by
    rw [hB', pow_succ (2 : ℝ) k]
    linarith
  rw [Function.comp_apply, abs_of_pos h2, le_div_iff₀ (sqrt_pos.2 (div_pos hBpos hk)),
    ← sqrt_sq h2.le, ← sqrt_mul (by positivity)]
  refine sqrt_le_sqrt ?_
  rw [mul_div_assoc', div_le_iff₀ hk]
  nlinarith [mul_le_mul_of_nonneg_right hBk hk.le]

/-- For signs with doubling weights `2 ^ k` and `B n = (4 ^ n - 1) / 3`, the normalised sums tend
to `0` almost surely, so their upper and lower limits are `0`: the conclusion of Kolmogorov's law
fails once its condition on the weights does. Indeed `|∑ k < n, 2 ^ k * X k| ≤ 2 ^ n - 1`, which is
at most `√(3 * B n)`. -/
example (hlaw : ∀ k, HasLaw (X k) rademacherMeasure P) {B : ℕ → ℝ}
    (hB : ∀ n, B n = ((4 : ℝ) ^ n - 1) / 3) :
    ∀ᵐ ω ∂P,
      limsup (fun n ↦ (((∑ k ∈ range n, (2 : ℝ) ^ k * X k ω) / √(2 * B n * log (log (B n))) :
          ℝ) : EReal)) atTop = 0 ∧
        liminf (fun n ↦ (((∑ k ∈ range n, (2 : ℝ) ^ k * X k ω) /
          √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop = 0 := by
  obtain ⟨hB', hBtop⟩ := doubling_variance hB
  have hL : Tendsto (fun n ↦ log (log (B n))) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp hBtop
  have hbound : Tendsto (fun n ↦ √(3 / (2 * log (log (B n))))) atTop (𝓝 0) := by
    have := (continuous_sqrt.tendsto 0).comp
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop (hL.const_mul_atTop two_pos))
    rwa [sqrt_zero] at this
  filter_upwards [ae_all_iff.2 fun k ↦ (hlaw k).ae_norm_eq_one_of_rademacherMeasure] with ω hω
  have hq : Tendsto (fun n ↦ (∑ k ∈ range n, (2 : ℝ) ^ k * X k ω) /
      √(2 * B n * log (log (B n)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hL.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn hn1
    have h2 : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ one_le_two (by omega)
    have hBpos : 0 < B n := by rw [hB']; nlinarith
    have hS : |∑ k ∈ range n, (2 : ℝ) ^ k * X k ω| ≤ √(3 * B n) := by
      have h1 : |∑ k ∈ range n, (2 : ℝ) ^ k * X k ω| ≤ ∑ k ∈ range n, (2 : ℝ) ^ k :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun k _ ↦ by
          rw [abs_mul, ← Real.norm_eq_abs (X k ω), hω k, mul_one, abs_of_pos (by positivity)])
      have hgeom := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) n
      norm_num at hgeom
      rw [hgeom] at h1
      refine Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_)
      rw [hB']
      nlinarith
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (sqrt_nonneg _)]
    calc _ ≤ √(3 * B n) / √(2 * B n * log (log (B n))) :=
          div_le_div_of_nonneg_right hS (sqrt_nonneg _)
      _ = √(3 / (2 * log (log (B n)))) := by
          rw [← sqrt_div' _ (by positivity)]
          congr 1
          field_simp
  have hq' := (continuous_coe_real_ereal.tendsto 0).comp hq
  rw [EReal.coe_zero] at hq'
  exact ⟨hq'.limsup_eq, hq'.liminf_eq⟩

/-- Halving weights `(2 ^ k)⁻¹` have accumulated variances `B n < 4 / 3`, so `B n → ∞` fails. Since
`B 0 = 0` and `1 ≤ B n < exp 1` for `n ≥ 1`, `log (log (B n)) ≤ 0`: Kolmogorov's condition on the
weights holds through the vanishing of `√(B (k + 1) / log (log (B (k + 1))))`, and every normalised
sum is `0`, whatever the signs. -/
example {B : ℕ → ℝ} (hB : ∀ n, B n = ∑ k ∈ range n, ((2 : ℝ) ^ k)⁻¹ ^ 2) :
    (∀ n, B n < 4 / 3) ∧
      Tendsto (fun k ↦ |((2 : ℝ) ^ k)⁻¹| / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0) ∧
      ∀ ω n, (∑ k ∈ range n, ((2 : ℝ) ^ k)⁻¹ * X k ω) / √(2 * B n * log (log (B n))) = 0 := by
  have hB' (n : ℕ) : B n = 4 / 3 * (1 - (4 ^ n)⁻¹) := by
    have h4 := geom_sum_eq (by norm_num : (4 : ℝ)⁻¹ ≠ 1) n
    rw [hB, show ∑ k ∈ range n, ((2 : ℝ) ^ k)⁻¹ ^ 2 = ∑ k ∈ range n, (4 : ℝ)⁻¹ ^ k from
      sum_congr rfl fun i _ ↦ by rw [← inv_pow, ← pow_mul, pow_mul']; norm_num, h4, inv_pow]
    field_simp
    ring
  have hlt (n : ℕ) : B n < 4 / 3 := by
    rw [hB']
    have : (0 : ℝ) < (4 ^ n)⁻¹ := by positivity
    linarith
  have hL (n : ℕ) : 0 ≤ B n ∧ log (log (B n)) ≤ 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hB]
    have h1 : 1 ≤ B n := by
      rw [hB']
      have : (4 ^ n)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) hn.ne')
      linarith
    refine ⟨by linarith, log_nonpos (log_nonneg h1) ?_⟩
    linarith [log_le_sub_one_of_pos (by linarith : 0 < B n), hlt n]
  refine ⟨hlt, tendsto_const_nhds.congr fun k ↦ ?_, fun ω n ↦ ?_⟩
  · rw [sqrt_eq_zero'.2 (div_nonpos_of_nonneg_of_nonpos (hL _).1 (hL _).2), div_zero]
  · rw [sqrt_eq_zero'.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith [(hL n).1]) (hL n).2),
      div_zero]

end TauCeti.Examples.LawOfTheIteratedLogarithm
