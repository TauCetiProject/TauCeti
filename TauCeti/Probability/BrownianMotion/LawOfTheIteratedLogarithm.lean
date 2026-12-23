/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import TauCeti.Analysis.SpecialFunctions.Log.LogLog
import TauCeti.Probability.BrownianMotion.Reflection
import TauCeti.Probability.BrownianMotion.TimeInversion
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.Basic

/-!
# The law of the iterated logarithm for Brownian motion

For a standard real Brownian motion `B`, almost surely
`limsup_{t → ∞} B t / √(2 t log (log t)) = 1` and `liminf_{t → ∞} B t / √(2 t log (log t)) = -1`.
The normalization is positive for `t > exp 1`, so its totalized values at small times do not
affect these limits.

* `ProbabilityTheory.IsBrownianReal.ae_eventually_le_mul_sqrt_mul_log_log`: almost surely, for
  every `c > 1`, eventually `B t ≤ c √(2 t log (log t))`. Along the geometric times `θ ^ n`
  with `1 < θ < c²`, the reflection principle and the Gaussian tail bound make the probability
  that the running maximum up to `θ ^ (n + 1)` reaches `c √(2 θ ^ n log (log θ ^ n))` at most
  `(n log θ) ^ (-c² / θ)`, which is summable, and the first Borel–Cantelli lemma applies.
* `ProbabilityTheory.IsBrownianReal.ae_frequently_mul_sqrt_mul_log_log_le`: almost surely, for
  every `c < 1`, `c √(2 t log (log t)) ≤ B t` for arbitrarily large `t`. The increments
  `B (θ ^ (n + 1)) - B (θ ^ n)` are independent, and by the lower Mills ratio bound they exceed
  `a √(2 θ ^ (n + 1) log (log θ ^ (n + 1)))` with probability at least of order `1 / n` when
  `a² < 1 - θ⁻¹`. The second Borel–Cantelli lemma makes this happen infinitely often, while the
  upper bound applied to `-B` keeps `B (θ ^ n)` above `-2 √(2 θ ^ n log (log θ ^ n))`.
* `ProbabilityTheory.IsBrownianReal.ae_limsup_div_sqrt_mul_log_log_eq_one` and
  `ProbabilityTheory.IsBrownianReal.ae_liminf_div_sqrt_mul_log_log_eq_neg_one`: the law of the
  iterated logarithm at infinity.
* `ProbabilityTheory.IsBrownianReal.ae_limsup_sub_div_sqrt_mul_log_log_one_div_eq_one` and
  `ProbabilityTheory.IsBrownianReal.ae_liminf_sub_div_sqrt_mul_log_log_one_div_eq_neg_one`: the
  local law of the iterated logarithm. For each fixed time `t`, almost surely the limsup and
  liminf of `(B (t + h) - B t) / √(2 h log (log (1 / h)))` as `h ↓ 0` are `1` and `-1`. The
  increment process `h ↦ B (t + h) - B t` is a Brownian motion, and its time inversion
  `s ↦ s (B (t + 1 / s) - B t)` carries the local ratio at `h` to the ratio at infinity at
  `s = 1 / h`. The exceptional null set depends on `t`: these statements say nothing about all
  times simultaneously.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Theorem 2.9.23 and Remark 2.9.24.
* P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 5.1.
-/

public section

open Filter MeasureTheory Real Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory.IsBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The scale `√(2 t log (log t))` is positive for `t > exp 1`. -/
private theorem sqrt_two_mul_log_log_pos {t : ℝ} (ht : exp 1 < t) :
    0 < √(2 * t * log (log t)) := by
  have ht0 : 0 < t := (exp_pos 1).trans ht
  have hl : 1 < log t := by rwa [lt_log_iff_exp_lt ht0]
  exact sqrt_pos.2 (mul_pos (by positivity) (log_pos hl))

/-- Eventually in `t : ℝ≥0`, the scale `√(2 t log (log t))` is positive. -/
private theorem eventually_sqrt_two_mul_log_log_pos :
    ∀ᶠ t : ℝ≥0 in atTop, 0 < √(2 * t * log (log t)) := by
  filter_upwards [eventually_gt_atTop (Real.toNNReal (exp 1))] with t ht
  exact sqrt_two_mul_log_log_pos ((Real.toNNReal_lt_iff_lt_coe (exp_pos 1).le).1 ht)

/-- At a geometric time `T = θ ^ m` beyond `exp 1`, the exponent of the Gaussian tail of the
running maximum up to `θ T` at level `c √(2 T log (log T))` is `(c² / θ) log (m log θ)`. -/
private theorem sq_mul_sqrt_div_eq {θ c : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : exp 1 < θ ^ m) :
    (c * √(2 * θ ^ m * log (log (θ ^ m)))) ^ 2 / (2 * θ ^ (m + 1)) =
      c ^ 2 / θ * log (m * log θ) := by
  have hl : 0 ≤ log (log (θ ^ m)) := (log_pos ((lt_log_iff_exp_lt (by positivity)).2 hm)).le
  rw [mul_pow, sq_sqrt (by positivity), ← log_pow]
  field_simp
  ring

/-- At a geometric time `θ ^ m` beyond `exp 1`, the running maximum up to `θ ^ (m + 1)` reaches
`c √(2 θ ^ m log (log θ ^ m))` with probability at most `(m log θ) ^ (-c² / θ)`. -/
private theorem measure_exists_le_ge_le_rpow (hB : IsBrownianReal B P) {θ : ℝ≥0} {c : ℝ}
    (hθ : 1 < θ) (hc : 0 < c) {m : ℕ} (hm : exp 1 < (θ : ℝ) ^ m) :
    P {ω | ∃ s ≤ θ ^ (m + 1), c * √(2 * (θ : ℝ) ^ m * log (log ((θ : ℝ) ^ m))) ≤ B s ω} ≤
      ENNReal.ofReal (((m : ℝ) * log θ) ^ (-(c ^ 2 / θ))) := by
  have hθ' : (1 : ℝ) < θ := by exact_mod_cast hθ
  have hpos := mul_pos hc (sqrt_two_mul_log_log_pos hm)
  refine (hB.measure_exists_le_ge_le_ofReal_exp _ hpos).trans_eq ?_
  have hy : 0 < (m : ℝ) * log θ := by
    refine mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ ?_)) (log_pos hθ')
    rw [h0, pow_zero] at hm
    linarith [add_one_le_exp (1 : ℝ)]
  rw [NNReal.coe_pow, neg_div, sq_mul_sqrt_div_eq (one_pos.trans hθ') hm, rpow_def_of_pos hy]
  ring_nf

/-- **Upper bound with a fixed constant.** For `θ > 1` and `c > 0` with `θ < c²`, almost surely
`B t ≤ c √(2 t log (log t))` for all large `t`. -/
private theorem ae_eventually_le_mul_of_lt_sq (hB : IsBrownianReal B P) {θ : ℝ≥0} {c : ℝ}
    (hθ : 1 < θ) (hc : 0 < c) (hθc : (θ : ℝ) < c ^ 2) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℝ≥0 in atTop, B t ω ≤ c * √(2 * t * log (log t)) := by
  have hθ' : (1 : ℝ) < θ := by exact_mod_cast hθ
  have hlogθ : 0 < log (θ : ℝ) := log_pos hθ'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, exp 1 < (θ : ℝ) ^ N :=
    ((tendsto_pow_atTop_atTop_of_one_lt hθ').eventually_gt_atTop _).exists
  have hNm {m : ℕ} (hm : N ≤ m) : exp 1 < (θ : ℝ) ^ m := hN.trans_le (pow_le_pow_right₀ hθ'.le hm)
  set p : ℝ := c ^ 2 / θ
  have hp : 1 < p := (one_lt_div (one_pos.trans hθ')).2 hθc
  -- By the first Borel–Cantelli lemma, the running maximum up to `θ ^ (n + N + 1)` eventually
  -- stays below `c` times the scale at `θ ^ (n + N)`.
  have hsum : Summable fun n : ℕ ↦ (((n + N : ℕ) : ℝ) * log θ) ^ (-p) := by
    have h := ((summable_nat_add_iff N).2 (summable_nat_rpow.2 (neg_lt_neg hp))).mul_left
      (log (θ : ℝ) ^ (-p))
    refine h.congr fun n ↦ ?_
    rw [mul_rpow (Nat.cast_nonneg _) hlogθ.le, mul_comm]
  have hfin : ∑' n, P {ω | ∃ s ≤ θ ^ (n + N + 1),
      c * √(2 * (θ : ℝ) ^ (n + N) * log (log ((θ : ℝ) ^ (n + N)))) ≤ B s ω} ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| (tsum_le_tsum fun n ↦
      hB.measure_exists_le_ge_le_rpow hθ hc (hNm (Nat.le_add_left N n))).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.1 hω
  -- Every large `t` lies in some `[θ ^ (n + N), θ ^ (n + N + 1))` with `n ≥ K`.
  filter_upwards [eventually_ge_atTop (θ ^ (K + N))] with t ht
  obtain ⟨m, hmt, htm⟩ := exists_nat_pow_near ((one_le_pow₀ hθ.le).trans ht) hθ
  have hKm : K + N ≤ m := by
    by_contra h
    exact (htm.trans_le ((pow_le_pow_right₀ hθ.le (Nat.lt_of_not_le h)).trans ht)).false
  obtain ⟨n, rfl⟩ : ∃ n, m = n + N := ⟨m - N, by omega⟩
  have hnA := hK n (by omega)
  simp only [not_exists, not_and, not_le] at hnA
  refine (hnA t htm.le).le.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hc.le)
  -- The scale is monotone on `(1, ∞)`.
  have h1 : 1 < (θ : ℝ) ^ (n + N) := (one_lt_exp_iff.2 one_pos).trans (hNm (Nat.le_add_left N n))
  have hmt' : (θ : ℝ) ^ (n + N) ≤ t := by exact_mod_cast hmt
  have := TauCeti.strictMonoOn_mul_log_log.monotoneOn h1 (mem_Ioi.2 (h1.trans_le hmt')) hmt'
  linarith

/-- **Upper half of the law of the iterated logarithm.** Almost surely, for every `c > 1`,
`B t ≤ c √(2 t log (log t))` for all large `t`. -/
theorem ae_eventually_le_mul_sqrt_mul_log_log (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ c > 1, ∀ᶠ t : ℝ≥0 in atTop, B t ω ≤ c * √(2 * t * log (log t)) := by
  -- Take `θ = c = 1 + 1 / (k + 1)` for each `k`.
  have hk (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ t : ℝ≥0 in atTop,
      B t ω ≤ (1 + 1 / ((k : ℝ) + 1)) * √(2 * t * log (log t)) := by
    have hx : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    refine hB.ae_eventually_le_mul_of_lt_sq (θ := 1 + 1 / ((k : ℝ≥0) + 1)) ?_ (by positivity) ?_
    · rw [← NNReal.coe_lt_coe]
      push_cast
      linarith
    · push_cast
      nlinarith
  filter_upwards [ae_all_iff.2 hk] with ω hω c hc
  obtain ⟨k, hkc⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
  filter_upwards [hω k] with t ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))

/-- The increment of a Brownian motion from `θ ^ n` to `θ ^ (n + 1)`, of variance
`θ ^ (n + 1) (1 - θ⁻¹)`, exceeds `x` with probability `1 - Φ(x / √(θ ^ (n + 1) (1 - θ⁻¹)))`. -/
private theorem measure_le_sub_eq (hB : IsBrownianReal B P) {θ : ℝ≥0} (hθ : 1 < θ) (n : ℕ)
    (x : ℝ) : P {ω | x ≤ B (θ ^ (n + 1)) ω - B (θ ^ n) ω} = ENNReal.ofReal
      (1 - cdf (gaussianReal 0 1) (x / √((θ : ℝ) ^ (n + 1) * (1 - (θ : ℝ)⁻¹)))) := by
  have hθ' : (1 : ℝ) < θ := by exact_mod_cast hθ
  set v : ℝ≥0 := nnDist (θ ^ (n + 1)).val (θ ^ n).val
  have hv : (v : ℝ) = (θ : ℝ) ^ (n + 1) * (1 - (θ : ℝ)⁻¹) := by
    simp only [v, coe_nnDist, Real.dist_eq, NNReal.val_eq_coe, NNReal.coe_pow]
    rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_right₀ hθ'.le (Nat.le_succ n))), pow_succ]
    field_simp
  have hv0 : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv]
    have := sub_pos.2 (inv_lt_one_of_one_lt₀ hθ')
    positivity
  have hlaw := (hB.hasLaw_sub (θ ^ (n + 1)) (θ ^ n)).measure_eq (p := (x ≤ ·)) measurableSet_Ici
  simp only [Pi.sub_apply] at hlaw
  rw [hlaw, ← ofReal_measureReal (measure_ne_top _ _), Ici_def,
    TauCeti.Probability.measureReal_Ici_gaussianReal_eq_one_sub_cdf 0 hv0, sub_zero, hv]

/-- For `0 < q < 1` and `r ≥ max 1 (4q / (1 - q))`, `e^{−r²/(2q)}/√(2π) ≤ 1 − Φ(r)`: the factor
`2r` in `TauCeti.Probability.gaussianPDFReal_div_two_mul_le_one_sub_cdf` is absorbed into
`e^{δ r²}` with `δ = (1 - q) / (2q)`. -/
private theorem exp_div_sqrt_le_one_sub_cdf {q r : ℝ} (hq0 : 0 < q) (hq : q < 1)
    (hr1 : 1 ≤ r) (hr : 4 * q / (1 - q) ≤ r) :
    exp (-r ^ 2 / (2 * q)) / √(2 * π) ≤ 1 - cdf (gaussianReal 0 1) r := by
  refine le_trans ?_ (TauCeti.Probability.gaussianPDFReal_div_two_mul_le_one_sub_cdf hr1)
  set δ := (1 - q) / (2 * q)
  have hδr : 2 ≤ δ * r := by
    have h := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 - q)).1 hr
    rw [show δ * r = (1 - q) * r / (2 * q) by ring, le_div_iff₀ (by positivity)]
    linarith
  -- `2 r ≤ exp (δ r²)`, and `exp (-r² / 2) = exp (δ r²) * exp (-r² / (2q))`.
  have h2r : 2 * r ≤ exp (δ * r ^ 2) := by
    nlinarith [add_one_le_exp (δ * r ^ 2)]
  have hsplit : exp (-(r ^ 2 / 2)) = exp (δ * r ^ 2) * exp (-r ^ 2 / (2 * q)) := by
    rw [← exp_add]
    congr 1
    simp only [δ]
    field_simp
    ring
  have hr0 : 0 < r := by linarith
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, hsplit]
  calc exp (-r ^ 2 / (2 * q)) / √(2 * π)
      = (√(2 * π))⁻¹ * (2 * r * exp (-r ^ 2 / (2 * q))) / (2 * r) := by field_simp [hr0.ne']
    _ ≤ (√(2 * π))⁻¹ * (exp (δ * r ^ 2) * exp (-r ^ 2 / (2 * q))) / (2 * r) := by gcongr

/-- For `θ > 1` and `0 < a` with `a² < 1 - θ⁻¹`, the increment of a Brownian motion from `θ ^ n`
to `θ ^ (n + 1)` eventually exceeds `a √(2 θ ^ (n + 1) log (log θ ^ (n + 1)))` with probability
at least `1 / (√(2π) (n + 1) log θ)`. -/
private theorem eventually_ofReal_le_measure_le_sub (hB : IsBrownianReal B P) {θ : ℝ≥0} {a : ℝ}
    (hθ : 1 < θ) (ha : 0 < a) (haθ : a ^ 2 < 1 - (θ : ℝ)⁻¹) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (1 / (√(2 * π) * (((n : ℝ) + 1) * log θ))) ≤
      P {ω | a * √(2 * (θ : ℝ) ^ (n + 1) * log (log ((θ : ℝ) ^ (n + 1)))) ≤
        B (θ ^ (n + 1)) ω - B (θ ^ n) ω} := by
  have hθ' : (1 : ℝ) < θ := by exact_mod_cast hθ
  have hlogθ : 0 < log (θ : ℝ) := log_pos hθ'
  have hθinv : 0 < 1 - (θ : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hθ')
  set q : ℝ := a ^ 2 / (1 - (θ : ℝ)⁻¹)
  have hq0 : 0 < q := by positivity
  have hq : q < 1 := (div_lt_one hθinv).2 haθ
  -- The levels `log (log θ ^ (n + 1)) = log ((n + 1) log θ)` tend to infinity.
  have hL : Tendsto (fun n : ℕ ↦ log (((n : ℝ) + 1) * log θ)) atTop atTop :=
    tendsto_log_atTop.comp <| (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop).atTop_mul_const hlogθ
  filter_upwards [hL.eventually_ge_atTop 0,
    hL.eventually_ge_atTop ((max 1 (4 * q / (1 - q))) ^ 2 / (2 * q))] with n hL0 hLR
  set L := log (((n : ℝ) + 1) * log θ)
  set T : ℝ := (θ : ℝ) ^ (n + 1)
  have hT : 0 < T := by positivity
  have hLT : log (log T) = L := by
    simp only [T, L, log_pow, Nat.cast_add, Nat.cast_one]
  rw [hB.measure_le_sub_eq hθ n, hLT]
  refine ENNReal.ofReal_le_ofReal ?_
  -- The standardized level `r` satisfies `r ^ 2 = 2 q log ((n + 1) log θ)`.
  set r : ℝ := a * √(2 * T * L) / √(T * (1 - (θ : ℝ)⁻¹))
  have hr2 : r ^ 2 = 2 * q * L := by
    rw [div_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    simp only [q]
    field_simp
  have hrR : max 1 (4 * q / (1 - q)) ≤ r := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [hr2]
    rw [div_le_iff₀ (by positivity)] at hLR
    linarith
  refine le_trans (le_of_eq ?_) (exp_div_sqrt_le_one_sub_cdf hq0 hq
    ((le_max_left _ _).trans hrR) ((le_max_right _ _).trans hrR))
  rw [hr2, show -(2 * q * L) / (2 * q) = -L by field_simp, exp_neg,
    exp_log (mul_pos (by positivity) hlogθ)]
  field_simp

/-- **Increments at a geometric scale.** For `θ > 1` and `0 < a` with `a² < 1 - θ⁻¹`, almost
surely the increment of a Brownian motion with measurable coordinates from `θ ^ n` to
`θ ^ (n + 1)` exceeds `a √(2 θ ^ (n + 1) log (log θ ^ (n + 1)))` for infinitely many `n`. -/
private theorem ae_frequently_mul_le_sub (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {θ : ℝ≥0} {a : ℝ} (hθ : 1 < θ) (ha : 0 < a) (haθ : a ^ 2 < 1 - (θ : ℝ)⁻¹) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      a * √(2 * (θ : ℝ) ^ (n + 1) * log (log ((θ : ℝ) ^ (n + 1)))) ≤
        B (θ ^ (n + 1)) ω - B (θ ^ n) ω := by
  have hθ' : (1 : ℝ) < θ := by exact_mod_cast hθ
  have hlogθ : 0 < log (θ : ℝ) := log_pos hθ'
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let E (n : ℕ) : Set Ω := (fun ω ↦ B (θ ^ (n + 1)) ω - B (θ ^ n) ω) ⁻¹'
    Ici (a * √(2 * (θ : ℝ) ^ (n + 1) * log (log ((θ : ℝ) ^ (n + 1)))))
  have hEm (n : ℕ) : MeasurableSet (E n) := ((hBm _).sub (hBm _)) measurableSet_Ici
  have hind : iIndepFun (fun n ω ↦ B (θ ^ (n + 1)) ω - B (θ ^ n) ω) P :=
    hB.hasIndepIncrements.nat (pow_right_mono₀ hθ.le)
  have hprob := hB.eventually_ofReal_le_measure_le_sub hθ ha haθ
  -- These probabilities are not summable, since `∑ 1 / (n + 1)` diverges.
  have hdiv : ∑' n, P (E n) = ∞ := by
    by_contra h
    have hg : Summable fun n : ℕ ↦ 1 / (√(2 * π) * (((n : ℝ) + 1) * log θ)) := by
      refine (ENNReal.summable_toReal h).of_norm_bounded_eventually_nat ?_
      filter_upwards [hprob] with n hn
      rw [Real.norm_of_nonneg (by positivity)]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hn
    refine not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
    refine (hg.mul_left (√(2 * π) * log θ)).congr fun n ↦ ?_
    push_cast
    field_simp
  filter_upwards [(prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hEm)).2
    (measure_limsup_eq_one hEm (hind.iIndepSet_preimage fun _ ↦ measurableSet_Ici) hdiv)
    |> mem_ae_iff.2] with ω hω
  exact mem_limsup_iff_frequently_mem.1 hω

/-- At geometric times beyond `exp 1`, the scale grows by at least the factor `√θ` from one time
to the next. -/
private theorem sqrt_mul_sqrt_two_mul_log_log_le {θ : ℝ} (hθ : 1 < θ) {n : ℕ}
    (hn : exp 1 ≤ θ ^ n) :
    √θ * √(2 * θ ^ n * log (log (θ ^ n))) ≤ √(2 * θ ^ (n + 1) * log (log (θ ^ (n + 1)))) := by
  have hθ0 : 0 < θ := one_pos.trans hθ
  have hpos : 0 < θ ^ n := pow_pos hθ0 n
  have hl : 1 ≤ log (θ ^ n) := by rwa [le_log_iff_exp_le hpos]
  have hLL : log (log (θ ^ n)) ≤ log (log (θ ^ (n + 1))) :=
    log_le_log (one_pos.trans_le hl) (log_le_log hpos (pow_le_pow_right₀ hθ.le n.le_succ))
  rw [← sqrt_mul hθ0.le]
  refine sqrt_le_sqrt ?_
  calc θ * (2 * θ ^ n * log (log (θ ^ n))) = 2 * θ ^ (n + 1) * log (log (θ ^ n)) := by
        rw [pow_succ]
        ring
    _ ≤ 2 * θ ^ (n + 1) * log (log (θ ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left hLL (by positivity)

/-- **Lower half at a geometric scale.** For a Brownian motion with measurable coordinates,
`θ > 1` and `0 < a` with `a² < 1 - θ⁻¹`, almost surely
`(a - 2 / √θ) √(2 t log (log t)) ≤ B t` for arbitrarily large `t`. -/
private theorem ae_frequently_sub_mul_le (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {θ : ℝ≥0} {a : ℝ} (hθ : 1 < θ) (ha : 0 < a) (haθ : a ^ 2 < 1 - (θ : ℝ)⁻¹) :
    ∀ᵐ ω ∂P, ∃ᶠ t : ℝ≥0 in atTop, (a - 2 / √θ) * √(2 * t * log (log t)) ≤ B t ω := by
  have hθ' : (1 : ℝ) < θ := by exact_mod_cast hθ
  have hpow : Tendsto (fun n : ℕ ↦ θ ^ n) atTop atTop :=
    NNReal.tendsto_coe_atTop.1 (by simpa using tendsto_pow_atTop_atTop_of_one_lt hθ')
  filter_upwards [hB.ae_frequently_mul_le_sub hBm hθ ha haθ,
    hB.neg.ae_eventually_le_mul_sqrt_mul_log_log] with ω hfreq hneg
  -- Eventually `-B (θ ^ n) ≤ 2 √(2 θ ^ n log (log θ ^ n))`, by the upper half for `-B`.
  have hev : ∀ᶠ n : ℕ in atTop,
      -B (θ ^ n) ω ≤ 2 * √(2 * (θ : ℝ) ^ n * log (log ((θ : ℝ) ^ n))) := by
    simpa using hpow.eventually (hneg 2 one_lt_two)
  have hge : ∀ᶠ n : ℕ in atTop, exp 1 ≤ (θ : ℝ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt hθ').eventually_ge_atTop _
  refine ((tendsto_add_atTop_iff_nat 1).2 hpow).frequently ?_
  refine (hfreq.and_eventually (hev.and hge)).mono fun n ⟨h1, h2, h3⟩ ↦ ?_
  have hsθ : 0 < √(θ : ℝ) := sqrt_pos.2 (one_pos.trans hθ')
  have h4 := sqrt_mul_sqrt_two_mul_log_log_le hθ' h3
  have h5 : 2 * √(2 * (θ : ℝ) ^ n * log (log ((θ : ℝ) ^ n))) ≤
      2 / √(θ : ℝ) * √(2 * (θ : ℝ) ^ (n + 1) * log (log ((θ : ℝ) ^ (n + 1)))) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsθ]
    linarith
  push_cast
  linarith [h1, h2]

/-- **Lower half of the law of the iterated logarithm.** Almost surely, for every `c < 1`,
`c √(2 t log (log t)) ≤ B t` for arbitrarily large `t`. -/
theorem ae_frequently_mul_sqrt_mul_log_log_le (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ c < 1, ∃ᶠ t : ℝ≥0 in atTop, c * √(2 * t * log (log t)) ≤ B t ω := by
  obtain ⟨W, hWm, -, -, hW, hWB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  -- Take `θ = (4 (k + 1))²` and `a = 1 - 1 / (2 (k + 1))`, so that `a - 2 / √θ = 1 - 1 / (k + 1)`.
  have hk (k : ℕ) : ∀ᵐ ω ∂P, ∃ᶠ t : ℝ≥0 in atTop,
      (1 - 1 / ((k : ℝ) + 1)) * √(2 * t * log (log t)) ≤ W t ω := by
    have hk0 : (0 : ℝ) < k + 1 := by positivity
    have hk1 : (1 : ℝ) ≤ k + 1 := by linarith [k.cast_nonneg (α := ℝ)]
    have h := hW.ae_frequently_sub_mul_le (fun t ↦ (hWm t).measurable)
      (θ := (4 * ((k : ℝ≥0) + 1)) ^ 2) (a := 1 - 1 / (2 * ((k : ℝ) + 1))) ?_ ?_ ?_
    · have hc : 1 - 1 / (2 * ((k : ℝ) + 1)) - 2 / √(((4 * ((k : ℝ≥0) + 1)) ^ 2 : ℝ≥0) : ℝ) =
          1 - 1 / ((k : ℝ) + 1) := by
        push_cast
        rw [sqrt_sq (by positivity)]
        field_simp
        ring
      rwa [hc] at h
    · rw [← NNReal.coe_lt_coe]
      push_cast
      nlinarith [hk1]
    · rw [sub_pos, div_lt_one (by positivity)]
      linarith
    · push_cast
      field_simp
      nlinarith [hk1]
  filter_upwards [ae_all_iff.2 hk, hWB] with ω hω hωB c hc
  obtain ⟨k, hkc⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
  refine (hω k).mono fun t ht ↦ ?_
  rw [← hωB t]
  exact (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)).trans ht

/-- **The law of the iterated logarithm, upper limit.** Almost surely
`limsup_{t → ∞} B t / √(2 t log (log t)) = 1`. -/
theorem ae_limsup_div_sqrt_mul_log_log_eq_one (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦ B t ω / √(2 * t * log (log t))) atTop = 1 := by
  filter_upwards [hB.ae_eventually_le_mul_sqrt_mul_log_log,
    hB.ae_frequently_mul_sqrt_mul_log_log_le] with ω hU hL
  have hle (c : ℝ) (hc : 1 < c) : ∀ᶠ t : ℝ≥0 in atTop, B t ω / √(2 * t * log (log t)) ≤ c :=
    ((hU c hc).and eventually_sqrt_two_mul_log_log_pos).mono fun t ⟨h1, h2⟩ ↦
      (div_le_iff₀ h2).2 h1
  have hge (c : ℝ) (hc : c < 1) : ∃ᶠ t : ℝ≥0 in atTop, c ≤ B t ω / √(2 * t * log (log t)) :=
    ((hL c hc).and_eventually eventually_sqrt_two_mul_log_log_pos).mono fun t ⟨h1, h2⟩ ↦
      (le_div_iff₀ h2).2 h1
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc ↦
    limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (hge 0 zero_lt_one)) (hle c hc))
    (le_of_forall_lt_imp_le_of_dense fun c hc ↦
      le_limsup_of_frequently_le (hge c hc) (isBoundedUnder_of_eventually_le (hle 2 one_lt_two)))

/-- **The law of the iterated logarithm, lower limit.** Almost surely
`liminf_{t → ∞} B t / √(2 t log (log t)) = -1`. -/
theorem ae_liminf_div_sqrt_mul_log_log_eq_neg_one (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, liminf (fun t : ℝ≥0 ↦ B t ω / √(2 * t * log (log t))) atTop = -1 := by
  filter_upwards [hB.neg.ae_eventually_le_mul_sqrt_mul_log_log,
    hB.neg.ae_frequently_mul_sqrt_mul_log_log_le] with ω hU hL
  -- The bounds for `-B` give `b ≤ B t / √(2 t log (log t))` eventually for every `b < -1`, and
  -- `B t / √(2 t log (log t)) ≤ b` frequently for every `b > -1`.
  have hge (b : ℝ) (hb : b < -1) : ∀ᶠ t : ℝ≥0 in atTop, b ≤ B t ω / √(2 * t * log (log t)) :=
    ((hU (-b) (by linarith)).and eventually_sqrt_two_mul_log_log_pos).mono fun t ⟨h1, h2⟩ ↦
      (le_div_iff₀ h2).2 (by simp only [Pi.neg_apply] at h1; linarith)
  have hle (b : ℝ) (hb : -1 < b) : ∃ᶠ t : ℝ≥0 in atTop, B t ω / √(2 * t * log (log t)) ≤ b :=
    ((hL (-b) (by linarith)).and_eventually eventually_sqrt_two_mul_log_log_pos).mono
      fun t ⟨h1, h2⟩ ↦ (div_le_iff₀ h2).2 (by simp only [Pi.neg_apply] at h1; linarith)
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb ↦
    liminf_le_of_frequently_le (hle b hb)
      (isBoundedUnder_of_eventually_ge (hge (-2) (by norm_num))))
    (le_of_forall_lt_imp_le_of_dense fun b hb ↦
      le_liminf_of_le (IsCoboundedUnder.of_frequently_le (hle 0 (by norm_num))) (hge b hb))

/-! ### The local law of the iterated logarithm -/

/-- Near `0` from the right, the local ratio `x h / √(2 h log (log (1 / h)))` of a path `x` is the
ratio at infinity `s x (1 / s) / √(2 s log (log s))` of its time inversion, read at `s = 1 / h`.
Both sides vanish when `log (log (1 / h)) ≤ 0`. -/
private theorem eventuallyEq_div_sqrt_mul_log_log_inv (x : ℝ≥0 → ℝ) :
    (fun h : ℝ≥0 ↦ x h / √(2 * h * log (log (1 / h)))) =ᶠ[𝓝[>] 0]
      (fun s : ℝ≥0 ↦ s * x (1 / s) / √(2 * s * log (log s))) ∘ (·⁻¹) := by
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hh' : (0 : ℝ) < h := NNReal.coe_pos.2 hh
  have hsq : 2 * (h : ℝ)⁻¹ * log (log (h : ℝ)⁻¹) =
      (h : ℝ)⁻¹ ^ 2 * (2 * h * log (log (h : ℝ)⁻¹)) := by
    field_simp
  simp only [Function.comp_apply, one_div, inv_inv, NNReal.coe_inv]
  rw [hsq, sqrt_mul (sq_nonneg _), sqrt_sq (inv_nonneg.2 hh'.le),
    mul_div_mul_left _ _ (inv_ne_zero hh'.ne')]

/-- **The local law of the iterated logarithm, upper limit.** For a fixed time `t`, almost surely
`limsup_{h ↓ 0} (B (t + h) - B t) / √(2 h log (log (1 / h))) = 1`. The exceptional null set
depends on `t`. -/
theorem ae_limsup_sub_div_sqrt_mul_log_log_one_div_eq_one (hB : IsBrownianReal B P)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, limsup (fun h : ℝ≥0 ↦ (B (t + h) ω - B t ω) / √(2 * h * log (log (1 / h))))
      (𝓝[>] 0) = 1 := by
  filter_upwards [(hB.shift t).inv.ae_limsup_div_sqrt_mul_log_log_eq_one] with ω hω
  rw [limsup_congr (eventuallyEq_div_sqrt_mul_log_log_inv (fun h ↦ B (t + h) ω - B t ω)),
    limsup_comp, Filter.map_inv, inv_nhdsGT_zero, hω]

/-- **The local law of the iterated logarithm, lower limit.** For a fixed time `t`, almost surely
`liminf_{h ↓ 0} (B (t + h) - B t) / √(2 h log (log (1 / h))) = -1`. The exceptional null set
depends on `t`. -/
theorem ae_liminf_sub_div_sqrt_mul_log_log_one_div_eq_neg_one (hB : IsBrownianReal B P)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, liminf (fun h : ℝ≥0 ↦ (B (t + h) ω - B t ω) / √(2 * h * log (log (1 / h))))
      (𝓝[>] 0) = -1 := by
  filter_upwards [(hB.shift t).inv.ae_liminf_div_sqrt_mul_log_log_eq_neg_one] with ω hω
  rw [liminf_congr (eventuallyEq_div_sqrt_mul_log_log_inv (fun h ↦ B (t + h) ω - B t ω)),
    liminf_comp, Filter.map_inv, inv_nhdsGT_zero, hω]

end ProbabilityTheory.IsBrownianReal
