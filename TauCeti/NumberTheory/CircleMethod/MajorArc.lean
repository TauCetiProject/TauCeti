/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CircleMethod.PrimeExpSum
public import TauCeti.NumberTheory.CircleMethod.SiegelWalfisz
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# The prime exponential sum on the major arcs

Assume `TauCeti.SiegelWalfiszBound` and fix `A : ℝ` and `B > 0`. For every `m ≤ N` and
reduced fraction `a/q` with `1 ≤ q ≤ (log N)^B`, we approximate the von Mangoldt sum
`S_m(a/q + β)` by the geometric sum `T_m(β) = ∑_{n=1}^m e(nβ)` weighted by `μ(q)/φ(q)`.
This separates the arithmetic of the centre of a major arc from the dependence on the
displacement `β` when integrating powers of the prime exponential sum.

* `TauCeti.SiegelWalfiszBound.exists_norm_primeExpSum_sub_le` bounds the error at the
  centre by `O(N / (log N)^A)`. The modulus range depends on the outer cutoff `N`
  even when the prefix of length `m` is very short.
* `TauCeti.SiegelWalfiszBound.primeExpSum_majorArc` bounds the error at every
  real displacement `β` by `O((1 + |β| m) N / (log N)^A)`. Both implied constants
  depend only on `A` and `B`.

The input at a rational is
`TauCeti.SiegelWalfiszBound.exists_norm_sum_vonMangoldt_mul_expTwoPiI_sub_le`.
The finite Abel inequality `TauCeti.norm_primeExpSum_add_sub_le_of_prefix` keeps the
geometric sum discrete throughout. At `q = 2` the coefficient is `-1`,
in agreement with the exact evaluation `TauCeti.primeExpSum_one_div_two` in
`TauCeti.NumberTheory.CircleMethod.PrimeExpSum`.

## References

The classical major-arc argument for the three-primes theorem appears in the following
accounts. The separate outer cutoff and the explicit split at `exp(2) √N` are used here
to give the uniform finite version.

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., revised by H. L. Montgomery,
  GTM 74, Springer, 2000, Chapter 26 (Sums of Three Primes).
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53,
  2004, §19.4.
-/

public section

noncomputable section

open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TauCeti

-- For `|c| ≤ 1`, `A ≥ 0` and `m ≤ exp(2) √N`, the trivial estimate gives
-- `|S_m(α) - c m| (log N)^A ≤ (log 4 + 1) exp(2) (2A)^A N`. This includes the empty prefix
-- and avoids using a logarithmic denominator at `m = 1`.
private theorem norm_primeExpSum_sub_mul_log_rpow_le_of_le_exp_mul_sqrt
    {N m : ℕ} (α : ℝ) {c : ℂ} (hc : ‖c‖ ≤ 1) {A : ℝ} (hA : 0 ≤ A)
    (hm : (m : ℝ) ≤ exp 2 * √N) :
    ‖primeExpSum m α - c * m‖ * log N ^ A ≤
      (log 4 + 1) * exp 2 * (A / (1 / 2)) ^ A * N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, sqrt_zero, mul_zero, Nat.cast_nonpos] at hm
    simp [hm]
  have hlog := log_rpow_le_div_rpow_mul_rpow (Nat.one_le_cast.mpr hN)
    (by norm_num : (0 : ℝ) < 1 / 2) hA
  rw [← sqrt_eq_rpow] at hlog
  calc
    _ ≤ (log 4 + 1) * (exp 2 * √N) * ((A / (1 / 2)) ^ A * √N) := by
      refine mul_le_mul ((norm_primeExpSum_sub_mul_le m α c).trans ?_) hlog
        (by positivity) (by positivity)
      gcongr
    _ = (log 4 + 1) * exp 2 * (A / (1 / 2)) ^ A * (√N * √N) := by ring
    _ = _ := by rw [Real.mul_self_sqrt N.cast_nonneg]

/-- **Uniform rational prefix estimate.** Assume Siegel–Walfisz. For every real
`A` and every `B > 0` there is a positive constant `C` such that for every reduced fraction `a/q`
with `1 ≤ q ≤ (log N)^B` and every `m ≤ N`,
`|S_m(a/q) - (μ(q)/φ(q)) m| ≤ C N / (log N)^A`. In particular the same constant
works for all the partial sums needed for summation by parts. -/
theorem SiegelWalfiszBound.exists_norm_primeExpSum_sub_le
    (hSW : SiegelWalfiszBound) (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N m q : ℕ) (a : ℤ),
      m ≤ N → 1 ≤ q → (q : ℝ) ≤ log N ^ B → Int.gcd a q = 1 →
        ‖primeExpSum m (a / q) - μ q / q.totient * m‖ ≤ C * N / log N ^ A := by
  let D := max A 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right A 1)
  obtain ⟨C, hC⟩ := hSW.exists_norm_sum_vonMangoldt_mul_expTwoPiI_sub_le hD
    (mul_pos two_pos hB)
  let K := (log 4 + 1) * exp 2 * (D / (1 / 2)) ^ D
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K + |C| * 2 ^ D, by positivity, fun N m q a hm hq hqB ha ↦ ?_⟩
  have hL1 : 1 ≤ log N := by
    rw [← rpow_le_rpow_iff zero_le_one (log_natCast_nonneg N) hB, one_rpow]
    exact (Nat.one_le_cast.mpr hq).trans hqB
  have hL := zero_lt_one.trans_le hL1
  have hN := hL.trans_le (log_le_self N.cast_nonneg)
  have hpow : log N ^ A ≤ log N ^ D := rpow_le_rpow_of_exponent_le hL1 (le_max_left A 1)
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans ?_
  rcases le_or_gt (m : ℝ) (exp 2 * √N) with hs | hl
  · refine (norm_primeExpSum_sub_mul_log_rpow_le_of_le_exp_mul_sqrt _ ?_ hD.le hs).trans ?_
    · rw [norm_div, Complex.norm_natCast, ← ramanujanSum_one_right]
      exact div_le_one_of_le₀ (norm_ramanujanSum_le_totient q 1) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) N.cast_nonneg
  -- Above the split we have both log N ≤ 2 log m and 2 ≤ log m.
  have hlog := log_lt_log (by positivity) hl
  rw [log_mul (by positivity) (by positivity), log_exp, log_sqrt N.cast_nonneg] at hlog
  have hmL : 2 ≤ log m := by linarith
  have hcomp : log N ≤ 2 * log m := by linarith
  have hmB : (q : ℝ) ≤ log m ^ (2 * B) := by
    rw [rpow_mul (log_natCast_nonneg m), rpow_two, sq]
    exact hqB.trans (rpow_le_rpow hL.le
      (hcomp.trans (mul_le_mul_of_nonneg_right hmL (log_natCast_nonneg m))) hB.le)
  have hm2 := hmL.trans (log_le_self m.cast_nonneg)
  have h := hC m q a hm2 hq hmB ha
  rw [Nat.floor_natCast, ← primeExpSum_div_eq_sum_Ioc, Complex.ofReal_natCast] at h
  have hmpos : 0 < log m := two_pos.trans_le hmL
  calc
    _ ≤ (|C| * N / log m ^ D) * (2 * log m) ^ D := by
      refine mul_le_mul (h.trans ?_) (rpow_le_rpow hL.le hcomp hD.le)
        (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right
        (mul_le_mul (le_abs_self C) (Nat.cast_le.mpr hm) m.cast_nonneg (abs_nonneg C))
        (by positivity)
    _ = |C| * 2 ^ D * N := by
      rw [Real.mul_rpow (by norm_num) hmpos.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hK.le) N.cast_nonneg

/-- **Major-arc approximation for the prime exponential sum.** Assume Siegel–Walfisz.
For every real `A` and every `B > 0` there is a positive constant `C` such that whenever
`m ≤ N`, `1 ≤ q ≤ (log N)^B` and `gcd(a, q) = 1`, for every real `β` we have
`|S_m(a/q + β) - (μ(q)/φ(q)) T_m(β)| ≤ C (1 + |β| m) N / (log N)^A`.
The full sum is obtained by taking `m = N`. -/
theorem SiegelWalfiszBound.primeExpSum_majorArc
    (hSW : SiegelWalfiszBound) (A B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N m q : ℕ) (a : ℤ) (β : ℝ),
      m ≤ N → 1 ≤ q → (q : ℝ) ≤ log N ^ B → Int.gcd a q = 1 →
        ‖primeExpSum m (a / q + β) -
          μ q / q.totient * ∑ n ∈ Icc 1 m, expTwoPiI (n * β)‖ ≤
            C * (1 + |β| * m) * N / log N ^ A := by
  obtain ⟨K, hK, h⟩ := hSW.exists_norm_primeExpSum_sub_le A hB
  refine ⟨2 * π * K, by positivity, fun N m q a β hm hq hqB ha ↦ ?_⟩
  have hprefix (k : ℕ) (hk : k ≤ m) := h N k q a (hk.trans hm) hq hqB ha
  refine (norm_primeExpSum_add_sub_le_of_prefix hprefix).trans ?_
  calc
    _ ≤ (2 * π + 2 * π * |β| * m) * (K * N / log N ^ A) := by
      have := log_natCast_nonneg N
      gcongr
      linarith [two_le_pi]
    _ = _ := by ring

end TauCeti
