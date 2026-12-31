/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.UnitCircle
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.FiniteProduct
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp
import TauCeti.RingTheory.RootsOfUnity.Orthogonality

/-!
# Gauss's digamma theorem

For integers `0 < p ≤ q`, the value of the digamma function `ψ = Complex.digamma` at the rational
point `p / q` is an explicit combination of Euler's constant, logarithms and a cotangent. With
`ω = e^{2πi/q}`,

`ψ(p / q) = -γ - ∑_{k=1}^{q-1} (1 - ω^{-kp}) log (1 - ωᵏ)`,

and taking real parts against the reflection formula gives **Gauss's digamma theorem**: for
`0 < p ≤ q`,

`ψ(p / q) = -γ - log q - (π / 2) cot (π p / q)`
`  + ½ ∑_{k=1}^{q-1} cos (2πkp / q) log (2 - 2 cos (2πk / q))`.

At `p = q` the cotangent term is `cot π`, which is `0` with Mathlib's convention `x / 0 = 0`, and
the formula reduces to `ψ(1) = -γ`.

The proof is Jensen's argument. Expanding the indicator of the residue class of `p` modulo `q`
in the characters `m ↦ ω^{km}` turns the partial sums of Gauss's series
`ψ(s) + γ = ∑ₙ (1 / (n + 1) - 1 / (s + n))` (`Complex.hasSum_gaussSeries`) at `s = p / q` into
finite combinations of the partial sums of the logarithmic series `∑ₘ ω^{km} / m`. On the unit
circle away from `1` these converge to `-log (1 - ωᵏ)`
(`Complex.tendsto_sum_range_taylorSeries_neg_log`).

## Main results

* `Complex.digamma_natCast_div_natCast`:
  `ψ(p / q) = -γ - ∑_{k=1}^{q-1} (1 - ω^{-kp}) log (1 - ωᵏ)` for `0 < p ≤ q`.
* `Real.digamma_natCast_div_natCast`: Gauss's digamma theorem for real digamma, `0 < p ≤ q`.
* `Real.digamma_one_quarter`: the instance `ψ(1 / 4) = -γ - π / 2 - 3 log 2`.
* `Real.digamma_five_quarters`: the recurrence instance `ψ(5 / 4) = 4 - γ - 3 log 2 - π / 2`.
* `Real.digamma_two_sub_digamma_five_quarters`: `ψ(2) - ψ(5 / 4) = π / 2 + 3 log 2 - 3`, the
  endpoint value used for the uniform digamma bound in `ZeroBalanced/Bounds.lean`.

The logarithms `log (2 sin (πk / q))` sum to `log q` by the product formula
`Real.sum_log_two_mul_sin_pi_mul_div`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 1.2.7, (1.2.16), p. 13, with Jensen's proof on pp. 14–15.
* [NIST DLMF, equation 5.4.19](https://dlmf.nist.gov/5.4.E19).
* B. Braams, `lean-DLMF`, `DLMF/Gamma/GaussDigamma.lean` (<https://github.com/bjbraams/lean-DLMF>)
  is a prior formalization of the case `q ≤ 4`: it derives `ψ` at `1/2, 1/3, 2/3, 1/4, 3/4` from
  the multiplication formula `∑_{k<m} ψ(s + k/m) = m ψ(ms) - m log m` and the reflection formula,
  and does not state the general formula. The proofs here follow Jensen's argument instead and
  are not adapted from it.
-/

public section

open Filter Finset Topology
open scoped Real

namespace Complex

/-- Character expansion of the residue class of `p` modulo `q`: weighting the partial sums of
the logarithmic series at the `q`-th roots of unity `ζᵏ` by `ζ^{k(q-p)} = ζ^{-kp}` leaves
exactly the terms `q / m` with `m ≡ p` modulo `q`, that is `m = qn + p`. -/
private theorem sum_pow_mul_sum_range_pow_div {ζ : ℂ} {p q : ℕ} (hζ : IsPrimitiveRoot ζ q)
    (hp : 0 < p) (hpq : p ≤ q) (N : ℕ) :
    ∑ k ∈ range q, (ζ ^ k) ^ (q - p) * ∑ m ∈ range (q * N + 1), (ζ ^ k) ^ m / m =
      ∑ n ∈ range N, (q : ℂ) / (q * n + p) := by
  -- Exchange the two sums and apply the orthogonality of the characters `k ↦ ζ^{ke}`.
  have hswap :
      ∑ k ∈ range q, (ζ ^ k) ^ (q - p) * ∑ m ∈ range (q * N + 1), (ζ ^ k) ^ m / m =
        ∑ m ∈ range (q * N + 1), (if q ∣ q - p + m then (q : ℂ) else 0) / m := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← hζ.sum_range_pow_pow_eq (q - p + m), sum_div]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_div_assoc']
    ring
  rw [hswap]
  clear hswap
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show q * (N + 1) + 1 = q * N + 1 + q by ring, sum_range_add, ih, sum_range_succ]
    congr 1
    -- Among `m = qN + 1, …, qN + q`, only `m = qN + p` lies in the residue class of `p`.
    have hdvd (i : ℕ) (hi : i < q) : q ∣ q - p + (q * N + 1 + i) ↔ i = p - 1 := by
      rw [show q - p + (q * N + 1 + i) = q * N + (q - p + 1 + i) by omega,
        Nat.dvd_add_right (dvd_mul_right q N)]
      constructor
      · intro h
        have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)
        omega
      · rintro rfl
        exact ⟨1, by omega⟩
    rw [sum_eq_single_of_mem (p - 1) (mem_range.mpr (by omega))]
    · have h := (hdvd (p - 1) (by omega)).mpr rfl
      rw [show q * N + 1 + (p - 1) = q * N + p by omega] at h ⊢
      simp only [h, ↓reduceIte, Nat.cast_add, Nat.cast_mul]
    · intro i hi hne
      have h : ¬q ∣ q - p + (q * N + 1 + i) := fun h ↦ hne ((hdvd i (mem_range.mp hi)).mp h)
      simp only [h, ↓reduceIte, zero_div]

/-- The core identity in terms of a primitive `q`-th root of unity `ζ`. -/
private theorem digamma_div_eq_sum_pow {ζ : ℂ} {p q : ℕ} (hζ : IsPrimitiveRoot ζ q)
    (hp : 0 < p) (hpq : p ≤ q) :
    digamma (p / q) = -Real.eulerMascheroniConstant -
      ∑ k ∈ Ico 1 q, (1 - (ζ ^ k) ^ (q - p)) * log (1 - ζ ^ k) := by
  have hq : 0 < q := hp.trans_le hpq
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  -- Gauss's series at `p / q`, as a limit of partial sums.
  have hgauss := (hasSum_gaussSeries (ne_neg_natCast_of_re_pos (b := p / q)
    (by simp only [div_natCast_re, natCast_re]; positivity))).tendsto_sum_nat
  -- The logarithmic series at the nontrivial roots of unity.
  set L : ℕ → ℕ → ℂ := fun k M ↦ ∑ m ∈ range M, (ζ ^ k) ^ m / m with hL
  have hpartial (N : ℕ) : ∑ n ∈ range N, (1 / ((n : ℂ) + 1) - 1 / (p / q + n)) =
      ∑ k ∈ Ico 1 q, (1 - (ζ ^ k) ^ (q - p)) * L k (q * N + 1) := by
    have hq' := sum_pow_mul_sum_range_pow_div hζ hq le_rfl N
    have hp' := sum_pow_mul_sum_range_pow_div hζ hp hpq N
    rw [Nat.sub_self] at hq'
    simp only [pow_zero, one_mul] at hq'
    have hterm (n : ℕ) : 1 / ((n : ℂ) + 1) - 1 / (p / q + n) =
        (q : ℂ) / (q * n + q) - (q : ℂ) / (q * n + p) := by
      rw [show (q : ℂ) * n + q = q * (n + 1) by ring, mul_comm (q : ℂ) n,
        show (p / q + n : ℂ) = (n * q + p) / q by
          rw [add_div, mul_div_cancel_right₀ _ hq0, add_comm]]
      field_simp
    rw [sum_congr rfl fun n _ ↦ hterm n, sum_sub_distrib, ← hq', ← hp', ← sum_sub_distrib]
    simp_rw [← one_sub_mul]
    rw [sum_range_eq_add_Ico _ hq]
    simp [hL]
  have hlim :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Ico 1 q, (1 - (ζ ^ k) ^ (q - p)) * L k (q * N + 1)) atTop
        (𝓝 (∑ k ∈ Ico 1 q, (1 - (ζ ^ k) ^ (q - p)) * -log (1 - ζ ^ k))) := by
    refine tendsto_finsetSum _ fun k hk ↦ (Tendsto.const_mul _ ?_)
    obtain ⟨hk1, hkq⟩ := mem_Ico.mp hk
    have hlog := tendsto_sum_range_taylorSeries_neg_log (z := ζ ^ k)
      (by rw [norm_pow, hζ.norm'_eq_one hq.ne', one_pow])
      (hζ.pow_ne_one_of_pos_of_lt (by omega) hkq)
    exact hlog.comp (tendsto_atTop_mono (fun N ↦ show N ≤ q * N + 1 by nlinarith) tendsto_id)
  have h := tendsto_nhds_unique hgauss (hlim.congr fun N ↦ (hpartial N).symm)
  simp only [mul_neg, sum_neg_distrib] at h
  linear_combination h

/-- For `0 < p ≤ q` and the primitive `q`-th root of unity `ω = e^{2πi/q}`,
`ψ(p / q) = -γ - ∑_{k=1}^{q-1} (1 - ω^{-kp}) log (1 - ωᵏ)`. -/
theorem digamma_natCast_div_natCast {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    digamma (p / q) = -Real.eulerMascheroniConstant - ∑ k ∈ Ico 1 q,
      (1 - exp (-(2 * π * I * k * p / q))) * log (1 - exp (2 * π * I * k / q)) := by
  have hq : 0 < q := hp.trans_le hpq
  have hζ := isPrimitiveRoot_exp q hq.ne'
  rw [digamma_div_eq_sum_pow hζ hp hpq]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.exp_two_pi_I_div_pow_pow_sub hpq, TauCeti.exp_two_pi_I_div_pow, ← mul_div_assoc]

/-- The sum of the identities at `p / q` and at `1 - p / q = (q - p) / q`, combined with the
reflection formula: for `0 < p < q`, `2 ψ(p / q) + π cot (π p / q)` is
`-2γ - ∑_{k=1}^{q-1} (2 - 2 cos (2πkp / q)) log (1 - ωᵏ)`. -/
private theorem digamma_mul_two_add_pi_mul_cot {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    digamma (p / q) * 2 + π * cot (π * (p / q)) =
      -2 * Real.eulerMascheroniConstant - ∑ k ∈ Ico 1 q,
        ((2 - 2 * Real.cos (2 * π * k * p / q) : ℝ) : ℂ) *
          log (1 - exp (2 * π * I / q) ^ k) := by
  have hq : 0 < q := hp.trans hpq
  have hζ := isPrimitiveRoot_exp q hq.ne'
  have hA := digamma_div_eq_sum_pow hζ hp hpq.le
  have hB := digamma_div_eq_sum_pow hζ (Nat.sub_pos_of_lt hpq) (Nat.sub_le q p)
  -- `p / q` is not an integer, so the reflection formula applies.
  have hint : ∀ n : ℤ, (p / q : ℂ) ≠ n := by
    intro n h
    have hn : (p / q : ℝ) = n := ofReal_injective (by push_cast; exact h)
    exact TauCeti.ne_intCast_of_mem_Ioo_zero_one
      ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast hpq)⟩ n hn
  rw [Nat.sub_sub_self hpq.le, Nat.cast_sub hpq.le, sub_div,
    div_self (Nat.cast_ne_zero.mpr hq.ne' : (q : ℂ) ≠ 0), digamma_one_sub hint] at hB
  -- `ω^{-kp} + ω^{kp} = 2 cos (2πkp / q)`
  have hcos (k : ℕ) : (1 - (exp (2 * π * I / q) ^ k) ^ (q - p)) +
      (1 - (exp (2 * π * I / q) ^ k) ^ p) =
        ((2 - 2 * Real.cos (2 * π * k * p / q) : ℝ) : ℂ) := by
    rw [TauCeti.exp_two_pi_I_div_pow_pow_sub hpq.le, ← pow_mul, TauCeti.exp_two_pi_I_div_pow,
      show (2 : ℂ) * π * I * ((k * p : ℕ) / q) = (2 * π * k * p / q : ℝ) * I by push_cast; ring,
      show (2 : ℂ) * π * I * k * p / q = (2 * π * k * p / q : ℝ) * I by push_cast; ring,
      ofReal_sub, ofReal_mul, ofReal_cos, ofReal_ofNat, ← neg_mul]
    linear_combination two_cos ((2 * π * k * p / q : ℝ) : ℂ)
  have hsplit : ∑ k ∈ Ico 1 q, ((2 - 2 * Real.cos (2 * π * k * p / q) : ℝ) : ℂ) *
      log (1 - exp (2 * π * I / q) ^ k) =
        ∑ k ∈ Ico 1 q, (1 - (exp (2 * π * I / q) ^ k) ^ (q - p)) *
          log (1 - exp (2 * π * I / q) ^ k) +
        ∑ k ∈ Ico 1 q, (1 - (exp (2 * π * I / q) ^ k) ^ p) *
          log (1 - exp (2 * π * I / q) ^ k) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by rw [← hcos k, add_mul]
  rw [hsplit]
  linear_combination hA + hB

end Complex

namespace Real

/-- Gauss's digamma theorem for `0 < p < q`, with `log (2 sin (πk / q))` in place of
`½ log (2 - 2 cos (2πk / q))`: the real part of `Complex.digamma_mul_two_add_pi_mul_cot`. -/
private theorem digamma_natCast_div_natCast_of_lt {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    digamma (p / q) = -eulerMascheroniConstant - log q - π / 2 * cot (π * p / q) +
      ∑ k ∈ Ico 1 q, cos (2 * π * k * p / q) * log (2 * sin (π * k / q)) := by
  -- `Re log (1 - ωᵏ) = log (2 sin (πk / q))`
  have hre (k : ℕ) : (Complex.log (1 - Complex.exp (2 * π * Complex.I / q) ^ k)).re =
      log (2 * sin (π * k / q)) := by
    rw [TauCeti.exp_two_pi_I_div_pow,
      show (2 : ℂ) * π * Complex.I * (k / q) = (2 * π * k / q : ℝ) * Complex.I by
        push_cast; ring, re_log_one_sub_exp_ofReal_mul_I,
      show 2 * π * k / q / 2 = π * k / q by ring]
  have h := Complex.digamma_mul_two_add_pi_mul_cot hp hpq
  rw [show (p / q : ℂ) = ((p / q : ℝ) : ℂ) by
      rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast],
    Complex.digamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_cot] at h
  have hre' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul,
    sub_zero, hre] at hre'
  have hsplit : ∑ k ∈ Ico 1 q, (2 - 2 * cos (2 * π * k * p / q)) * log (2 * sin (π * k / q)) =
      2 * ∑ k ∈ Ico 1 q, log (2 * sin (π * k / q)) -
        2 * ∑ k ∈ Ico 1 q, cos (2 * π * k * p / q) * log (2 * sin (π * k / q)) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, sum_log_two_mul_sin_pi_mul_div q] at hre'
  rw [mul_div_assoc π]
  linear_combination hre' / 2

/-- **Gauss's digamma theorem** (DLMF 5.4.19): for integers `0 < p ≤ q`,
`ψ(p / q) = -γ - log q - (π / 2) cot (π p / q) +`
`½ ∑_{k=1}^{q-1} cos (2πkp / q) log (2 - 2 cos (2πk / q))`.
At `p = q` the cotangent term is `cot π = 0` (Mathlib's convention for `cos π / sin π`), and the
formula reads `ψ(1) = -γ`. -/
theorem digamma_natCast_div_natCast {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    digamma (p / q) = -eulerMascheroniConstant - log q - π / 2 * cot (π * p / q) +
      1 / 2 * ∑ k ∈ Ico 1 q, cos (2 * π * k * p / q) * log (2 - 2 * cos (2 * π * k / q)) := by
  have hq : 0 < q := hp.trans_le hpq
  -- `½ log (2 - 2 cos θ) = log (2 sin (θ / 2))`
  have hsum : 1 / 2 * ∑ k ∈ Ico 1 q, cos (2 * π * k * p / q) *
      log (2 - 2 * cos (2 * π * k / q)) =
        ∑ k ∈ Ico 1 q, cos (2 * π * k * p / q) * log (2 * sin (π * k / q)) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * π * k / q = 2 * (π * k / q) by ring, cos_two_mul,
      show 2 - 2 * (2 * cos (π * k / q) ^ 2 - 1) = (2 * sin (π * k / q)) ^ 2 by
        rw [mul_pow, sin_sq]; ring, log_pow]
    push_cast
    ring
  rw [hsum]
  rcases hpq.lt_or_eq with hpq' | rfl
  · exact digamma_natCast_div_natCast_of_lt hp hpq'
  · -- At `p = q`: `ψ(1) = -γ`, `cot π = 0` and every `cos (2πk) = 1`.
    have hcos (k : ℕ) : cos (2 * π * k * p / p) = 1 := by
      rw [show 2 * π * k * p / p = k * (2 * π) by field_simp, cos_nat_mul_two_pi]
    rw [sum_congr rfl fun k _ ↦ by rw [hcos, one_mul], sum_log_two_mul_sin_pi_mul_div p,
      mul_div_assoc π, div_self (Nat.cast_ne_zero.mpr hq.ne'), mul_one, digamma_one,
      cot_eq_cos_div_sin, sin_pi, div_zero, mul_zero]
    ring

/-- Gauss's digamma theorem at `1 / 4`: `ψ(1 / 4) = -γ - π / 2 - 3 log 2`. -/
theorem digamma_one_quarter : digamma (1 / 4) = -eulerMascheroniConstant - π / 2 - 3 * log 2 := by
  have h := digamma_natCast_div_natCast (p := 1) (q := 4) one_pos (by norm_num)
  have hcot : cot (π * 1 / 4) = 1 := by
    rw [mul_one, cot_eq_cos_div_sin, cos_pi_div_four, sin_pi_div_four,
      div_self (by positivity)]
  have h1 : cos (2 * π * 1 * 1 / 4) = 0 := by
    rw [show 2 * π * 1 * 1 / 4 = π / 2 by ring, cos_pi_div_two]
  have h2 : cos (2 * π * 2 * 1 / 4) = -1 := by
    rw [show 2 * π * 2 * 1 / 4 = π by ring, cos_pi]
  have h3 : cos (2 * π * 3 * 1 / 4) = 0 := by
    rw [show 2 * π * 3 * 1 / 4 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have hl : log (2 - 2 * cos (2 * π * 2 / 4)) = 2 * log 2 := by
    rw [show 2 * π * 2 / 4 = π by ring, cos_pi, show (2 : ℝ) - 2 * -1 = 2 ^ 2 by norm_num,
      log_pow, Nat.cast_ofNat]
  simp only [Nat.cast_one, Nat.cast_ofNat, sum_Ico_eq_sum_range, sum_range_succ,
    sum_range_zero] at h
  norm_num only [h1, h2, h3, hl, hcot] at h
  rw [h, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  push_cast
  ring

/-- `ψ(5/4) = ψ(1/4) + 4 = 4 - γ - 3 log 2 - π/2`. -/
theorem digamma_five_quarters :
    digamma (5 / 4) = 4 - eulerMascheroniConstant - 3 * log 2 - π / 2 := by
  have h := digamma_apply_add_one (x := (1 / 4 : ℝ))
    (ne_neg_natCast_of_pos (by norm_num : (0 : ℝ) < 1 / 4))
  rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at h
  rw [h, digamma_one_quarter]
  ring

/-- `ψ(2) - ψ(5/4) = π/2 + 3 log 2 - 3`. -/
theorem digamma_two_sub_digamma_five_quarters :
    digamma 2 - digamma (5 / 4) = π / 2 + 3 * log 2 - 3 := by
  have h2 := digamma_apply_add_one (x := (1 : ℝ))
    (ne_neg_natCast_of_pos (by norm_num : (0 : ℝ) < 1))
  rw [show (1 : ℝ) + 1 = 2 by norm_num, digamma_one] at h2
  rw [h2, digamma_five_quarters]
  ring

end Real
