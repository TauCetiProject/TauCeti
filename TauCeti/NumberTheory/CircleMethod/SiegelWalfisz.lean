/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ResidueClass
public import TauCeti.NumberTheory.CircleMethod.AdditiveCharacter
public import TauCeti.NumberTheory.CircleMethod.RamanujanSum
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# The Siegel–Walfisz proposition and exponential sums at rationals

The major arcs of the circle method evaluate the exponential sum over primes
`∑_{n ≤ x} Λ(n) e(an/q)` at a reduced fraction `a/q` through the distribution of primes in the
residue classes modulo `q`. This file records that passage.

* `TauCeti.SiegelWalfiszBound` is the Siegel–Walfisz theorem with a logarithmic saving, stated as
  a proposition: for all `A, B > 0` there is `C` such that
  `|ψ(x; q, a) - x / φ(q)| ≤ C x / (log x)^A` for every `x ≥ 2`, every `1 ≤ q ≤ (log x)^B` and
  every unit `a` of `ZMod q`. The constant is chosen before `x`, `q` and `a`: a bound with a
  constant depending on `q` would not control the major arcs, where `q` grows with `x`. The
  classical proof goes through Siegel's theorem and gives no way to compute `C`; the results that
  need the bound take it as a hypothesis.
* `TauCeti.norm_sum_vonMangoldt_mul_expTwoPiI_sub_sum_psiAP_le`: for every integer `a`, `q ≥ 1` and
  `x ≥ 1`, the exponential sum `∑_{n ≤ x} Λ(n) e(an/q)` differs from
  `∑_{b ∈ (ℤ/qℤ)ˣ} e(ab/q) ψ(x; q, b)` by at most `log q · log x / log 2`. The difference comes
  from the prime powers `n ≤ x` with `gcd(n, q) > 1`, which are powers of the at most
  `log q / log 2` primes dividing `q`, and each of these primes contributes at most `log x`.
* `TauCeti.norm_sum_vonMangoldt_mul_expTwoPiI_sub_le_of_abs_psiAP_sub_le`: if every reduced class
  satisfies `|ψ(x; q, b) - x / φ(q)| ≤ E`, then for `gcd(a, q) = 1`,
  `|∑_{n ≤ x} Λ(n) e(an/q) - (μ(q) / φ(q)) x| ≤ log q · log x / log 2 + φ(q) E`. The main term
  is `x / φ(q)` times the Ramanujan sum `c_q(a) = ∑_{b ∈ (ℤ/qℤ)ˣ} e(ab/q) = μ(q)`.
* `TauCeti.SiegelWalfiszBound.exists_norm_sum_vonMangoldt_mul_expTwoPiI_sub_le`: under the
  Siegel–Walfisz bound, for `gcd(a, q) = 1`,
  `∑_{n ≤ x} Λ(n) e(an/q) = (μ(q) / φ(q)) x + O(x / (log x)^A)` uniformly in
  `1 ≤ q ≤ (log x)^B`. Partial summation in a further frequency `β` turns this into the
  approximation of the exponential sum over primes on a major arc around `a/q`.

For a residue `b` of `ZMod q`, the phase `e(ab/q)` is Mathlib's standard additive character
`ZMod.toCircle` at `ab`, which agrees with `e(m/q)` at the residue of an integer `m`
(`TauCeti.expTwoPiI_intCast_div`).

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapters 22
  (the Siegel–Walfisz theorem) and 26 (its use on the major arcs).
-/

public section

noncomputable section

open Finset ArithmeticFunction Chebyshev
open scoped Real ArithmeticFunction.Moebius

namespace TauCeti

/-- The Siegel–Walfisz theorem with a logarithmic saving, as a proposition: for all `A, B > 0`
there is `C` such that `|ψ(x; q, a) - x / φ(q)| ≤ C x / (log x)^A` for all real `x ≥ 2`, all
`1 ≤ q ≤ (log x)^B` and all units `a` of `ZMod q`. The constant depends only on `A` and `B`. -/
def SiegelWalfiszBound : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, ∀ (x : ℝ) (q : ℕ) (a : ZMod q),
    2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B → IsUnit a →
      |psiAP q a x - x / q.totient| ≤ C * x / Real.log x ^ A

/-- At a rational `m / q`, the additive character `e` is the standard additive character
`ZMod.toCircle` of `ZMod q` at the residue of `m`. -/
theorem expTwoPiI_intCast_div (q : ℕ) [NeZero q] (m : ℤ) :
    expTwoPiI (m / q) = ZMod.toCircle (m : ZMod q) := by
  rw [ZMod.toCircle_intCast, expTwoPiI_def]
  push_cast
  ring_nf

/-- **Exponential sums over primes at a rational.** For every integer `a`, modulus `q ≥ 1` and
`x ≥ 1`, the sum `∑_{n ≤ x} Λ(n) e(an/q)` differs from `∑_{b ∈ (ℤ/qℤ)ˣ} ψ(x; q, b) e(ab/q)` by
at most `log q · log x / log 2`: only the prime powers `n ≤ x` sharing a prime factor with `q` are
lost, and each of the at most `log q / log 2` primes dividing `q` contributes at most `log x`. -/
theorem norm_sum_vonMangoldt_mul_expTwoPiI_sub_sum_psiAP_le (q : ℕ) [NeZero q] (a : ℤ) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * expTwoPiI (a * n / q) -
        ∑ b : ZMod q with IsUnit b, (psiAP q b x : ℂ) * ZMod.toCircle ((a : ZMod q) * b)‖ ≤
      Real.log q * Real.log x / Real.log 2 := by
  have hw (n : ℕ) :
      (ZMod.toCircle ((a : ZMod q) * (n : ZMod q)) : ℂ) = expTwoPiI (a * n / q) := by
    rw [show (a : ℝ) * n / q = ((a * n : ℤ) : ℝ) / q by push_cast; ring, expTwoPiI_intCast_div,
      Int.cast_mul, Int.cast_natCast]
  have h := norm_sum_vonMangoldt_smul_sub_sum_psiAP_smul_le
    (f := fun b : ZMod q ↦ (ZMod.toCircle ((a : ZMod q) * b) : ℂ))
    (fun b _ ↦ (Circle.norm_coe _).le) hx
  simp only [Complex.real_smul, hw] at h
  refine h.trans ?_
  rw [le_div_iff₀ (Real.log_pos one_lt_two), mul_right_comm]
  exact mul_le_mul_of_nonneg_right (Nat.card_primeFactors_mul_log_two_le q)
    (Real.log_nonneg hx)

/-- **From residue classes to exponential sums.** If `|ψ(x; q, b) - x / φ(q)| ≤ E` for every
unit `b` modulo `q ≥ 1`, then for every integer `a` coprime to `q` and every `x ≥ 1`,
`|∑_{n ≤ x} Λ(n) e(an/q) - (μ(q) / φ(q)) x| ≤ log q · log x / log 2 + φ(q) E`. The main term is
`x / φ(q)` times the Ramanujan sum `c_q(a) = ∑_{b ∈ (ℤ/qℤ)ˣ} e(ab/q) = μ(q)`. -/
theorem norm_sum_vonMangoldt_mul_expTwoPiI_sub_le_of_abs_psiAP_sub_le (q : ℕ) [NeZero q] {a : ℤ}
    (ha : Int.gcd a q = 1) {x E : ℝ} (hx : 1 ≤ x)
    (hE : ∀ b : ZMod q, IsUnit b → |psiAP q b x - x / q.totient| ≤ E) :
    ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * expTwoPiI (a * n / q) - μ q / q.totient * x‖ ≤
      Real.log q * Real.log x / Real.log 2 + q.totient * E := by
  set e : ZMod q → ℂ := fun b ↦ ZMod.toCircle ((a : ZMod q) * b) with he
  have hmain : ∑ b : ZMod q with IsUnit b, ((x / q.totient : ℝ) : ℂ) * e b =
      μ q / q.totient * x := by
    rw [← mul_sum, he, ← ramanujanSum_eq_sum_isUnit, ramanujanSum_of_gcd_eq_one ha]
    push_cast
    ring
  -- There are `φ(q)` reduced classes: count them as the terms of `c_q(0) = φ(q)`.
  have hcard : (#{b : ZMod q | IsUnit b} : ℝ) = q.totient := by
    have h := (ramanujanSum_eq_sum_isUnit q 0).symm.trans (ramanujanSum_zero_right q)
    simp only [Int.cast_zero, zero_mul, AddChar.map_zero_eq_one, Circle.coe_one, sum_const,
      nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hunits : ‖∑ b : ZMod q with IsUnit b,
      ((psiAP q b x - x / q.totient : ℝ) : ℂ) * e b‖ ≤ q.totient * E := by
    refine (norm_sum_le _ _).trans <| (sum_le_sum fun b hb ↦ ?_).trans_eq
      (by rw [sum_const, nsmul_eq_mul, hcard])
    rw [norm_mul, he, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hE b (mem_filter.1 hb).2
  have hsplit : ∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * expTwoPiI (a * n / q) - μ q / q.totient * x =
      (∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * expTwoPiI (a * n / q) -
        ∑ b : ZMod q with IsUnit b, (psiAP q b x : ℂ) * e b) +
      ∑ b : ZMod q with IsUnit b, ((psiAP q b x - x / q.totient : ℝ) : ℂ) * e b := by
    rw [← hmain]
    push_cast
    simp only [sub_mul, sum_sub_distrib]
    ring
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_sum_vonMangoldt_mul_expTwoPiI_sub_sum_psiAP_le q a hx) hunits)

/-- **The Siegel–Walfisz theorem twisted by `e(an/q)`.** Assume `SiegelWalfiszBound`. For all
`A, B > 0` there is `C` such that for every `x ≥ 2`, every `1 ≤ q ≤ (log x)^B` and every integer
`a` with `gcd(a, q) = 1`,
`|∑_{n ≤ x} Λ(n) e(an/q) - (μ(q) / φ(q)) x| ≤ C x / (log x)^A`. -/
theorem SiegelWalfiszBound.exists_norm_sum_vonMangoldt_mul_expTwoPiI_sub_le
    (hSW : SiegelWalfiszBound) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, ∀ (x : ℝ) (q : ℕ) (a : ℤ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
      Int.gcd a q = 1 →
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * expTwoPiI (a * n / q) - μ q / q.totient * x‖ ≤
          C * x / Real.log x ^ A := by
  obtain ⟨C₀, hC₀⟩ := hSW (A + B) B (by linarith) hB
  set K : ℝ := (A + B + 1) ^ (A + B + 1)
  refine ⟨C₀ + K / Real.log 2, fun x q a hx hq hqB ha ↦ ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL A
  set E : ℝ := C₀ * x / Real.log x ^ (A + B) with hE
  -- The class `1` is reduced, so the Siegel–Walfisz error `E` is nonnegative.
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hC₀ x q 1 hx hq hqB isUnit_one)
  -- `log q ≤ q ≤ (log x)^B`, `φ(q) ≤ q`, and `(log x)^(A + B + 1) ≤ K x`.
  have hlogq : Real.log q ≤ Real.log x ^ B := (Real.log_le_self (Nat.cast_nonneg q)).trans hqB
  have hφ : (q.totient : ℝ) ≤ Real.log x ^ B := (Nat.cast_le.2 q.totient_le).trans hqB
  have hpow : Real.log x ^ A * (Real.log x ^ B * Real.log x) ≤ K * x := by
    have := log_rpow_le_div_rpow_mul_rpow (by linarith : (1 : ℝ) ≤ x) one_pos
      (by linarith : 0 ≤ A + B + 1)
    rwa [div_one, Real.rpow_one, Real.rpow_add hL, Real.rpow_add hL, Real.rpow_one,
      mul_assoc] at this
  calc _ ≤ Real.log q * Real.log x / Real.log 2 + q.totient * E :=
        norm_sum_vonMangoldt_mul_expTwoPiI_sub_le_of_abs_psiAP_sub_le q ha (by linarith)
          fun b hb ↦ hC₀ x q b hx hq hqB hb
    _ ≤ Real.log x ^ B * Real.log x / Real.log 2 + Real.log x ^ B * E := by
        gcongr
    _ ≤ K / Real.log 2 * x / Real.log x ^ A + C₀ * x / Real.log x ^ A := by
        gcongr ?_ + ?_
        · rw [le_div_iff₀ hLA]
          calc Real.log x ^ B * Real.log x / Real.log 2 * Real.log x ^ A
              = Real.log x ^ A * (Real.log x ^ B * Real.log x) / Real.log 2 := by ring
            _ ≤ K * x / Real.log 2 := by gcongr
            _ = K / Real.log 2 * x := by ring
        · rw [hE, Real.rpow_add hL]
          exact (by field_simp : _ = C₀ * x / Real.log x ^ A).le
    _ = (C₀ + K / Real.log 2) * x / Real.log x ^ A := by ring

end TauCeti
