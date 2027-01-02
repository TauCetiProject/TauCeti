/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Basic

/-!
# `𝔓^τ_{mn}(cosh t)` at integral and half-integral degree

When `τ - n` is a natural number `q`, the factor `A_t(-θ)^{τ-n}` of the integrand of
`𝔓^τ_{mn}(cosh t)` is a polynomial of degree `q` in `e^{-iθ}`, while `A_t(θ)^{τ+n}` has only
nonnegative frequencies; hence the matrix elements `𝔓^τ_{n+k,n}(cosh t)` vanish for every natural
`k > q`. Symmetrically, they vanish for `m = n - k` when `τ + n` is a natural number `q < k`. At
the degree `ℓ = N/2`, `N ∈ ℕ`, with weights `m, n ∈ ℓ + ℤ`, both apply when `|n| ≤ ℓ`, and
`𝔓^ℓ_{mn}(cosh t) = 0` whenever `|n| ≤ ℓ < |m|`. For weights in the same lattice with
`|m|, |n| ≤ ℓ`, a finite sum in `cosh(t/2)` and `sinh(t/2)` gives the comparison with the
entry polynomial of `SU(2)`.

## Main declarations

* `TauCeti.SU11.boostMatrixElement_add_natCast_eq_zero`: `𝔓^τ_{n+k,n}(cosh t) = 0` when
  `τ - n = q ∈ ℕ` and `q < k`.
* `TauCeti.SU11.boostMatrixElement_sub_natCast_eq_zero`: `𝔓^τ_{n-k,n}(cosh t) = 0` when
  `τ + n = q ∈ ℕ` and `q < k`.
* `TauCeti.SU11.boostMatrixElement_eq_zero_of_lt`: for `ℓ = N/2` and `m, n ∈ ℓ + ℤ`,
  `𝔓^ℓ_{mn}(cosh t) = 0` when `|n| ≤ ℓ < |m|`.
* `TauCeti.SU11.boostMatrixElement_div_two_eq_sum`: for `ℓ = N/2` and `m, n ∈ ℓ + ℤ`
  with `|m|, |n| ≤ ℓ`,
  `𝔓^ℓ_{mn}(cosh t)` is a finite sum of products of powers of `cosh(t/2)` and `sinh(t/2)`.

## Implementation notes

The first vanishing is read off from the hypergeometric form
`TauCeti.SU11.boostMatrixElement_add_natCast_eq_ordinaryHypergeometric`, whose prefactor
`Ring.multichoose (-q) k` is zero for `q < k`; the second follows from the first by the sign
reversal `𝔓^τ_{-m,-n} = 𝔓^τ_{mn}` (`TauCeti.SU11.boostMatrixElement_neg_neg`).

For `n ∈ ℓ + ℤ` with `|n| ≤ ℓ = N/2`, both exponents `ℓ + n` and `ℓ - n` are natural numbers.
Integrating the product of the two binomial expansions term by term gives the finite sum.

The vanishing at half-integral degree is also formalized, under the same name, in B. Braams,
`lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>,
`SFVK/SU11/MatrixElementSpecialFunctions.lean`, `boostMatrixElement_eq_zero_of_lt`), through a
Laurent expansion of the matrix element; the reduction of the weights `N/2 + a`, `N/2 + b` to
natural shifts is adapted from there.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.6 (1)–(4), pp. 320–321, and §6.5.3 (4), p. 314.
-/

public section

noncomputable section

open Complex Finset
open scoped Real

namespace TauCeti.SU11

/-- **Vanishing above a natural `τ - n`.** If `τ - n` is a natural number `q`, then
`𝔓^τ_{n+k,n}(cosh t) = 0` for every natural `k > q` and every real `t`. -/
theorem boostMatrixElement_add_natCast_eq_zero {τ : ℂ} {n : ℝ} {q k : ℕ}
    (hq : τ - n = q) (hk : q < k) (t : ℝ) :
    boostMatrixElement τ (n + k) n t = 0 := by
  have hmult : Ring.multichoose (-(τ - n)) k = 0 := by
    have h := Ring.map_multichoose (Int.castRingHom ℂ) (-(q : ℤ)) k
    rw [Ring.multichoose_neg_of_lt q k hk, map_zero] at h
    rw [hq, h, map_neg, map_natCast]
  rw [boostMatrixElement_add_natCast_eq_ordinaryHypergeometric, hmult, zero_mul, zero_mul,
    mul_zero]

/-- **Vanishing below a natural `τ + n`.** If `τ + n` is a natural number `q`, then
`𝔓^τ_{n-k,n}(cosh t) = 0` for every natural `k > q` and every real `t`. -/
theorem boostMatrixElement_sub_natCast_eq_zero {τ : ℂ} {n : ℝ} {q k : ℕ}
    (hq : τ + n = q) (hk : q < k) (t : ℝ) :
    boostMatrixElement τ (n - k) n t = 0 := by
  have h := boostMatrixElement_neg_neg τ (-n) k t
  rw [Int.cast_natCast, neg_neg, neg_add, neg_neg, ← sub_eq_add_neg] at h
  rw [h]
  exact boostMatrixElement_add_natCast_eq_zero (q := q) (by push_cast; rw [sub_neg_eq_add, hq]) hk t

/-- **Vanishing at integral and half-integral degree.** For `ℓ = N/2` with `N ∈ ℕ` and weights
`m = ℓ + a`, `n = ℓ + b` with `a, b ∈ ℤ`, `𝔓^ℓ_{mn}(cosh t) = 0` whenever `|n| ≤ ℓ < |m|`. -/
theorem boostMatrixElement_eq_zero_of_lt (N : ℕ) (a b : ℤ) (t : ℝ)
    (hn : |(N / 2 + b : ℝ)| ≤ N / 2) (hm : (N / 2 : ℝ) < |(N / 2 + a : ℝ)|) :
    boostMatrixElement ((N : ℂ) / 2) (N / 2 + a) (N / 2 + b) t = 0 := by
  have hb : -(N : ℤ) ≤ b ∧ b ≤ 0 := by
    rw [abs_le] at hn
    exact ⟨by exact_mod_cast (by linarith : -(N : ℝ) ≤ b),
      by exact_mod_cast (by linarith : (b : ℝ) ≤ 0)⟩
  -- Write `n = ℓ + b` with `b = -q` and `N = p + q` for natural `p`, `q`.
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, b = -q := ⟨(-b).toNat, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, N = p + q := ⟨N - q, by omega⟩
  rcases lt_abs.mp hm with ha | ha
  · -- `m > ℓ`: then `m = n + k` with `k > q = τ - n`.
    have ha' : 0 < a := by exact_mod_cast (by push_cast at ha; linarith : (0 : ℝ) < a)
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = -q + k := ⟨(a + q).toNat, by omega⟩
    have hm' : ((p + q : ℕ) / 2 + (-q + k : ℤ) : ℝ) = (p + q : ℕ) / 2 + (-q : ℤ) + k := by
      push_cast
      ring
    rw [hm']
    exact boostMatrixElement_add_natCast_eq_zero (q := q) (by push_cast; ring) (by omega) t
  · -- `m < -ℓ`: then `m = n - k` with `k > p = τ + n`.
    have ha' : a < -(p + q : ℕ) := by exact_mod_cast (by linarith : (a : ℝ) < -(p + q : ℕ))
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = -q - k := ⟨(-q - a).toNat, by omega⟩
    have hm' : ((p + q : ℕ) / 2 + (-q - k : ℤ) : ℝ) = (p + q : ℕ) / 2 + (-q : ℤ) - k := by
      push_cast
      ring
    rw [hm']
    exact boostMatrixElement_sub_natCast_eq_zero (q := p) (by push_cast; ring) (by omega) t

/-- The integrand of `𝔓^ℓ_{mn}`, `ℓ = N/2`, `m = i - ℓ`, `n = k - ℓ`, by the binomial theorem. -/
private theorem boostIntegrand_div_two_eq_sum {N k : ℕ} (hk : k ≤ N) (i : ℕ) (t θ : ℝ) :
    boostIntegrand ((N : ℂ) / 2) (k - N / 2) ((i : ℤ) - k) t θ =
      ∑ s ∈ range (N - k + 1), ∑ a ∈ range (k + 1),
        (((k.choose a * (N - k).choose s : ℕ) : ℝ) * Real.cosh (t / 2) ^ (s + (k - a)) *
          Real.sinh (t / 2) ^ (a + (N - k - s)) : ℝ) *
            exp (((a + s + i - N : ℤ) : ℂ) * θ * I) := by
  have h1 : (N : ℂ) / 2 + ((k - N / 2 : ℝ) : ℂ) = (k : ℕ) := by push_cast; ring
  have h2 : (N : ℂ) / 2 - ((k - N / 2 : ℝ) : ℂ) = (N - k : ℕ) := by push_cast [hk]; ring
  rw [boostIntegrand_def, h1, h2, cpow_natCast, cpow_natCast, boostFactor_def, boostFactor_def,
    mul_comm (_ ^ k), add_pow, add_comm ((Real.cosh (t / 2) : ℂ)) (_ * exp (θ * I)), add_pow,
    sum_mul_sum, sum_mul]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  have hsN : s ≤ N - k := Nat.lt_succ_iff.1 (mem_range.1 hs)
  have hexp : exp (((a + s + i - N : ℤ) : ℂ) * θ * I) = exp (θ * I) ^ a *
      exp ((-θ : ℝ) * I) ^ (N - k - s) * exp (((i : ℤ) - k : ℤ) * θ * I) := by
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add]
    congr 1
    push_cast [hsN, hk]
    ring
  rw [hexp, mul_pow, mul_pow]
  push_cast
  ring

/-- **The finite sum at integral and half-integral degree.** For `ℓ = N/2` with `N ∈ ℕ` and the
weights `m = i - ℓ`, `n = k - ℓ`, `0 ≤ i, k ≤ N`,
`𝔓^ℓ_{mn}(cosh t) = Σ_s C(k, N-i-s) C(N-k, s) cosh(t/2)^{2s+i+k-N} sinh(t/2)^{2N-i-k-2s}`,
`0 ≤ s ≤ N - i`. -/
theorem boostMatrixElement_div_two_eq_sum {N i k : ℕ} (hi : i ≤ N) (hk : k ≤ N) (t : ℝ) :
    boostMatrixElement ((N : ℂ) / 2) (i - N / 2) (k - N / 2) t =
      ((∑ s ∈ range (N - i + 1), ((k.choose (N - i - s) * (N - k).choose s : ℕ) : ℝ) *
        Real.cosh (t / 2) ^ (2 * s + i + k - N) *
          Real.sinh (t / 2) ^ (2 * N - i - k - 2 * s) : ℝ) : ℂ) := by
  have hm : (i - N / 2 : ℝ) = (k - N / 2) + ((i : ℤ) - k : ℤ) := by push_cast; ring
  rw [hm, boostMatrixElement_eq_boostIntegrand]
  simp only [boostIntegrand_div_two_eq_sum hk]
  rw [intervalIntegral.integral_finsetSum fun s _ ↦ Continuous.intervalIntegrable
    (by fun_prop) _ _, mul_sum, ofReal_sum]
  have hchar (j : ℤ) : ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, exp (j * θ * I) =
      if j = 0 then 1 else 0 := by
    have h := integral_add_two_pi_cexp_intCast_mul_mul_I j 0
    rw [zero_add] at h
    rw [h]
    split_ifs
    · push_cast
      field_simp
    · simp
  -- the term `(s, a)` contributes only when `a + s + i = N`
  have hterm (s : ℕ) : ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ∑ a ∈ range (k + 1),
      (((k.choose a * (N - k).choose s : ℕ) : ℝ) * Real.cosh (t / 2) ^ (s + (k - a)) *
        Real.sinh (t / 2) ^ (a + (N - k - s)) : ℝ) * exp (((a + s + i - N : ℤ) : ℂ) * θ * I) =
      if s ≤ N - i then ((((k.choose (N - i - s) * (N - k).choose s : ℕ) : ℝ) *
        Real.cosh (t / 2) ^ (2 * s + i + k - N) *
          Real.sinh (t / 2) ^ (2 * N - i - k - 2 * s) : ℝ) : ℂ) else 0 := by
    rw [intervalIntegral.integral_finsetSum fun a _ ↦ Continuous.intervalIntegrable
      (by fun_prop) _ _, mul_sum]
    simp only [intervalIntegral.integral_const_mul, mul_left_comm (((2 * π : ℝ) : ℂ)⁻¹),
      hchar]
    split_ifs with hs
    · by_cases ha : N - i - s ≤ k
      · rw [sum_eq_single_of_mem (N - i - s) (mem_range.2 (by omega)) fun a _ hne ↦ by
          rw [ite_eq_right (by omega), mul_zero], ite_eq_left (by omega), mul_one]
        by_cases hsk : s ≤ N - k
        · have hc : s + (k - (N - i - s)) = 2 * s + i + k - N := by omega
          have hs' : N - i - s + (N - k - s) = 2 * N - i - k - 2 * s := by omega
          rw [hc, hs']
        · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsk)]
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ha)]
        rw [sum_eq_zero fun a ha' ↦ by
          rw [ite_eq_right (by have := mem_range.1 ha'; omega), mul_zero]]
        simp
    · exact sum_eq_zero fun a _ ↦ by rw [ite_eq_right (by omega), mul_zero]
  simp only [hterm]
  rw [← sum_filter]
  -- both ranges contain every `s` with `s ≤ N - i` and `s ≤ N - k`
  refine sum_subset (fun s hs ↦ mem_range.2 (by simp only [mem_filter] at hs; omega))
    fun s hs hs' ↦ ?_
  have : N - k < s := by
    simp only [mem_filter, mem_range, not_and] at hs hs'
    omega
  simp [Nat.choose_eq_zero_of_lt this]

end TauCeti.SU11
