/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CircleMethod.PrimeExpSum

/-!
# The three-primes counts and their integral representation

The circle method for sums of three primes studies two counting functions of a natural number
`N`.

* `TauCeti.threePrimeWeight N = r(N)` is the sum of `Λ(n₁) Λ(n₂) Λ(n₃)` over the ordered triples
  of positive integers with `n₁ + n₂ + n₃ = N`, with `Λ` the von Mangoldt function
  (`TauCeti.threePrimeWeight_eq_sum_filter`). It is the count that the analysis reaches directly.
* `TauCeti.threePrimeCount N = R(N)` is the number of ordered triples of primes with sum `N`
  (`TauCeti.threePrimeCount_eq_card`). It is positive exactly when `N` is a sum of three primes
  (`TauCeti.threePrimeCount_pos_iff`).

Both are defined as sums over the first two entries, the third being `N - n₁ - n₂`, and both
vanish for `N < 6` (`TauCeti.threePrimeWeight_eq_zero_of_lt`,
`TauCeti.threePrimeCount_eq_zero_of_lt`).

The main result is the integral representation
`r(N) = ∫₀¹ S(α)³ e(-Nα) dα` (`TauCeti.threePrimeWeight_eq_integral`), where
`S(α) = ∑_{n=1}^N Λ(n) e(nα)` is `TauCeti.primeExpSum N α`. It is the starting point of the
circle method: the integral is split into major and minor arcs, which are estimated separately.

The first values are `r(6) = (log 2)³`, from the triple `(2, 2, 2)`, and
`r(7) = 3 (log 2)² log 3`, from the three orders of `(2, 2, 3)`; `R(6) = 1`, `R(7) = 3` and
`R(9) = 4`, the last from the three orders of `(2, 2, 5)` and from `(3, 3, 3)`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapter 26.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  §19.4.
-/

public section

noncomputable section

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti

/-- The weighted three-primes count `r(N)`: the sum of `Λ(n₁) Λ(n₂) Λ(n₃)` over the ordered
triples of positive integers with `n₁ + n₂ + n₃ = N`, with `Λ` the von Mangoldt function. The sum
runs over `n₁` and `n₂`, with `n₃ = N - n₁ - n₂`; `threePrimeWeight_eq_sum_filter` is the form
symmetric in the three entries. -/
def threePrimeWeight (N : ℕ) : ℝ :=
  ∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N, if n₁ + n₂ < N then Λ n₁ * Λ n₂ * Λ (N - n₁ - n₂) else 0

theorem threePrimeWeight_def (N : ℕ) :
    threePrimeWeight N =
      ∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
        if n₁ + n₂ < N then Λ n₁ * Λ n₂ * Λ (N - n₁ - n₂) else 0 := (rfl)

/-- The three-primes count `R(N)`: the number of ordered triples of primes with sum `N`, counted
as the pairs of primes `(p₁, p₂)` with `p₁ + p₂ < N` and `N - p₁ - p₂` prime;
`threePrimeCount_eq_card` is the form symmetric in the three entries. -/
def threePrimeCount (N : ℕ) : ℕ :=
  #{x ∈ Icc 1 N ×ˢ Icc 1 N | x.1.Prime ∧ x.2.Prime ∧ x.1 + x.2 < N ∧ (N - x.1 - x.2).Prime}

theorem threePrimeCount_def (N : ℕ) :
    threePrimeCount N =
      #{x ∈ Icc 1 N ×ˢ Icc 1 N |
        x.1.Prime ∧ x.2.Prime ∧ x.1 + x.2 < N ∧ (N - x.1 - x.2).Prime} := (rfl)

/-! ### The weighted count -/

/-- Summing over the third entry `c` of a triple of positive integers with `a + b + c = N` leaves
the term at `c = N - a - b`, which is present exactly when `a + b < N`. -/
private theorem sum_Icc_ite_add_eq {M : Type*} [AddCommMonoid M] (N a b : ℕ) (g : ℕ → M) :
    ∑ c ∈ Icc 1 N, (if a + b + c = N then g c else 0) =
      if a + b < N then g (N - a - b) else 0 := by
  split_ifs with h
  · rw [sum_eq_single (N - a - b) (fun c _ hc ↦ ite_eq_right (by omega))
      (fun hmem ↦ absurd (mem_Icc.2 ⟨by omega, by omega⟩) hmem)]
    exact ite_eq_left (by omega)
  · exact sum_eq_zero fun c hc ↦ ite_eq_right (by have := (mem_Icc.1 hc).1; omega)

/-- `r(N)` is the sum of `Λ(n₁) Λ(n₂) Λ(n₃)` over the ordered triples of positive integers with
`n₁ + n₂ + n₃ = N`. -/
theorem threePrimeWeight_eq_sum_filter (N : ℕ) :
    threePrimeWeight N =
      ∑ x ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N with x.1 + x.2.1 + x.2.2 = N,
        Λ x.1 * Λ x.2.1 * Λ x.2.2 := by
  simp only [threePrimeWeight_def, sum_filter, sum_product, sum_Icc_ite_add_eq]

theorem threePrimeWeight_nonneg (N : ℕ) : 0 ≤ threePrimeWeight N := by
  rw [threePrimeWeight_def]
  refine sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg) ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

/-- `r(N) = 0` for `N < 6`: three positive integers with sum less than `6` include a `1`, and
`Λ(1) = 0`. -/
theorem threePrimeWeight_eq_zero_of_lt {N : ℕ} (hN : N < 6) : threePrimeWeight N = 0 := by
  rw [threePrimeWeight_def]
  refine sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ ?_
  split_ifs with h
  · have h1 : a = 1 ∨ b = 1 ∨ N - a - b = 1 := by
      have := (mem_Icc.1 ha).1
      have := (mem_Icc.1 hb).1
      omega
    rcases h1 with h1 | h1 | h1 <;> simp [h1]
  · rfl

/-- **The integral representation of the weighted three-primes count**:
`r(N) = ∫₀¹ S(α)³ e(-Nα) dα`, where `S(α) = ∑_{n=1}^N Λ(n) e(nα)`. -/
theorem threePrimeWeight_eq_integral (N : ℕ) :
    (threePrimeWeight N : ℂ) =
      ∫ α in (0 : ℝ)..1, primeExpSum N α ^ 3 * expTwoPiI (-(N * α)) := by
  simp only [primeExpSum_def, integral_sum_mul_expTwoPiI_pow_three_mul,
    threePrimeWeight_eq_sum_filter, Complex.ofReal_sum, Complex.ofReal_mul]

/-- `r(6) = (log 2)³`: the only triple of prime powers with sum `6` is `(2, 2, 2)`. -/
theorem threePrimeWeight_six : threePrimeWeight 6 = Real.log 2 ^ 3 := by
  simp [threePrimeWeight_def, sum_Icc_succ_top,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  ring

/-- `r(7) = 3 (log 2)² log 3`: the triples of prime powers with sum `7` are the three orders of
`(2, 2, 3)`. -/
theorem threePrimeWeight_seven : threePrimeWeight 7 = 3 * Real.log 2 ^ 2 * Real.log 3 := by
  simp [threePrimeWeight_def, sum_Icc_succ_top,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
  ring

/-! ### The count of triples of primes -/

/-- `R(N)` is the number of ordered triples of primes with sum `N`. -/
theorem threePrimeCount_eq_card (N : ℕ) :
    threePrimeCount N =
      #{x ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
        x.1.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime ∧ x.1 + x.2.1 + x.2.2 = N} := by
  rw [threePrimeCount_def]
  refine card_nbij' (fun x ↦ (x.1, x.2, N - x.1 - x.2)) (fun x ↦ (x.1, x.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at h ⊢
    obtain ⟨-, ha, hb, hlt, hc⟩ := h
    have := ha.two_le
    have := hb.two_le
    exact ⟨⟨by omega, by omega, by omega⟩, ha, hb, hc, by omega⟩
  · rintro ⟨a, b, c⟩ h
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at h ⊢
    obtain ⟨-, ha, hb, hc, rfl⟩ := h
    have := ha.two_le
    have := hb.two_le
    have := hc.two_le
    exact ⟨⟨by omega, by omega⟩, ha, hb, by omega, by rwa [show a + b + c - a - b = c by omega]⟩
  · rintro ⟨a, b⟩ -
    rfl
  · rintro ⟨a, b, c⟩ h
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at h
    obtain ⟨-, -, -, -, rfl⟩ := h
    simp only [Prod.mk.injEq, true_and]
    omega

/-- `R(N) > 0` exactly when `N` is a sum of three primes. -/
theorem threePrimeCount_pos_iff {N : ℕ} :
    0 < threePrimeCount N ↔
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N := by
  rw [threePrimeCount_eq_card, card_pos]
  constructor
  · rintro ⟨⟨a, b, c⟩, h⟩
    exact ⟨a, b, c, (mem_filter.1 h).2⟩
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    have := ha.pos
    have := hb.pos
    have := hc.pos
    exact ⟨(a, b, c), mem_filter.2
      ⟨by simp only [mem_product, mem_Icc]; omega, ha, hb, hc, rfl⟩⟩

/-- `R(N) = 0` for `N < 6`: three primes have sum at least `6`. -/
theorem threePrimeCount_eq_zero_of_lt {N : ℕ} (hN : N < 6) : threePrimeCount N = 0 := by
  by_contra h
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := threePrimeCount_pos_iff.1 (Nat.pos_of_ne_zero h)
  have := ha.two_le
  have := hb.two_le
  have := hc.two_le
  omega

/-- `R(6) = 1`: the only triple is `(2, 2, 2)`. -/
theorem threePrimeCount_six : threePrimeCount 6 = 1 := by
  decide

/-- `R(7) = 3`: the three orders of `(2, 2, 3)`. -/
theorem threePrimeCount_seven : threePrimeCount 7 = 3 := by
  decide

/-- `R(9) = 4`: the three orders of `(2, 2, 5)`, and `(3, 3, 3)`. The count is of ordered
triples. -/
theorem threePrimeCount_nine : threePrimeCount 9 = 4 := by
  decide

end TauCeti
