/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CircleMethod.PrimeExpSum

/-!
# Representations as a sum of three primes and their integral representation

The circle method counts representations `N = p₁ + p₂ + p₃` through two quantities.

* `TauCeti.threePrimeWeight N = r(N)`, the sum of `Λ(n₁) Λ(n₂) Λ(n₃)` over the ordered triples
  of positive integers with `n₁ + n₂ + n₃ = N`, with `Λ` the von Mangoldt function. In terms of
  two free summands it is `∑_{n₁ + n₂ < N} Λ(n₁) Λ(n₂) Λ(N - n₁ - n₂)`
  (`TauCeti.threePrimeWeight_eq_sum_sum`).
* `TauCeti.threePrimeCount N = R(N)`, the number of ordered triples of primes with sum `N`
  (`TauCeti.threePrimeCount_eq_ncard`). In terms of two free summands it is the number of pairs
  of primes `(p₁, p₂)` with `p₁ + p₂ < N` and `N - p₁ - p₂` prime
  (`TauCeti.threePrimeCount_eq_card_pairs`). It is positive exactly when `N` is a sum of three
  primes (`TauCeti.threePrimeCount_pos_iff`).

Both vanish for `N ≤ 5`, since three integers that are at least `2` sum to at least `6`.

The main result is the **integral representation** `TauCeti.threePrimeWeight_eq_integral`:
`r(N) = ∫₀¹ S(α)³ e(-Nα) dα`, where `S(α) = ∑_{n=1}^N Λ(n) e(nα)` is
`TauCeti.primeExpSum N α`. It follows from orthogonality of the additive characters on `ℝ / ℤ`.
Splitting this integral into major and minor arcs is the circle method's proof of the
asymptotic formula for `r(N)`, from which Vinogradov's theorem follows by passing from `r(N)` to
`R(N)`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapter 26.
* R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  1997, Chapter 3.
-/

public section

noncomputable section

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti

/-! ### The weighted count `r(N)` -/

/-- The weighted number of representations of `N` as a sum of three prime powers,
`r(N) = ∑_{n₁ + n₂ + n₃ = N} Λ(n₁) Λ(n₂) Λ(n₃)`, the sum over the ordered triples of positive
integers with sum `N`. -/
def threePrimeWeight (N : ℕ) : ℝ :=
  ∑ x ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N with x.1 + x.2.1 + x.2.2 = N, Λ x.1 * Λ x.2.1 * Λ x.2.2

theorem threePrimeWeight_def (N : ℕ) :
    threePrimeWeight N = ∑ x ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N with x.1 + x.2.1 + x.2.2 = N,
      Λ x.1 * Λ x.2.1 * Λ x.2.2 := (rfl)

/-- `r(N)` with the third summand eliminated:
`r(N) = ∑_{n₁, n₂ ≥ 1, n₁ + n₂ < N} Λ(n₁) Λ(n₂) Λ(N - n₁ - n₂)`. -/
theorem threePrimeWeight_eq_sum_sum (N : ℕ) :
    threePrimeWeight N = ∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
      if n₁ + n₂ < N then Λ n₁ * Λ n₂ * Λ (N - n₁ - n₂) else 0 := by
  rw [threePrimeWeight_def, sum_filter, sum_product]
  refine sum_congr rfl fun n₁ _ ↦ ?_
  rw [sum_product]
  refine sum_congr rfl fun n₂ _ ↦ ?_
  -- The only admissible third summand is `n₃ = N - n₁ - n₂`, which is positive exactly when
  -- `n₁ + n₂ < N`.
  have hcond (n₃ : ℕ) : n₁ + n₂ + n₃ = N ↔ n₃ = N - n₁ - n₂ ∧ n₁ + n₂ ≤ N := by omega
  simp_rw [hcond, ite_and, sum_ite_eq', mem_Icc]
  split_ifs <;> first | rfl | omega

/-- `r(N)` is nonnegative, since `Λ` is. -/
theorem threePrimeWeight_nonneg (N : ℕ) : 0 ≤ threePrimeWeight N :=
  sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    ArithmeticFunction.vonMangoldt_nonneg) ArithmeticFunction.vonMangoldt_nonneg

/-- `r(N)` is the sum over any set `s` of admissible triples that contains every admissible
triple whose summands are all at least `2`: the other triples have a summand `1`. -/
private theorem threePrimeWeight_eq_sum_of_subset {N : ℕ} (s : Finset (ℕ × ℕ × ℕ))
    (hs : s ⊆ {x ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N | x.1 + x.2.1 + x.2.2 = N})
    (h : ∀ x : ℕ × ℕ × ℕ, x.1 + x.2.1 + x.2.2 = N → 2 ≤ x.1 → 2 ≤ x.2.1 → 2 ≤ x.2.2 → x ∈ s) :
    threePrimeWeight N = ∑ x ∈ s, Λ x.1 * Λ x.2.1 * Λ x.2.2 := by
  refine (sum_subset hs fun x hx hxs ↦ ?_).symm
  simp only [mem_filter, mem_product, mem_Icc] at hx
  obtain ⟨⟨⟨h₁, -⟩, ⟨h₂, -⟩, ⟨h₃, -⟩⟩, hsum⟩ := hx
  have : x.1 = 1 ∨ x.2.1 = 1 ∨ x.2.2 = 1 := by
    by_contra! hne
    exact hxs (h x hsum (by omega) (by omega) (by omega))
  rcases this with h | h | h <;> simp [h]

/-- `r(N) = 0` for `N ≤ 5`: three summands that are at least `2` sum to at least `6`, so one of
the summands is `1`, and `Λ(1) = 0`. -/
theorem threePrimeWeight_eq_zero_of_le_five {N : ℕ} (hN : N ≤ 5) : threePrimeWeight N = 0 := by
  rw [threePrimeWeight_eq_sum_of_subset ∅ (empty_subset _) fun _ _ _ _ _ ↦ by omega, sum_empty]

/-- **The integral representation** of the weighted count:
`r(N) = ∫₀¹ S(α)³ e(-Nα) dα`, where `S(α) = ∑_{n=1}^N Λ(n) e(nα)`. -/
theorem threePrimeWeight_eq_integral (N : ℕ) :
    (threePrimeWeight N : ℂ) =
      ∫ α in (0 : ℝ)..1, primeExpSum N α ^ 3 * expTwoPiI (-(N * α)) := by
  rw [threePrimeWeight_def]
  push_cast
  simp_rw [primeExpSum_def]
  exact (integral_sum_mul_expTwoPiI_pow_three_mul (Icc 1 N) (fun n ↦ (Λ n : ℂ)) N).symm

/-! ### The number `R(N)` of representations as a sum of three primes -/

/-- The number `R(N)` of ordered triples `(p₁, p₂, p₃)` of primes with `p₁ + p₂ + p₃ = N`. -/
def threePrimeCount (N : ℕ) : ℕ :=
  #{x ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
    x.1.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime ∧ x.1 + x.2.1 + x.2.2 = N}

theorem threePrimeCount_def (N : ℕ) :
    threePrimeCount N = #{x ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
      x.1.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime ∧ x.1 + x.2.1 + x.2.2 = N} := (rfl)

/-- The cutoff `p ≤ N` in the definition of `R(N)` is automatic: a triple of primes with sum `N`
has every entry in `[1, N]`. -/
private theorem mem_threePrimeCount_finset {N : ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ ({x ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N |
      x.1.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime ∧ x.1 + x.2.1 + x.2.2 = N} : Finset _) ↔
      x.1.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime ∧ x.1 + x.2.1 + x.2.2 = N := by
  simp only [mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
  rintro ⟨h₁, h₂, h₃, hsum⟩
  have := h₁.one_le
  have := h₂.one_le
  have := h₃.one_le
  omega

/-- `R(N)` is the number of ordered triples of primes with sum `N`, without the cutoff
`p ≤ N` of the definition. -/
theorem threePrimeCount_eq_ncard (N : ℕ) :
    threePrimeCount N = {x : ℕ × ℕ × ℕ |
      x.1.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime ∧ x.1 + x.2.1 + x.2.2 = N}.ncard := by
  rw [threePrimeCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext x
  exact mem_threePrimeCount_finset

/-- `R(N)` with the third prime eliminated: the number of pairs of primes `(p₁, p₂)` with
`p₁ + p₂ < N` and `N - p₁ - p₂` prime. -/
theorem threePrimeCount_eq_card_pairs (N : ℕ) :
    threePrimeCount N = #{x ∈ Icc 1 N ×ˢ Icc 1 N |
      x.1.Prime ∧ x.2.Prime ∧ x.1 + x.2 < N ∧ (N - x.1 - x.2).Prime} := by
  rw [threePrimeCount_def]
  refine card_nbij' (fun x ↦ (x.1, x.2.1)) (fun x ↦ (x.1, x.2, N - x.1 - x.2)) ?_ ?_ ?_ ?_
  · rintro x hx
    rw [mem_coe, mem_threePrimeCount_finset] at hx
    obtain ⟨h₁, h₂, h₃, hsum⟩ := hx
    have := h₁.one_le
    have := h₂.one_le
    have := h₃.one_le
    simp only [mem_coe, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, h₁, h₂, by omega, ?_⟩
    rwa [show N - x.1 - x.2.1 = x.2.2 by omega]
  · rintro x hx
    simp only [mem_coe, mem_filter] at hx
    rw [mem_coe, mem_threePrimeCount_finset]
    exact ⟨hx.2.1, hx.2.2.1, hx.2.2.2.2, by dsimp only; omega⟩
  · rintro x hx
    rw [mem_coe, mem_threePrimeCount_finset] at hx
    exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  · rintro x -
    rfl

/-- `R(N)` is positive exactly when `N` is a sum of three primes. -/
theorem threePrimeCount_pos_iff {N : ℕ} :
    0 < threePrimeCount N ↔
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N := by
  rw [threePrimeCount_def, card_pos]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2.1, x.2.2, mem_threePrimeCount_finset.1 hx⟩,
    fun ⟨p₁, p₂, p₃, h⟩ ↦ ⟨(p₁, p₂, p₃), mem_threePrimeCount_finset.2 h⟩⟩

/-- `R(N) = 0` for `N ≤ 5`: three primes sum to at least `6`. -/
theorem threePrimeCount_eq_zero_of_le_five {N : ℕ} (hN : N ≤ 5) : threePrimeCount N = 0 := by
  refine Nat.eq_zero_of_not_pos fun h ↦ ?_
  obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, hsum⟩ := threePrimeCount_pos_iff.1 h
  have := h₁.two_le
  have := h₂.two_le
  have := h₃.two_le
  omega

/-! ### Small values -/

/-- `r(6) = (log 2)³`, from the single triple `(2, 2, 2)`. -/
theorem threePrimeWeight_six : threePrimeWeight 6 = Real.log 2 ^ 3 := by
  rw [threePrimeWeight_eq_sum_of_subset {(2, 2, 2)} (by decide) fun x hx h₁ h₂ h₃ ↦ by
    simp only [mem_singleton, Prod.ext_iff]
    omega]
  simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  ring

/-- `r(7) = 3 (log 2)² log 3`, from the three orderings of `(2, 2, 3)`. -/
theorem threePrimeWeight_seven : threePrimeWeight 7 = 3 * Real.log 2 ^ 2 * Real.log 3 := by
  rw [threePrimeWeight_eq_sum_of_subset {(2, 2, 3), (2, 3, 2), (3, 2, 2)} (by decide)
    fun x hx h₁ h₂ h₃ ↦ by
      simp only [mem_insert, mem_singleton, Prod.ext_iff]
      omega]
  simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
  ring

/-- `R(6) = 1`, from `(2, 2, 2)`. -/
theorem threePrimeCount_six : threePrimeCount 6 = 1 := by
  rw [threePrimeCount_def]
  decide

/-- `R(7) = 3`, from the three orderings of `(2, 2, 3)`. -/
theorem threePrimeCount_seven : threePrimeCount 7 = 3 := by
  rw [threePrimeCount_def]
  decide

/-- `R(9) = 4`, from the three orderings of `(2, 2, 5)` and from `(3, 3, 3)`; unordered triples
would give `2`. -/
theorem threePrimeCount_nine : threePrimeCount 9 = 4 := by
  rw [threePrimeCount_def]
  decide

end TauCeti
