/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SelbergSieve.Combinatorial
public import TauCeti.NumberTheory.SieveDimension.Product
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Algebra.Order.BigOperators.Powerset
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Nat.Squarefree
import TauCeti.NumberTheory.ArithmeticFunction.Moebius

/-!
# Brun's fundamental estimate

For a Mathlib bounding sieve with sifting product `P`, density `ν`, approximate mass `X` and
remainder mass `∑_{d ∣ P, d < y} |R_d|` (`BoundingSieve.remainderMass`), Brun's coefficients
`λ⁺ = brunCoeff P y β 1` and `λ⁻ = brunCoeff P y β 0` give
`X · mainSum(λ⁻) - ∑_{d ∣ P, d < y} |R_d| ≤ S ≤ X · mainSum(λ⁺) + ∑_{d ∣ P, d < y} |R_d|`
(see `TauCeti/NumberTheory/SelbergSieve/Combinatorial.lean`). This file compares the main sums
`mainSum(λ±) = ∑_{d ∣ P} λ±(d) ν(d)` with the Euler product `V = ∏_{p ∣ P} (1 - ν(p))`, which
turns those bounds into Brun's fundamental estimate
`(1 - δ) V X - ∑_{d ∣ P, d < y} |R_d| ≤ S ≤ (1 + δ) V X + ∑_{d ∣ P, d < y} |R_d|`.

Here the density has Euler-product sieve dimension `κ > 0` with constant `K`
(`TauCeti.HasProductSieveDimension`), `β = 9κ + 1`, every prime of `P` is below `y ^ (1 / u)`
with `u ≥ β`, and `δ = exp(β - u) K ^ 10`. The estimate is useful when `u` is large: then `δ` is
small, and a sieve of level `y` determines the sifted sum up to a factor `1 ± δ` and the
remainders below `y`.

## Main results

* `TauCeti.sum_powerset_filter_not_isBrunAdmissible`: Brun's first-failure identity. The signed
  products over the sets of primes violating Brun's prefix conditions regroup by the set `T` of
  their largest primes up to and including the first violation; the smaller primes then contribute
  `∏_{p < min T} (1 - f(p))`.
* `BoundingSieve.prod_sub_mainSum_brunCoeff_eq`: the first-failure identity for a sieve, which
  writes `V - mainSum(λ_ε)` as a sum over the first failures `T` of
  `±ν(T) ∏_{p ∣ P, p < min T} (1 - ν(p))`.
* `BoundingSieve.mainSum_brunCoeff_zero_le_prod` and
  `BoundingSieve.prod_le_mainSum_brunCoeff_one`: `mainSum(λ⁻) ≤ V ≤ mainSum(λ⁺)`.
* `BoundingSieve.abs_mainSum_brunCoeff_sub_prod_le`: the dimension-controlled main terms,
  `|mainSum(λ_ε) - V| ≤ exp(β - u) K ^ 10 V`, with the corollaries
  `BoundingSieve.mainSum_brunCoeff_one_le` and `BoundingSieve.le_mainSum_brunCoeff_zero`.
* `BoundingSieve.siftedSum_le_one_add_mul_prod_mul_totalMass_add_remainderMass` and
  `BoundingSieve.one_sub_mul_prod_mul_totalMass_sub_remainderMass_le_siftedSum`: Brun's
  fundamental estimate, for `0 ≤ X`.

## Implementation notes

A first failure of parity `ε` is a set `T` of primes, listed as `p₁ > ⋯ > p_n`, that violates the
prefix conditions while `T` without its least element `p_n` satisfies them; then `n ≡ ε (mod 2)`.
The prefix conditions that still hold force `p_n ≥ z ^ ((1 - 1 / β) ^ n)` for `z = y ^ (1 / u)`,
and the violated one forces `n > u - β`. So the failures with `n` elements are `n`-element sets of
primes in `[z ^ ((1 - 1 / β) ^ n), z)`, whose total density is at most `(∑ ν(p)) ^ n / n!` with
`∑ ν(p) ≤ log K + n / 9` by the dimension hypothesis; Stirling's formula and a geometric series
give `δ`. This is the argument of Kedlaya, §12.4, for which the strict prime cutoffs and the
left-limit products `∏_{p < min T}` of the first-failure identity are used throughout.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, Chapter 12, Lemma 12.1 and Theorem 12.2.
  The lower main-term factor printed there as `1 + δ` is `1 - δ`.

An earlier formalization of this estimate, for a list form of Brun's prefix conditions, is in the
closed Tau Ceti pull request TauCetiProject/TauCeti#43126 by Moritz Firsching; the bound
`Finset.factorial_mul_sum_powersetCard_prod_le_sum_pow` used here is taken from it.
-/

public section

open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius

namespace TauCeti

variable {y β : ℝ} {ε : ZMod 2}

/-- Removing the least element `q` of `insert q S` leaves the elements that exceed some element. -/
private theorem filter_exists_lt_insert {q : ℕ} {S : Finset ℕ} (hq : ∀ p ∈ S, q < p) :
    {p ∈ insert q S | ∃ t ∈ insert q S, t < p} = S := by
  ext p
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨hp | hp, t, ht, htp⟩
    · subst hp
      rcases ht with rfl | ht
      · exact absurd htp (lt_irrefl _)
      · exact absurd (hq t ht) (not_lt.2 htp.le)
    · exact hp
  · exact fun hp ↦ ⟨Or.inr hp, q, Or.inl rfl, hq p hp⟩

open scoped Classical in
/-- The left side of the first-failure identity at a set `insert q S`, for `q` below every element
of `S`: it is `-f(q)` times the term at `S`, plus a term when `S` is a first failure's remainder. -/
private theorem ite_not_isBrunAdmissible_insert {f : ℕ → ℝ} {q : ℕ} {S : Finset ℕ}
    (hq : ∀ p ∈ S, q < p) :
    (if ¬IsBrunAdmissible y β ε (insert q S) then
        (-1) ^ #(insert q S) * ∏ p ∈ insert q S, f p else 0) =
      -f q * (if ¬IsBrunAdmissible y β ε S then (-1) ^ #S * ∏ p ∈ S, f p else 0) +
        if IsBrunAdmissible y β ε S ∧ ¬IsBrunAdmissible y β ε (insert q S) then
          -((-1) ^ #S * (f q * ∏ p ∈ S, f p)) else 0 := by
  have hqS : q ∉ S := fun h ↦ (hq q h).false
  rw [card_insert_of_notMem hqS, prod_insert hqS, pow_succ]
  have himp : IsBrunAdmissible y β ε (insert q S) → IsBrunAdmissible y β ε S :=
    fun h ↦ ((isBrunAdmissible_insert hq).1 h).1
  by_cases h : IsBrunAdmissible y β ε S
  · by_cases h' : IsBrunAdmissible y β ε (insert q S) <;> simp [h, h']
  · simp only [h, mt himp h, not_false_eq_true, ite_true, false_and, ite_false, add_zero]
    ring

open scoped Classical in
/-- The right side of the first-failure identity at a set `insert q S`, for `q` below every
element of `A ⊇ S`: no element of `insert q A` lies below `q`, so the product is empty. -/
private theorem ite_brunFailure_insert {f : ℕ → ℝ} {q : ℕ} {A S : Finset ℕ}
    (hq : ∀ p ∈ A, q < p) (hS : S ⊆ A) :
    (if ¬IsBrunAdmissible y β ε (insert q S) ∧
        IsBrunAdmissible y β ε {p ∈ insert q S | ∃ t ∈ insert q S, t < p} then
        (-1) ^ #(insert q S) * (∏ p ∈ insert q S, f p) *
          ∏ p ∈ insert q A with ∀ t ∈ insert q S, p < t, (1 - f p) else 0) =
      if IsBrunAdmissible y β ε S ∧ ¬IsBrunAdmissible y β ε (insert q S) then
        -((-1) ^ #S * (f q * ∏ p ∈ S, f p)) else 0 := by
  have hqS : ∀ p ∈ S, q < p := fun p hp ↦ hq p (hS hp)
  have hqS' : q ∉ S := fun h ↦ (hqS q h).false
  have hempty : {p ∈ insert q A | ∀ t ∈ insert q S, p < t} = ∅ := by
    refine filter_eq_empty_iff.2 fun p hp h ↦ ?_
    have hpq := h q (mem_insert_self q S)
    rcases mem_insert.1 hp with rfl | hp
    · exact lt_irrefl _ hpq
    · exact lt_asymm hpq (hq p hp)
  rw [filter_exists_lt_insert hqS, hempty, prod_empty, mul_one, card_insert_of_notMem hqS',
    prod_insert hqS', pow_succ]
  by_cases h : IsBrunAdmissible y β ε S <;>
    by_cases h' : IsBrunAdmissible y β ε (insert q S) <;> simp [h, h']

open scoped Classical in
/-- **Brun's first-failure identity.** For any weights `f`, the signed products
`(-1) ^ #S ∏_{p ∈ S} f(p)` over the subsets `S` of `A` that violate Brun's prefix conditions add
up to a sum over the first failures: the sets `T ⊆ A` that violate the conditions while `T`
without its least element (the elements of `T` exceeding some element of `T`) satisfies them.
Each `T` carries the factor `∏_{p ∈ A, p < min T} (1 - f(p))`. -/
theorem sum_powerset_filter_not_isBrunAdmissible (y β : ℝ) (ε : ZMod 2) (f : ℕ → ℝ)
    (A : Finset ℕ) :
    ∑ S ∈ A.powerset with ¬IsBrunAdmissible y β ε S, (-1) ^ #S * ∏ p ∈ S, f p =
      ∑ T ∈ A.powerset with ¬IsBrunAdmissible y β ε T ∧
          IsBrunAdmissible y β ε {p ∈ T | ∃ t ∈ T, t < p},
        (-1) ^ #T * (∏ p ∈ T, f p) * ∏ p ∈ A with ∀ t ∈ T, p < t, (1 - f p) := by
  classical
  induction A using Finset.induction_on_min with
  | empty => simp [filter_singleton]
  | insert q A hq ih =>
    have hqA : q ∉ A := fun h ↦ (hq q h).false
    rw [sum_filter, sum_filter] at ih ⊢
    rw [sum_powerset_insert hqA, sum_powerset_insert hqA]
    -- Split off the new least element `q`, using the identity for `A`.
    have hL : ∑ S ∈ A.powerset, (if ¬IsBrunAdmissible y β ε (insert q S) then
          (-1) ^ #(insert q S) * ∏ p ∈ insert q S, f p else 0) =
        -f q * ∑ S ∈ A.powerset, (if ¬IsBrunAdmissible y β ε S then
          (-1) ^ #S * ∏ p ∈ S, f p else 0) +
        ∑ S ∈ A.powerset, (if IsBrunAdmissible y β ε S ∧
          ¬IsBrunAdmissible y β ε (insert q S) then -((-1) ^ #S * (f q * ∏ p ∈ S, f p))
          else 0) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun S hS ↦
        ite_not_isBrunAdmissible_insert fun p hp ↦ hq p (mem_powerset.1 hS hp)
    -- On the right, `q` lies below every subset of `A`.
    have hR : ∑ T ∈ A.powerset, (if ¬IsBrunAdmissible y β ε T ∧
          IsBrunAdmissible y β ε {p ∈ T | ∃ t ∈ T, t < p} then
          (-1) ^ #T * (∏ p ∈ T, f p) * ∏ p ∈ insert q A with ∀ t ∈ T, p < t, (1 - f p) else 0) =
        (1 - f q) * ∑ T ∈ A.powerset, (if ¬IsBrunAdmissible y β ε T ∧
          IsBrunAdmissible y β ε {p ∈ T | ∃ t ∈ T, t < p} then
          (-1) ^ #T * (∏ p ∈ T, f p) * ∏ p ∈ A with ∀ t ∈ T, p < t, (1 - f p) else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun T hT ↦ ?_
      rw [filter_insert, ite_eq_left fun t ht ↦ hq t (mem_powerset.1 hT ht),
        prod_insert fun h ↦ hqA (mem_filter.1 h).1]
      split_ifs <;> ring
    rw [hL, hR, sum_congr rfl fun S hS ↦ ite_brunFailure_insert hq (mem_powerset.1 hS), ih]
    ring

/-- A first failure of parity `ε` has a number of elements congruent to `ε` modulo two: the
condition it violates is the one at its least element, which is imposed only in parity `ε`. -/
private theorem card_cast_eq_of_brunFailure {T : Finset ℕ}
    (h : ¬IsBrunAdmissible y β ε T ∧ IsBrunAdmissible y β ε {p ∈ T | ∃ t ∈ T, t < p}) :
    ((#T : ℕ) : ZMod 2) = ε := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact absurd (isBrunAdmissible_empty y β ε) h.1
  obtain ⟨q, S, hq, rfl⟩ := hne.exists_forall_lt_insert_eq
  rw [filter_exists_lt_insert hq, isBrunAdmissible_insert hq] at h
  rw [card_insert_of_notMem fun h ↦ (hq q h).false]
  by_contra hpar
  exact h.1 ⟨h.2, fun h' ↦ absurd h' hpar⟩

/-- The logarithm of the product `q ^ β * (q * ∏ S)` in a prefix condition. -/
private theorem log_rpow_mul_mul_prod {q : ℕ} {S : Finset ℕ} (hq : 0 < q) (hS : ∀ p ∈ S, 0 < p) :
    Real.log ((q : ℝ) ^ β * (q * ∏ p ∈ S, (p : ℝ))) =
      (β + 1) * Real.log q + ∑ p ∈ S, Real.log p := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hS' : ∀ p ∈ S, (p : ℝ) ≠ 0 := fun p hp ↦ (Nat.cast_pos.2 (hS p hp)).ne'
  rw [Real.log_mul (rpow_pos_of_pos hq' β).ne' (mul_ne_zero hq'.ne' (prod_ne_zero_iff.2 hS')),
    Real.log_mul hq'.ne' (prod_ne_zero_iff.2 hS'), Real.log_rpow hq', Real.log_prod hS']
  ring

/-- The arithmetic of two consecutive primes: if `(β + 1) L₂ < R`, `L₁ ≤ L₂` and `0 ≤ X ≤ R`
with `1 < β`, then `(1 - 1 / β) ^ 2 X ≤ R - (L₁ + L₂)`, as
`(1 - 1 / β) ^ 2 ≤ (β - 1) / (β + 1)`. -/
private theorem one_sub_one_div_sq_mul_le {X R L₁ L₂ : ℝ} (hβ : 1 < β) (hR : (β + 1) * L₂ < R)
    (hL : L₁ ≤ L₂) (hX0 : 0 ≤ X) (hXR : X ≤ R) :
    (1 - 1 / β) ^ 2 * X ≤ R - (L₁ + L₂) := by
  have hβ0 : 0 < β := by linarith
  have hc2 : (1 - 1 / β) ^ 2 * (β + 1) ≤ β - 1 := by
    have : (1 - 1 / β) ^ 2 * (β + 1) = (β - 1) * (1 - 1 / β ^ 2) := by field_simp; ring
    rw [this]
    nlinarith [one_div_pos.2 (pow_pos hβ0 2)]
  have key : (1 - 1 / β) ^ 2 * X * (β + 1) ≤ (R - (L₁ + L₂)) * (β + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hc2 hX0,
      mul_le_mul_of_nonneg_left hXR (sq_nonneg (1 - 1 / β))]
  exact le_of_mul_le_mul_right key (by linarith)

/-- From `(1 - 1 / β) ^ k β ℓ ≤ (β + 1) L` with `1 < β` and `0 ≤ ℓ`, deduce
`(1 - 1 / β) ^ (k + 1) ℓ ≤ L`, as `(1 - 1 / β) (β + 1) ≤ β`. -/
private theorem one_sub_one_div_pow_succ_mul_le {k : ℕ} {ℓ L : ℝ} (hβ : 1 < β) (hℓ : 0 ≤ ℓ)
    (h : (1 - 1 / β) ^ k * β * ℓ ≤ (β + 1) * L) : (1 - 1 / β) ^ (k + 1) * ℓ ≤ L := by
  have hβ0 : 0 < β := by linarith
  have hc0 : 0 ≤ 1 - 1 / β := by
    rw [sub_nonneg, div_le_one hβ0]
    exact hβ.le
  have h2 : (1 - 1 / β) * (β + 1) ≤ β := by
    have : (1 - 1 / β) * (β + 1) = β - 1 / β := by field_simp; ring
    rw [this]
    linarith [one_div_pos.2 hβ0]
  have hY : 0 ≤ (1 - 1 / β) ^ k * ℓ := by positivity
  have : (1 - 1 / β) ^ (k + 1) * ℓ * (β + 1) ≤ L * (β + 1) := by
    calc (1 - 1 / β) ^ (k + 1) * ℓ * (β + 1)
        = ((1 - 1 / β) * (β + 1)) * ((1 - 1 / β) ^ k * ℓ) := by ring
      _ ≤ β * ((1 - 1 / β) ^ k * ℓ) := mul_le_mul_of_nonneg_right h2 hY
      _ ≤ L * (β + 1) := by linarith [h]
  exact le_of_mul_le_mul_right this (by linarith)

/-- **The level left by an admissible set.** Let `0 ≤ ℓ`, `1 < β ≤ u` and `log y = u ℓ`. If a
set `S` of positive integers below `exp ℓ` satisfies the prefix conditions of parity `ε`, and the
next position `#S + 1` has parity `ε`, then `log y - ∑_{p ∈ S} log p ≥ (1 - 1 / β) ^ #S β ℓ`. Two
consecutive primes cost at most `2 / (β + 1)` of the remaining logarithmic level, by the condition
at the larger one. -/
private theorem pow_mul_le_log_sub_sum_log {u ℓ : ℝ} (hβ : 1 < β) (hu : β ≤ u) (hℓ : 0 ≤ ℓ)
    (hy : Real.log y = u * ℓ) (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p ∧ Real.log p < ℓ)
    (hadm : IsBrunAdmissible y β ε S) (hpar : ((#S + 1 : ℕ) : ZMod 2) = ε) :
    (1 - 1 / β) ^ #S * β * ℓ ≤ Real.log y - ∑ p ∈ S, Real.log p := by
  have hβ0 : 0 < β := by linarith
  have hcβ : (1 - 1 / β) * β = β - 1 := by field_simp
  have hc0 : 0 ≤ 1 - 1 / β := by
    rw [sub_nonneg, div_le_one hβ0]
    exact hβ.le
  induction S using Finset.strongInduction with | H S ih => ?_
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, pow_zero, one_mul, sum_empty, sub_zero, hy]
    exact mul_le_mul_of_nonneg_right hu hℓ
  obtain ⟨q₁, S', hq₁, rfl⟩ := hne.exists_forall_lt_insert_eq
  have hq₁S' : q₁ ∉ S' := fun h ↦ (hq₁ q₁ h).false
  rcases S'.eq_empty_or_nonempty with rfl | hne'
  · -- One prime costs at most `ℓ`.
    have h₁ := (hS q₁ (mem_insert_self _ _)).2
    simp only [insert_empty_eq, card_singleton, pow_one, sum_singleton, hy]
    nlinarith
  obtain ⟨q₂, S'', hq₂, rfl⟩ := hne'.exists_forall_lt_insert_eq
  have hq₂S'' : q₂ ∉ S'' := fun h ↦ (hq₂ q₂ h).false
  have hq₁q₂ : q₁ < q₂ := hq₁ q₂ (mem_insert_self _ _)
  obtain ⟨hadm', -⟩ := (isBrunAdmissible_insert hq₁).1 hadm
  obtain ⟨hadm'', hcond⟩ := (isBrunAdmissible_insert hq₂).1 hadm'
  rw [card_insert_of_notMem hq₁S', card_insert_of_notMem hq₂S''] at hpar ⊢
  have hpar'' : ((#S'' + 1 : ℕ) : ZMod 2) = ε := by
    rw [← hpar]
    push_cast
    rw [show ((#S'' : ZMod 2) + 1 + 1 + 1) = (#S'' : ZMod 2) + 1 + 2 by ring]
    simp [show (2 : ZMod 2) = 0 from rfl]
  have hS'' : ∀ p ∈ S'', 0 < p ∧ Real.log p < ℓ :=
    fun p hp ↦ hS p (mem_insert_of_mem (mem_insert_of_mem hp))
  have hIH := ih S'' (by
    refine (ssubset_insert hq₂S'').trans (ssubset_insert hq₁S')) hS'' hadm'' hpar''
  have hq₁0 := (hS q₁ (mem_insert_self _ _)).1
  have hq₂0 := (hS q₂ (mem_insert_of_mem (mem_insert_self _ _))).1
  -- The condition at `q₂`, in logarithms: `(β + 1) log q₂ + ∑_{S''} log p < log y`.
  have hprod0 : 0 < (q₂ : ℝ) ^ β * (q₂ * ∏ p ∈ S'', (p : ℝ)) := by
    have := Nat.cast_pos (α := ℝ) |>.2 hq₂0
    exact mul_pos (rpow_pos_of_pos this β)
      (mul_pos this (prod_pos fun p hp ↦ Nat.cast_pos.2 (hS'' p hp).1))
  have hcond' := Real.log_lt_log hprod0 (hcond hpar'')
  rw [log_rpow_mul_mul_prod hq₂0 fun p hp ↦ (hS'' p hp).1] at hcond'
  have hlog₁₂ : Real.log q₁ ≤ Real.log q₂ :=
    Real.log_le_log (Nat.cast_pos.2 hq₁0) (Nat.cast_le.2 hq₁q₂.le)
  rw [sum_insert hq₁S', sum_insert hq₂S'', ← sub_sub]
  have h := one_sub_one_div_sq_mul_le hβ (by linarith) hlog₁₂ (by positivity) hIH
  calc (1 - 1 / β) ^ (#S'' + 1 + 1) * β * ℓ = (1 - 1 / β) ^ 2 * ((1 - 1 / β) ^ #S'' * β * ℓ) := by
        ring
    _ ≤ _ := h.trans_eq (by ring)

/-- **The location of a first failure.** Let `1 < y`, `1 < β ≤ u` and `ℓ = log y / u`. A first
failure `T` of parity `ε` made of positive integers below `exp ℓ` has more than `u - β` elements,
and each of its elements `t` satisfies `(1 - 1 / β) ^ #T ℓ ≤ log t`. -/
private theorem brunFailure_bounds {u : ℝ} (hy : 1 < y) (hβ : 1 < β) (hu : β ≤ u)
    {T : Finset ℕ} (hT : ∀ p ∈ T, 0 < p ∧ Real.log p < Real.log y / u)
    (h : ¬IsBrunAdmissible y β ε T ∧ IsBrunAdmissible y β ε {p ∈ T | ∃ t ∈ T, t < p}) :
    u < #T + β ∧ ∀ t ∈ T, (1 - 1 / β) ^ #T * (Real.log y / u) ≤ Real.log t := by
  have hu0 : 0 < u := by linarith
  set ℓ := Real.log y / u
  have hℓ : 0 < ℓ := div_pos (Real.log_pos hy) hu0
  have hyℓ : Real.log y = u * ℓ := by simp only [ℓ]; field_simp
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact absurd (isBrunAdmissible_empty y β ε) h.1
  obtain ⟨q, S, hq, rfl⟩ := hne.exists_forall_lt_insert_eq
  have hqS : q ∉ S := fun h ↦ (hq q h).false
  have hpar := card_cast_eq_of_brunFailure h
  rw [filter_exists_lt_insert hq] at h
  rw [card_insert_of_notMem hqS] at hpar ⊢
  have hfail : y ≤ (q : ℝ) ^ β * (q * ∏ p ∈ S, (p : ℝ)) := by
    by_contra hlt
    exact h.1 ((isBrunAdmissible_insert hq).2 ⟨h.2, fun _ ↦ not_le.1 hlt⟩)
  have hq0 := (hT q (mem_insert_self q S)).1
  have hSpos : ∀ p ∈ S, 0 < p ∧ Real.log p < ℓ := fun p hp ↦ hT p (mem_insert_of_mem hp)
  -- In logarithms: `u ℓ ≤ (β + 1) log q + ∑_{S} log p`.
  have hlog := Real.log_le_log (by linarith) hfail
  rw [log_rpow_mul_mul_prod hq0 fun p hp ↦ (hSpos p hp).1, hyℓ] at hlog
  have hlogq := (hT q (mem_insert_self q S)).2
  refine ⟨?_, fun t ht ↦ ?_⟩
  · -- Each logarithm is below `ℓ`.
    have hsum : ∑ p ∈ S, Real.log p ≤ #S * ℓ := by
      simpa using sum_le_sum fun p hp ↦ (hSpos p hp).2.le
    have : u * ℓ < (#S + 1 + β) * ℓ := by nlinarith
    push_cast
    nlinarith
  · have hIH := pow_mul_le_log_sub_sum_log hβ hu hℓ.le hyℓ S hSpos h.2 hpar
    have hqt : Real.log q ≤ Real.log t := by
      rcases mem_insert.1 ht with rfl | ht
      · exact le_rfl
      · exact Real.log_le_log (Nat.cast_pos.2 hq0) (Nat.cast_le.2 (hq t ht).le)
    -- `(β + 1) log q ≥ log y - ∑_{S} log p ≥ (1 - 1 / β) ^ #S β ℓ`.
    have h1 : (1 - 1 / β) ^ #S * β * ℓ ≤ (β + 1) * Real.log q := by rw [hyℓ] at hIH; linarith
    exact (one_sub_one_div_pow_succ_mul_le hβ hℓ.le h1).trans hqt

end TauCeti

namespace BoundingSieve

open TauCeti

open scoped Classical in
/-- **The first-failure identity for a sieve.** The Euler product `V = ∏_{p ∣ P} (1 - ν(p))`
minus the main sum of Brun's coefficients `λ_ε` is the sum, over the first failures `T` of parity
`ε` among the sets of primes of `P`, of `(-1) ^ #T ν(T) ∏_{p ∣ P, p < min T} (1 - ν(p))`. -/
theorem prod_sub_mainSum_brunCoeff_eq (s : BoundingSieve) (y β : ℝ) (ε : ZMod 2) :
    ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p) - s.mainSum (brunCoeff s.prodPrimes y β ε) =
      ∑ T ∈ s.prodPrimes.primeFactors.powerset with ¬IsBrunAdmissible y β ε T ∧
          IsBrunAdmissible y β ε {p ∈ T | ∃ t ∈ T, t < p},
        (-1) ^ #T * (∏ p ∈ T, s.nu p) *
          ∏ p ∈ s.prodPrimes.primeFactors with ∀ t ∈ T, p < t, (1 - s.nu p) := by
  classical
  rw [← sum_powerset_filter_not_isBrunAdmissible, s.nu_mult.prodPrimeFactors_one_sub _
    s.prodPrimes_ne_zero, mainSum, ← sum_sub_distrib]
  -- On a divisor `d`, `μ(d) ν(d) - λ_ε(d) ν(d)` is `μ(d) ν(d)` if `d` fails the conditions.
  have hterm : ∀ d ∈ s.prodPrimes.divisors, (μ d : ℝ) * s.nu d -
      brunCoeff s.prodPrimes y β ε d * s.nu d =
      if ¬IsBrunAdmissible y β ε d.primeFactors then (μ d : ℝ) * s.nu d else 0 := by
    intro d hd
    by_cases h : IsBrunAdmissible y β ε d.primeFactors
    · rw [brunCoeff_eq_moebius hd h, ite_eq_right (not_not.2 h), sub_self]
    · rw [brunCoeff_eq_zero_of_not_isBrunAdmissible h, ite_eq_left h]
      ring
  rw [sum_congr rfl hterm]
  have hprime : ∀ p ∈ s.prodPrimes.primeFactors, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors hp
  have hP := Nat.prod_primeFactors_of_squarefree s.prodPrimes_squarefree
  have h := Nat.sum_divisors_prod_eq_sum_powerset_primeFactors hprime fun d T ↦
    if ¬IsBrunAdmissible y β ε T then (μ d : ℝ) * s.nu d else 0
  rw [hP] at h
  rw [h, sum_filter]
  refine sum_congr rfl fun T hT ↦ ?_
  have hTp : ∀ p ∈ T, p.Prime := fun p hp ↦ hprime p (mem_powerset.1 hT hp)
  by_cases hA : IsBrunAdmissible y β ε T
  · simp [hA]
  · simp only [hA, not_false_eq_true, ite_true]
    rw [moebius_eq_neg_one_pow_card_primeFactors (Nat.squarefree_prod_of_prime hTp),
      Nat.primeFactors_prod hTp, s.nu_mult.map_prod_of_prime T hTp]
    push_cast
    ring

/-- The densities and the factors `1 - ν(p)` at the primes of the sifting product are positive. -/
private theorem nu_mem_Ioo (s : BoundingSieve) {p : ℕ} (hp : p ∈ s.prodPrimes.primeFactors) :
    0 < s.nu p ∧ s.nu p < 1 :=
  ⟨s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_primeFactors hp),
    s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩

/-- The terms of the first-failure identity, without their sign, are nonnegative. -/
private theorem prod_nu_mul_prod_nonneg (s : BoundingSieve) {T : Finset ℕ}
    (hT : T ⊆ s.prodPrimes.primeFactors) :
    0 ≤ (∏ p ∈ T, s.nu p) * ∏ p ∈ s.prodPrimes.primeFactors with ∀ t ∈ T, p < t, (1 - s.nu p) :=
  mul_nonneg (prod_nonneg fun _ hp ↦ (s.nu_mem_Ioo (hT hp)).1.le)
    (prod_nonneg fun _ hp ↦ sub_nonneg.2 (s.nu_mem_Ioo (mem_filter.1 hp).1).2.le)

/-- The main sum of Brun's lower coefficients is at most the Euler product: the first failures of
parity `0` have an even number of elements. -/
theorem mainSum_brunCoeff_zero_le_prod (s : BoundingSieve) (y β : ℝ) :
    s.mainSum (brunCoeff s.prodPrimes y β 0) ≤ ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p) := by
  classical
  rw [← sub_nonneg, prod_sub_mainSum_brunCoeff_eq]
  refine sum_nonneg fun T hT ↦ ?_
  obtain ⟨hT, hfail⟩ := mem_filter.1 hT
  have heven : Even #T := ZMod.natCast_eq_zero_iff_even.1 (card_cast_eq_of_brunFailure hfail)
  rw [heven.neg_one_pow, one_mul]
  exact s.prod_nu_mul_prod_nonneg (mem_powerset.1 hT)

/-- The Euler product is at most the main sum of Brun's upper coefficients: the first failures of
parity `1` have an odd number of elements. -/
theorem prod_le_mainSum_brunCoeff_one (s : BoundingSieve) (y β : ℝ) :
    ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p) ≤ s.mainSum (brunCoeff s.prodPrimes y β 1) := by
  classical
  rw [← sub_nonpos, prod_sub_mainSum_brunCoeff_eq]
  refine sum_nonpos fun T hT ↦ ?_
  obtain ⟨hT, hfail⟩ := mem_filter.1 hT
  have hodd : Odd #T := ZMod.natCast_eq_one_iff_odd.1 (card_cast_eq_of_brunFailure hfail)
  rw [hodd.neg_one_pow, neg_one_mul, neg_mul, neg_nonpos]
  exact s.prod_nu_mul_prod_nonneg (mem_powerset.1 hT)

/-- A factor `∏_{p ∈ A, p < min T} (1 - ν(p))` is at most `V ∏_{p ∈ B} (1 - ν(p))⁻¹` when every
prime of `A` at least an element of `T` lies in `B`. -/
private theorem prod_filter_forall_lt_le (s : BoundingSieve) {B T : Finset ℕ}
    (hB : B ⊆ s.prodPrimes.primeFactors)
    (hTB : ∀ p ∈ s.prodPrimes.primeFactors, (∃ t ∈ T, t ≤ p) → p ∈ B) :
    ∏ p ∈ s.prodPrimes.primeFactors with ∀ t ∈ T, p < t, (1 - s.nu p) ≤
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) * ∏ p ∈ B, (1 - s.nu p)⁻¹ := by
  classical
  set A := s.prodPrimes.primeFactors
  have hpos : ∀ p ∈ A, 0 < 1 - s.nu p := fun p hp ↦ sub_pos.2 (s.nu_mem_Ioo hp).2
  set C := A.filter fun p ↦ ¬∀ t ∈ T, p < t
  have hCB : C ⊆ B := fun p hp ↦ by
    obtain ⟨hpA, hp⟩ := mem_filter.1 hp
    push Not at hp
    exact hTB p hpA hp
  have hsplit := prod_filter_mul_prod_filter_not A (fun p ↦ ∀ t ∈ T, p < t) (fun p ↦ 1 - s.nu p)
  have hC0 : 0 < ∏ p ∈ C, (1 - s.nu p) := prod_pos fun p hp ↦ hpos p (mem_filter.1 hp).1
  have hCB' : ∏ p ∈ C, (1 - s.nu p)⁻¹ ≤ ∏ p ∈ B, (1 - s.nu p)⁻¹ :=
    prod_le_prod_of_subset_of_one_le₀ hCB (fun p hp ↦ (inv_pos.2 (hpos p (hB (hCB hp)))).le)
      fun p hp _ ↦ one_le_inv₀ (hpos p (hB hp)) |>.2 (sub_le_self _ (s.nu_mem_Ioo (hB hp)).1.le)
  have hA0 : 0 ≤ ∏ p ∈ A, (1 - s.nu p) := prod_nonneg fun p hp ↦ (hpos p hp).le
  calc ∏ p ∈ A with ∀ t ∈ T, p < t, (1 - s.nu p)
      = (∏ p ∈ A, (1 - s.nu p)) * ∏ p ∈ C, (1 - s.nu p)⁻¹ := by
        rw [← hsplit, prod_inv_distrib, mul_assoc, mul_inv_cancel₀ hC0.ne', mul_one]
    _ ≤ (∏ p ∈ A, (1 - s.nu p)) * ∏ p ∈ B, (1 - s.nu p)⁻¹ := mul_le_mul_of_nonneg_left hCB' hA0

end BoundingSieve

namespace TauCeti

/-- `exp (10 / 9) / 9 ≤ exp (-1)`, that is `exp (19 / 9) ≤ 9`. -/
private theorem exp_ten_div_nine_div_nine_le : Real.exp (10 / 9) / 9 ≤ Real.exp (-1) := by
  have h19 : Real.exp (19 / 9) ≤ 9 := by
    have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : Real.exp (19 / 9) ^ 9 = Real.exp 1 ^ 19 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      norm_num
    have h3 : Real.exp 1 ^ 19 < 9 ^ 9 :=
      (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    exact ((pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).1
      (h2 ▸ h3)).le
  have : Real.exp (10 / 9) = Real.exp (19 / 9) * Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  rw [this, div_le_iff₀ (by norm_num)]
  nlinarith [Real.exp_pos (-1)]

/-- The geometric tail `∑_{n > t} a ^ n` with `0 ≤ a ≤ exp (-1)` and `0 ≤ t` is at most
`2 exp (-t)`. -/
private theorem sum_range_ite_lt_pow_le {a t : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.exp (-1))
    (ht : 0 ≤ t) (N : ℕ) :
    ∑ n ∈ range N, (if t < n then a ^ n else 0) ≤ 2 * Real.exp (-t) := by
  have hhalf : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos 1) two_pos]
    linarith [Real.add_one_le_exp 1]
  set n₀ := ⌊t⌋₊ + 1
  have hIco : (range N).filter (fun n : ℕ ↦ t < n) = Ico n₀ N := by
    ext n
    simp only [mem_filter, mem_range, mem_Ico, n₀, ← Nat.floor_lt ht]
    omega
  rw [← sum_filter, hIco]
  have ha1 : a < 1 := by linarith
  calc ∑ n ∈ Ico n₀ N, a ^ n ≤ a ^ n₀ / (1 - a) := geom_sum_Ico_le_of_lt_one ha0 ha1
    _ ≤ 2 * a ^ n₀ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg ha0 n₀]
    _ ≤ 2 * Real.exp (-1) ^ n₀ := by gcongr
    _ = 2 * Real.exp (-n₀) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ 2 * Real.exp (-t) := by
        gcongr
        simpa [n₀] using (Nat.lt_floor_add_one t).le

/-- The numerical bound for the first failures with `n ≥ 1` elements: if `1 ≤ D ≤ K exp(n / 9)`
and `0 ≤ L ≤ log D`, then `D L ^ n / n! ≤ (K ^ 10 / 2) (exp (10 / 9) / 9) ^ n`. -/
private theorem mul_pow_div_factorial_le {K D L : ℝ} {n : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hD1 : 1 ≤ D) (hD : D ≤ K * Real.exp (n / 9)) (hL0 : 0 ≤ L) (hL : L ≤ Real.log D) :
    D * (L ^ n / n.factorial) ≤ K ^ 10 / 2 * (Real.exp (10 / 9) / 9) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hK0 : 0 < K := by linarith
  -- `L ≤ log K + n / 9 ≤ (n / 9) exp (9 log K / n)`.
  have hL' : L ≤ n / 9 * Real.exp (9 * Real.log K / n) := by
    have h1 : L ≤ Real.log K + n / 9 := by
      refine hL.trans ((Real.log_le_log (by linarith) hD).trans_eq ?_)
      simp only [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp]
    calc L ≤ Real.log K + n / 9 := h1
      _ = n / 9 * (9 * Real.log K / n + 1) := by field_simp
      _ ≤ n / 9 * Real.exp (9 * Real.log K / n) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  have hLn : L ^ n ≤ (n / 9) ^ n * K ^ 9 := by
    calc L ^ n ≤ (n / 9 * Real.exp (9 * Real.log K / n)) ^ n := by gcongr
      _ = (n / 9) ^ n * K ^ 9 := by
        rw [mul_pow, ← Real.exp_natCast_mul, mul_div_cancel₀ _ hn0.ne', ← Real.log_rpow hK0,
          Real.exp_log (by positivity)]
        norm_cast
  -- `n! ≥ √(2 π n) (n / e) ^ n ≥ 2 (n / e) ^ n`.
  have hfac : 2 * (n / Real.exp 1) ^ n ≤ n.factorial := by
    refine le_trans ?_ (Stirling.le_factorial_stirling n)
    gcongr
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.two_le_pi]
  calc D * (L ^ n / n.factorial)
      ≤ (K * Real.exp (n / 9)) * ((n / 9) ^ n * K ^ 9 / (2 * (n / Real.exp 1) ^ n)) := by
        gcongr
    _ = K ^ 10 / 2 * (Real.exp (10 / 9) / 9) ^ n := by
        have he : Real.exp (10 / 9) = Real.exp (1 / 9) * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        have he' : Real.exp (n / 9) = Real.exp (1 / 9) ^ n := by
          rw [← Real.exp_natCast_mul]; ring_nf
        rw [he, he', show (Real.exp (1 / 9) * Real.exp 1 / 9) ^ n =
          Real.exp (1 / 9) ^ n * Real.exp 1 ^ n / 9 ^ n by rw [div_pow, mul_pow], div_pow, div_pow]
        field_simp

end TauCeti

namespace BoundingSieve

open TauCeti

/-- The dimension hypothesis for the primes of `P` from `w` on, when
`(1 - 1 / β) ^ n log z ≤ log w` for `β = 9κ + 1` and every prime of `P` is below `z`: then
`∏_{p ∣ P, w ≤ p} (1 - ν(p))⁻¹ ≤ K (log z / log w) ^ κ ≤ K exp (n / 9)`, as
`κ log (1 - 1 / β)⁻¹ ≤ 1 / 9`. -/
private theorem prod_filter_inv_one_sub_nu_le (s : BoundingSieve) {κ K w z : ℝ} (n : ℕ)
    (hκ : 0 < κ) (hdim : HasProductSieveDimension {p | p ∈ s.prodPrimes.primeFactors} s.nu κ K)
    (hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) (hw : 2 ≤ w) (hwz : w ≤ z)
    (hz : 0 < Real.log z) (hlogw : (1 - 1 / (9 * κ + 1)) ^ n * Real.log z ≤ Real.log w) :
    ∏ p ∈ s.prodPrimes.primeFactors with w ≤ (p : ℕ), (1 - s.nu p)⁻¹ ≤ K * Real.exp (n / 9) := by
  set c := 1 - 1 / (9 * κ + 1) with hcdef
  have hc : c = 9 * κ / (9 * κ + 1) := by
    rw [hcdef]
    field_simp
    ring
  have hc0 : 0 < c := by rw [hc]; positivity
  -- `κ log c⁻¹ ≤ κ (c⁻¹ - 1) = 1 / 9`.
  have hκc : κ * Real.log c⁻¹ ≤ 1 / 9 := by
    have hcinv : c⁻¹ - 1 = 1 / (9 * κ) := by
      rw [hc, inv_div]
      field_simp
      ring
    calc κ * Real.log c⁻¹ ≤ κ * (c⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hc0)) hκ.le
      _ = 1 / 9 := by rw [hcinv]; field_simp
  have hdim' := (hasProductSieveDimension_primeFactors_iff.1 hdim) w z hw hwz
  rw [filter_congr fun p hp ↦ and_iff_left (hP p hp)] at hdim'
  refine hdim'.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hdim.one_le))
  have hcn : 0 < c ^ n * Real.log z := by positivity
  have hratio : Real.log z / Real.log w ≤ c⁻¹ ^ n := by
    rw [div_le_iff₀ (hcn.trans_le hlogw), inv_pow]
    calc Real.log z = (c ^ n)⁻¹ * (c ^ n * Real.log z) := by field_simp
      _ ≤ (c ^ n)⁻¹ * Real.log w := by gcongr
  calc (Real.log z / Real.log w) ^ κ ≤ (c⁻¹ ^ n) ^ κ :=
        rpow_le_rpow (div_nonneg hz.le (hcn.trans_le hlogw).le) hratio hκ.le
    _ = Real.exp (n * (κ * Real.log c⁻¹)) := by
        rw [rpow_def_of_pos (pow_pos (inv_pos.2 hc0) n), Real.log_pow]
        ring_nf
    _ ≤ Real.exp (n / 9) := by
        gcongr
        calc (n : ℝ) * (κ * Real.log c⁻¹) ≤ n * (1 / 9) := by gcongr
          _ = n / 9 := by ring

/-- The densities of the primes of `B` add up to at most `log ∏_{p ∈ B} (1 - ν(p))⁻¹`, since
`x ≤ -log (1 - x)`. -/
private theorem sum_nu_le_log_prod_inv (s : BoundingSieve) {B : Finset ℕ}
    (hB : B ⊆ s.prodPrimes.primeFactors) :
    ∑ p ∈ B, s.nu p ≤ Real.log (∏ p ∈ B, (1 - s.nu p)⁻¹) := by
  rw [Real.log_prod fun p hp ↦ (inv_pos.2 (sub_pos.2 (s.nu_mem_Ioo (hB hp)).2)).ne']
  refine sum_le_sum fun p hp ↦ ?_
  have h := Real.log_le_sub_one_of_pos (sub_pos.2 (s.nu_mem_Ioo (hB hp)).2)
  rw [Real.log_inv]
  linarith

/-- If the sets `T` of `n` primes of `P` with property `F` consist of primes at least `w`, then
their terms `ν(T) ∏_{p ∣ P, p < min T} (1 - ν(p))` add up to at most
`V D (∑_{p ∈ B} ν(p)) ^ n / n!`, where `B` is the set of primes of `P` at least `w` and
`D = ∏_{p ∈ B} (1 - ν(p))⁻¹`. -/
private theorem sum_powersetCard_ite_le (s : BoundingSieve) {F : Finset ℕ → Prop}
    [DecidablePred F] {w : ℝ}
    {n : ℕ} (hF : ∀ T ∈ s.prodPrimes.primeFactors.powersetCard n, F T → ∀ t ∈ T, w ≤ t) :
    ∑ T ∈ s.prodPrimes.primeFactors.powersetCard n, (if F T then (∏ p ∈ T, s.nu p) *
        ∏ p ∈ s.prodPrimes.primeFactors with ∀ t ∈ T, p < t, (1 - s.nu p) else 0) ≤
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        ((∏ p ∈ s.prodPrimes.primeFactors with w ≤ (p : ℕ), (1 - s.nu p)⁻¹) *
          ((∑ p ∈ s.prodPrimes.primeFactors with w ≤ (p : ℕ), s.nu p) ^ n / n.factorial)) := by
  set A := s.prodPrimes.primeFactors
  set B := A.filter fun p : ℕ ↦ w ≤ (p : ℝ)
  have hBA : B ⊆ A := filter_subset _ _
  have hnu : ∀ p ∈ A, 0 ≤ s.nu p := fun p hp ↦ (s.nu_mem_Ioo hp).1.le
  have hV0 : 0 ≤ ∏ p ∈ A, (1 - s.nu p) :=
    prod_nonneg fun p hp ↦ sub_nonneg.2 (s.nu_mem_Ioo hp).2.le
  have hD0 : 0 ≤ ∏ p ∈ B, (1 - s.nu p)⁻¹ :=
    prod_nonneg fun p hp ↦ (inv_pos.2 (sub_pos.2 (s.nu_mem_Ioo (hBA hp)).2)).le
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.2 n.factorial_pos
  rw [← sum_filter]
  calc ∑ T ∈ A.powersetCard n with F T,
        (∏ p ∈ T, s.nu p) * ∏ p ∈ A with ∀ t ∈ T, p < t, (1 - s.nu p)
      ≤ ∑ T ∈ B.powersetCard n,
          (∏ p ∈ T, s.nu p) * ((∏ p ∈ A, (1 - s.nu p)) * ∏ p ∈ B, (1 - s.nu p)⁻¹) := by
        refine (sum_le_sum fun T hT ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
        · obtain ⟨hT, hFT⟩ := mem_filter.1 hT
          refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p hp ↦
            hnu p ((mem_powersetCard.1 hT).1 hp))
          refine s.prod_filter_forall_lt_le hBA fun p hp ⟨t, ht, htp⟩ ↦ ?_
          exact mem_filter.2 ⟨hp, (hF T hT hFT t ht).trans (Nat.cast_le.2 htp)⟩
        · intro T hT
          obtain ⟨hT, hFT⟩ := mem_filter.1 hT
          exact mem_powersetCard.2 ⟨fun t ht ↦ mem_filter.2 ⟨(mem_powersetCard.1 hT).1 ht,
            hF T hT hFT t ht⟩, (mem_powersetCard.1 hT).2⟩
        · intro T hT _
          exact mul_nonneg (prod_nonneg fun p hp ↦ hnu p (hBA ((mem_powersetCard.1 hT).1 hp)))
            (mul_nonneg hV0 hD0)
    _ = (∏ p ∈ A, (1 - s.nu p)) * ((∏ p ∈ B, (1 - s.nu p)⁻¹) *
          ((n.factorial * ∑ T ∈ B.powersetCard n, ∏ p ∈ T, s.nu p) / n.factorial)) := by
        rw [mul_div_cancel_left₀ _ hfac.ne', ← sum_mul]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (factorial_mul_sum_powersetCard_prod_le_sum_pow (fun p hp ↦ hnu p (hBA hp)) n) hfac.le)
          hD0) hV0

/-- The primes of a first failure `T` of parity `ε` among the primes of `P` are at least
`max 2 (exp ((1 - 1 / β) ^ #T log y / u))`, for `β = 9κ + 1`, under the hypotheses of
`BoundingSieve.abs_mainSum_brunCoeff_sub_prod_le`. -/
private theorem max_le_of_mem_brunFailure (s : BoundingSieve) {κ y u : ℝ} {ε : ZMod 2}
    (hκ : 0 < κ) (hy : 1 < y) (hu : 9 * κ + 1 ≤ u)
    (hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < y ^ (1 / u)) {T : Finset ℕ}
    (hT : T ⊆ s.prodPrimes.primeFactors) (hfail : ¬IsBrunAdmissible y (9 * κ + 1) ε T ∧
      IsBrunAdmissible y (9 * κ + 1) ε {p ∈ T | ∃ t ∈ T, t < p}) {t : ℕ} (ht : t ∈ T) :
    max 2 (Real.exp ((1 - 1 / (9 * κ + 1)) ^ #T * (Real.log y / u))) ≤ t := by
  have hlogz : Real.log (y ^ (1 / u)) = Real.log y / u := by
    rw [Real.log_rpow (by linarith)]
    ring
  have hpos : ∀ p ∈ T, 0 < p := fun p hp ↦ (Nat.prime_of_mem_primeFactors (hT hp)).pos
  obtain ⟨-, hlow⟩ := brunFailure_bounds hy (by linarith) hu (fun p hp ↦ ⟨hpos p hp,
    hlogz ▸ Real.log_lt_log (Nat.cast_pos.2 (hpos p hp)) (hP p (hT hp))⟩) hfail
  refine max_le (by exact_mod_cast (Nat.prime_of_mem_primeFactors (hT ht)).two_le) ?_
  rw [← Real.exp_log (Nat.cast_pos.2 (hpos t ht))]
  exact Real.exp_le_exp.2 (hlow t ht)

open scoped Classical in
/-- **The first failures with `n` elements.** Under the hypotheses of
`BoundingSieve.abs_mainSum_brunCoeff_sub_prod_le`, the first failures of parity `ε` with `n`
elements contribute nothing unless `u - β < n`, and then at most
`V (K ^ 10 / 2) (exp (10 / 9) / 9) ^ n`. -/
private theorem sum_powersetCard_brunFailure_le (s : BoundingSieve) {κ K y u : ℝ} (ε : ZMod 2)
    (hκ : 0 < κ) (hy : 1 < y) (hu : 9 * κ + 1 ≤ u)
    (hdim : HasProductSieveDimension {p | p ∈ s.prodPrimes.primeFactors} s.nu κ K)
    (hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < y ^ (1 / u)) (n : ℕ) :
    ∑ T ∈ s.prodPrimes.primeFactors.powersetCard n, (if ¬IsBrunAdmissible y (9 * κ + 1) ε T ∧
        IsBrunAdmissible y (9 * κ + 1) ε {p ∈ T | ∃ t ∈ T, t < p} then (∏ p ∈ T, s.nu p) *
          ∏ p ∈ s.prodPrimes.primeFactors with ∀ t ∈ T, p < t, (1 - s.nu p) else 0) ≤
      if u - (9 * κ + 1) < n then (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (K ^ 10 / 2 * (Real.exp (10 / 9) / 9) ^ n) else 0 := by
  set A := s.prodPrimes.primeFactors
  have hlogz : Real.log (y ^ (1 / u)) = Real.log y / u := by
    rw [Real.log_rpow (by linarith)]
    ring
  have hV0 : 0 ≤ ∏ p ∈ A, (1 - s.nu p) :=
    prod_nonneg fun p hp ↦ sub_nonneg.2 (s.nu_mem_Ioo hp).2.le
  by_cases hex : ∃ T ∈ A.powersetCard n, ¬IsBrunAdmissible y (9 * κ + 1) ε T ∧
      IsBrunAdmissible y (9 * κ + 1) ε {p ∈ T | ∃ t ∈ T, t < p}
  swap
  · push Not at hex
    rw [sum_eq_zero fun T hT ↦ ite_eq_right fun h ↦ hex T hT h.1 h.2]
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨T₀, hT₀, hfail₀⟩ := hex
  obtain ⟨hT₀A, hT₀n⟩ := mem_powersetCard.1 hT₀
  obtain ⟨hn, -⟩ := brunFailure_bounds hy (by linarith) hu (fun p hp ↦
    ⟨(Nat.prime_of_mem_primeFactors (hT₀A hp)).pos, hlogz ▸ Real.log_lt_log
      (Nat.cast_pos.2 (Nat.prime_of_mem_primeFactors (hT₀A hp)).pos) (hP p (hT₀A hp))⟩) hfail₀
  rw [hT₀n] at hn
  rw [ite_eq_left (by linarith)]
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp only [CharP.cast_eq_zero, zero_add] at hn
      linarith
    · exact h
  -- The first failures with `n` elements consist of primes at least
  -- `w = max 2 (exp ((1 - 1 / β) ^ n log y / u))`, and `w ≤ y ^ (1 / u)`.
  set w := max 2 (Real.exp ((1 - 1 / (9 * κ + 1)) ^ n * (Real.log y / u)))
  have hF : ∀ T ∈ A.powersetCard n, (¬IsBrunAdmissible y (9 * κ + 1) ε T ∧
      IsBrunAdmissible y (9 * κ + 1) ε {p ∈ T | ∃ t ∈ T, t < p}) → ∀ t ∈ T, w ≤ t :=
    fun T hT hfail t ht ↦ by
      simpa only [(mem_powersetCard.1 hT).2] using
        s.max_le_of_mem_brunFailure hκ hy hu hP (mem_powersetCard.1 hT).1 hfail ht
  obtain ⟨t₀, ht₀⟩ : T₀.Nonempty := card_pos.1 (hT₀n ▸ hn1)
  have hlogw : (1 - 1 / (9 * κ + 1)) ^ n * Real.log (y ^ (1 / u)) ≤ Real.log w := by
    rw [hlogz, ← Real.log_exp ((1 - 1 / (9 * κ + 1)) ^ n * (Real.log y / u))]
    exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have hD := s.prod_filter_inv_one_sub_nu_le n hκ hdim hP (le_max_left _ _)
    ((hF T₀ hT₀ hfail₀ t₀ ht₀).trans (hP t₀ (hT₀A ht₀)).le)
    (hlogz ▸ div_pos (Real.log_pos hy) (by linarith)) hlogw
  have hB : A.filter (fun p : ℕ ↦ w ≤ (p : ℝ)) ⊆ A := filter_subset _ _
  refine (s.sum_powersetCard_ite_le hF).trans (mul_le_mul_of_nonneg_left ?_ hV0)
  exact mul_pow_div_factorial_le hn1 hdim.one_le (one_le_prod₀ fun p hp ↦ (one_le_inv₀ (sub_pos.2
    (s.nu_mem_Ioo (hB hp)).2)).2 (sub_le_self _ (s.nu_mem_Ioo (hB hp)).1.le)) hD
    (sum_nonneg fun p hp ↦ (s.nu_mem_Ioo (hB hp)).1.le) (s.sum_nu_le_log_prod_inv hB)

/-- **Brun's main terms under an Euler-product sieve dimension.** Let the density `ν` have
Euler-product sieve dimension `κ > 0` with constant `K` on the primes of `P`, put `β = 9κ + 1`,
and let every prime of `P` be below `y ^ (1 / u)`, where `1 < y` and `β ≤ u`. Then the main sums
of both of Brun's coefficient systems `λ_ε = brunCoeff P y β ε` differ from the Euler product
`V = ∏_{p ∣ P} (1 - ν(p))` by at most `exp(β - u) K ^ 10 V`. -/
theorem abs_mainSum_brunCoeff_sub_prod_le (s : BoundingSieve) {κ K y u : ℝ} (ε : ZMod 2)
    (hκ : 0 < κ) (hy : 1 < y) (hu : 9 * κ + 1 ≤ u)
    (hdim : HasProductSieveDimension {p | p ∈ s.prodPrimes.primeFactors} s.nu κ K)
    (hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < y ^ (1 / u)) :
    |s.mainSum (brunCoeff s.prodPrimes y (9 * κ + 1) ε) -
        ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)| ≤
      Real.exp (9 * κ + 1 - u) * K ^ 10 * ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p) := by
  classical
  set A := s.prodPrimes.primeFactors
  set β := 9 * κ + 1
  set V := ∏ p ∈ A, (1 - s.nu p)
  have hV0 : 0 ≤ V := prod_nonneg fun p hp ↦ sub_nonneg.2 (s.nu_mem_Ioo hp).2.le
  -- Bound the first failures by their number of elements `n`, then sum over `n`.
  rw [abs_sub_comm, prod_sub_mainSum_brunCoeff_eq]
  calc |∑ T ∈ A.powerset with ¬IsBrunAdmissible y β ε T ∧
          IsBrunAdmissible y β ε {p ∈ T | ∃ t ∈ T, t < p},
        (-1) ^ #T * (∏ p ∈ T, s.nu p) * ∏ p ∈ A with ∀ t ∈ T, p < t, (1 - s.nu p)|
      ≤ ∑ T ∈ A.powerset with ¬IsBrunAdmissible y β ε T ∧
          IsBrunAdmissible y β ε {p ∈ T | ∃ t ∈ T, t < p},
        (∏ p ∈ T, s.nu p) * ∏ p ∈ A with ∀ t ∈ T, p < t, (1 - s.nu p) := by
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun T hT ↦ ?_)
        rw [mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (s.prod_nu_mul_prod_nonneg (mem_powerset.1 (mem_filter.1 hT).1))]
    _ = ∑ n ∈ range (#A + 1), ∑ T ∈ A.powersetCard n,
          (if ¬IsBrunAdmissible y β ε T ∧ IsBrunAdmissible y β ε {p ∈ T | ∃ t ∈ T, t < p} then
            (∏ p ∈ T, s.nu p) * ∏ p ∈ A with ∀ t ∈ T, p < t, (1 - s.nu p) else 0) := by
        rw [sum_filter, sum_powerset]
    _ ≤ ∑ n ∈ range (#A + 1), if u - β < n then V * (K ^ 10 / 2 * (Real.exp (10 / 9) / 9) ^ n)
          else 0 :=
        sum_le_sum fun n _ ↦ s.sum_powersetCard_brunFailure_le ε hκ hy hu hdim hP n
    _ = V * (K ^ 10 / 2) * ∑ n ∈ range (#A + 1),
          if u - β < n then (Real.exp (10 / 9) / 9) ^ n else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun n _ ↦ ?_
        split_ifs <;> ring
    _ ≤ V * (K ^ 10 / 2) * (2 * Real.exp (-(u - β))) := by
        gcongr
        exact sum_range_ite_lt_pow_le (by positivity) exp_ten_div_nine_div_nine_le
          (by linarith) _
    _ = Real.exp (β - u) * K ^ 10 * V := by
        rw [neg_sub]
        ring

/-- **Brun's upper main term.** Under the hypotheses of
`BoundingSieve.abs_mainSum_brunCoeff_sub_prod_le`, `mainSum(λ⁺) ≤ (1 + δ) V` with
`δ = exp(β - u) K ^ 10`. -/
theorem mainSum_brunCoeff_one_le (s : BoundingSieve) {κ K y u : ℝ} (hκ : 0 < κ) (hy : 1 < y)
    (hu : 9 * κ + 1 ≤ u)
    (hdim : HasProductSieveDimension {p | p ∈ s.prodPrimes.primeFactors} s.nu κ K)
    (hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < y ^ (1 / u)) :
    s.mainSum (brunCoeff s.prodPrimes y (9 * κ + 1) 1) ≤
      (1 + Real.exp (9 * κ + 1 - u) * K ^ 10) * ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p) := by
  have h := (abs_le.1 (s.abs_mainSum_brunCoeff_sub_prod_le 1 hκ hy hu hdim hP)).2
  linarith

/-- **Brun's lower main term.** Under the hypotheses of
`BoundingSieve.abs_mainSum_brunCoeff_sub_prod_le`, `(1 - δ) V ≤ mainSum(λ⁻)` with
`δ = exp(β - u) K ^ 10`. -/
theorem le_mainSum_brunCoeff_zero (s : BoundingSieve) {κ K y u : ℝ} (hκ : 0 < κ) (hy : 1 < y)
    (hu : 9 * κ + 1 ≤ u)
    (hdim : HasProductSieveDimension {p | p ∈ s.prodPrimes.primeFactors} s.nu κ K)
    (hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < y ^ (1 / u)) :
    (1 - Real.exp (9 * κ + 1 - u) * K ^ 10) * ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p) ≤
      s.mainSum (brunCoeff s.prodPrimes y (9 * κ + 1) 0) := by
  have h := (abs_le.1 (s.abs_mainSum_brunCoeff_sub_prod_le 0 hκ hy hu hdim hP)).1
  linarith

/-- Under the hypotheses of Brun's estimate the primes of `P` are below `y`. -/
private theorem lt_of_lt_rpow_one_div {y u : ℝ} (hy : 1 < y) (hu : 1 ≤ u) {p : ℝ}
    (hp : p < y ^ (1 / u)) : p < y :=
  hp.trans_le ((rpow_le_rpow_of_exponent_le hy.le ((div_le_one (by linarith)).2 hu)).trans_eq
    (rpow_one y))

/-- **Brun's fundamental estimate, upper bound.** Let the density `ν` have Euler-product sieve
dimension `κ > 0` with constant `K` on the primes of `P`, let every prime of `P` be below
`y ^ (1 / u)` with `1 < y` and `9κ + 1 ≤ u`, and let `0 ≤ X`. Then
`S ≤ (1 + δ) V X + ∑_{d ∣ P, d < y} |R_d|`, where `V = ∏_{p ∣ P} (1 - ν(p))` and
`δ = exp(9κ + 1 - u) K ^ 10`. -/
theorem siftedSum_le_one_add_mul_prod_mul_totalMass_add_remainderMass (s : BoundingSieve)
    {κ K y u : ℝ} (hX : 0 ≤ s.totalMass) (hκ : 0 < κ) (hy : 1 < y) (hu : 9 * κ + 1 ≤ u)
    (hdim : HasProductSieveDimension {p | p ∈ s.prodPrimes.primeFactors} s.nu κ K)
    (hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < y ^ (1 / u)) :
    s.siftedSum ≤ (1 + Real.exp (9 * κ + 1 - u) * K ^ 10) *
        (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) * s.totalMass + s.remainderMass y := by
  have h := s.siftedSum_le_totalMass_mul_mainSum_brunCoeff_one_add_remainderMass
    (β := 9 * κ + 1) hy
    (by linarith) fun p hp ↦ lt_of_lt_rpow_one_div hy (by linarith) (hP p hp)
  have hmain := mul_le_mul_of_nonneg_left (s.mainSum_brunCoeff_one_le hκ hy hu hdim hP) hX
  linarith

/-- **Brun's fundamental estimate, lower bound.** Under the hypotheses of
`BoundingSieve.siftedSum_le_one_add_mul_prod_mul_totalMass_add_remainderMass`,
`(1 - δ) V X - ∑_{d ∣ P, d < y} |R_d| ≤ S`. -/
theorem one_sub_mul_prod_mul_totalMass_sub_remainderMass_le_siftedSum (s : BoundingSieve)
    {κ K y u : ℝ} (hX : 0 ≤ s.totalMass) (hκ : 0 < κ) (hy : 1 < y) (hu : 9 * κ + 1 ≤ u)
    (hdim : HasProductSieveDimension {p | p ∈ s.prodPrimes.primeFactors} s.nu κ K)
    (hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < y ^ (1 / u)) :
    (1 - Real.exp (9 * κ + 1 - u) * K ^ 10) * (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        s.totalMass - s.remainderMass y ≤ s.siftedSum := by
  have h := s.totalMass_mul_mainSum_brunCoeff_zero_sub_remainderMass_le_siftedSum
    (β := 9 * κ + 1) hy
    (by linarith) fun p hp ↦ lt_of_lt_rpow_one_div hy (by linarith) (hP p hp)
  have hmain := mul_le_mul_of_nonneg_left (s.le_mainSum_brunCoeff_zero hκ hy hu hdim hP) hX
  linarith

end BoundingSieve
