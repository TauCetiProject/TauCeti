/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Group.Invertible.Defs
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Fintype.Order
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Algebra of finite averages

Over a ring in which the number of terms is invertible, the average `⅟#s • ∑ i ∈ s, f i` of a
family is the usual normalised sum. Averaging a constant family returns the constant. This is the
step that closes averaging arguments (Reynolds operators, Bochner averages, Maschke-type
projections) once the averaged terms have been shown to coincide.

The mean of finitely many reals is at most their supremum.

The squared deviation from an average also expands into the double sum of centered products.
This identity is useful for second-moment calculations without any independence assumptions.

## Main results

* `Finset.invOf_card_smul_sum_const`: `⅟#s • ∑ _i ∈ s, v = v`.
* `Fintype.invOf_card_smul_sum_const`: the same over all of a finite type.
* `Fintype.expect_prod_type`: the mean over `α × β` is the iterated mean.
* `Fintype.prod_expect`: the product of finite means is the mean of products over choice functions.
* `Fintype.inv_card_mul_sum_le_iSup`: the mean of finitely many reals is at most their supremum.
* `TauCeti.average_sub_sq_eq_sum_sum`: the squared deviation as a double sum.
-/

public section

open scoped BigOperators

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Averaging a constant over a finset returns it. -/
theorem Finset.invOf_card_smul_sum_const (s : Finset ι) [Invertible (s.card : R)] (v : M) :
    ⅟(s.card : R) • ∑ _i ∈ s, v = v := by
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul R, invOf_smul_smul]

/-- Averaging a constant over a finite type returns it. -/
theorem Fintype.invOf_card_smul_sum_const [Fintype ι] [Invertible (Fintype.card ι : R)] (v : M) :
    ⅟(Fintype.card ι : R) • ∑ _i : ι, v = v := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, invOf_smul_smul]

/-- The mean over a product of finite types is the iterated mean. -/
theorem Fintype.expect_prod_type {α β N : Type*} [Fintype α] [Fintype β] [AddCommMonoid N]
    [Module ℚ≥0 N] (f : α × β → N) : 𝔼 p, f p = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

/-- A product of finite averages equals the average of the products over choice functions. -/
theorem Fintype.prod_expect {α : Type*} {κ : α → Type*} {N : Type*}
    [Fintype α] [DecidableEq α] [∀ i, Fintype (κ i)] [CommSemiring N] [Module ℚ≥0 N]
    (f : ∀ i, κ i → N) :
    (∏ i, 𝔼 j, f i j) = 𝔼 x : ∀ i, κ i, ∏ i, f i (x i) := by
  simp only [Finset.expect, Finset.card_univ, Finset.prod_smul, Fintype.prod_sum,
    Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]

/-- The mean `(card ι)⁻¹ * ∑ i, f i` of finitely many reals is at most their supremum. For an
empty index type both sides are `0`. -/
theorem Fintype.inv_card_mul_sum_le_iSup [Fintype ι] (f : ι → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i ≤ ⨆ i, f i := by
  cases isEmpty_or_nonempty ι
  · simp
  have h := Finset.expect_le Finset.univ_nonempty fun i (_ : i ∈ Finset.univ) ↦
    le_ciSup (Finite.bddAbove_range f) i
  rwa [Fintype.expect_eq_sum_div_card, div_eq_inv_mul] at h

namespace TauCeti

/-- **The squared deviation of an average, as a double sum.** For a nonempty finite index set `s`,
the square of `(#s)⁻¹ * ∑ i ∈ s, a i - b` is `(#s)⁻¹ ^ 2` times the double sum of
`(a i - b) * (a j - b)` over `s × s`. -/
theorem average_sub_sq_eq_sum_sum {ι R : Type*} [Field R] [CharZero R] {s : Finset ι}
    (hs : s.Nonempty) (a : ι → R) (b : R) :
    ((s.card : R)⁻¹ * (∑ i ∈ s, a i) - b) ^ 2
      = (s.card : R)⁻¹ ^ 2 * ∑ i ∈ s, ∑ j ∈ s, (a i - b) * (a j - b) := by
  -- both normalised sums are expectations, where subtracting a constant is `expect_const`
  have hexp : ∀ f : ι → R, (s.card : R)⁻¹ * (∑ i ∈ s, f i) = 𝔼 i ∈ s, f i := fun f => by
    rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  have h1 : (s.card : R)⁻¹ * (∑ i ∈ s, a i) - b = (s.card : R)⁻¹ * ∑ i ∈ s, (a i - b) := by
    rw [hexp, hexp, Finset.expect_sub_distrib, Finset.expect_const hs]
  rw [h1, mul_pow, sq (∑ i ∈ s, (a i - b)), Finset.sum_mul_sum]

end TauCeti
