/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# The negative zeros of a real function, counted from `0`

The special functions that oscillate on the negative real axis have there infinitely many zeros,
numbered from `0` towards `−∞`. For a function `f : ℝ → ℝ`, `Real.negativeZero f k` is the `k`th
one, `k ≥ 1`: the zero `x < 0` of `f` with exactly `k − 1` zeros in `(x, 0)`. The definition makes
sense for every `f`, and it is a zero of `f` only if such a zero exists.

If the negative zeros of `f` are the values of a strictly decreasing sequence `a₀ > a₁ > ⋯`, then
`Real.negativeZero f (j + 1) = a_j`, so the `k`th zero exists and is unique for every `k ≥ 1`, and
`k ↦ Real.negativeZero f k` lists the negative zeros of `f` in decreasing order.

## Main definitions

* `Real.negativeZero`: the `k`th negative zero of a function, counted from `0`.

## Main results

* `Real.negativeZero_add_one`: the value for a function whose negative zeros form a strictly
  decreasing sequence. In the same situation, `Real.negativeZero_spec` is the defining property,
  `Real.eq_negativeZero` the uniqueness, `Real.strictAntiOn_negativeZero` the monotonicity in `k`,
  and `Real.exists_negativeZero_eq_iff` the completeness of the list.
* `Real.infinite_setOf_eq_zero_of_strictAnti`: in the same situation, `f` has infinitely many
  zeros.

## References

The definition and the statements are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Airy/Zeros/RealAndAi.lean` (`airyRealZero`,
`PhaseZeroData.spec`, `PhaseZeroData.enumeration`), where the zeros are those of an Airy function
with a monotone phase.
-/

public section

open Set

namespace Real

/-- The `k`th negative zero of `f`, `k ≥ 1`, counted from `0`: the zero `x < 0` with exactly `k − 1`
zeros in `(x, 0)`. The value is unspecified if there is no such zero. Because of the truncated
subtraction, the index `0` gives the same value as the index `1`. -/
noncomputable def negativeZero (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  Classical.epsilon fun x : ℝ =>
    x < 0 ∧ f x = 0 ∧ {y : ℝ | x < y ∧ y < 0 ∧ f y = 0}.ncard = k - 1

variable {f : ℝ → ℝ} {a : ℕ → ℝ}

/-- The indices `0` and `1` give the same value. -/
@[simp]
theorem negativeZero_zero (f : ℝ → ℝ) : negativeZero f 0 = negativeZero f 1 := (rfl)

/-- If the negative zeros of `f` are the values of a strictly decreasing sequence `a`, there are
`j` of them in `(a j, 0)`. -/
private theorem ncard_zeros_gt (ha : StrictAnti a)
    (hS : ∀ x, x < 0 ∧ f x = 0 ↔ ∃ j, a j = x) (j : ℕ) :
    {y : ℝ | a j < y ∧ y < 0 ∧ f y = 0}.ncard = j := by
  have h : {y : ℝ | a j < y ∧ y < 0 ∧ f y = 0} = a '' (Finset.range j : Set ℕ) := by
    ext y
    simp only [mem_ofPred_eq, hS, Finset.coe_range, mem_image, mem_Iio]
    constructor
    · rintro ⟨hy, i, rfl⟩
      exact ⟨i, ha.lt_iff_gt.1 hy, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨ha hi, i, rfl⟩
  rw [h, ncard_image_of_injective _ ha.injective, ncard_coe_finset, Finset.card_range]

/-- If the negative zeros of `f` are the values of a strictly decreasing sequence `a`, a zero
`x < 0` with exactly `k − 1` zeros in `(x, 0)` is `a (k − 1)`. -/
private theorem eq_of_ncard_eq (ha : StrictAnti a)
    (hS : ∀ x, x < 0 ∧ f x = 0 ↔ ∃ j, a j = x) {k : ℕ} {x : ℝ} (hx : x < 0) (hfx : f x = 0)
    (hk : {y : ℝ | x < y ∧ y < 0 ∧ f y = 0}.ncard = k - 1) : x = a (k - 1) := by
  obtain ⟨j, rfl⟩ := (hS x).1 ⟨hx, hfx⟩
  rw [← hk, ncard_zeros_gt ha hS]

/-- If the negative zeros of `f` are the values of a strictly decreasing sequence `a`, then
`negativeZero f k` is a negative zero of `f` with exactly `k − 1` zeros between it and `0`. -/
theorem negativeZero_spec (ha : StrictAnti a) (hS : ∀ x, x < 0 ∧ f x = 0 ↔ ∃ j, a j = x) (k : ℕ) :
    negativeZero f k < 0 ∧ f (negativeZero f k) = 0 ∧
      {y : ℝ | negativeZero f k < y ∧ y < 0 ∧ f y = 0}.ncard = k - 1 := by
  have h := (hS (a (k - 1))).2 ⟨_, rfl⟩
  exact Classical.epsilon_spec (p := fun x : ℝ => x < 0 ∧ f x = 0 ∧
    {y : ℝ | x < y ∧ y < 0 ∧ f y = 0}.ncard = k - 1)
    ⟨a (k - 1), h.1, h.2, ncard_zeros_gt ha hS _⟩

/-- If the negative zeros of `f` are the values of a strictly decreasing sequence `a₀ > a₁ > ⋯`,
then the `(j + 1)`st one is `a j`. -/
theorem negativeZero_add_one (ha : StrictAnti a) (hS : ∀ x, x < 0 ∧ f x = 0 ↔ ∃ j, a j = x)
    (j : ℕ) : negativeZero f (j + 1) = a j :=
  have h := negativeZero_spec ha hS (j + 1)
  eq_of_ncard_eq ha hS h.1 h.2.1 h.2.2

/-- If the negative zeros of `f` are the values of a strictly decreasing sequence, a zero `x < 0`
of `f` with exactly `k − 1` zeros in `(x, 0)` is `negativeZero f k`. -/
theorem eq_negativeZero (ha : StrictAnti a) (hS : ∀ x, x < 0 ∧ f x = 0 ↔ ∃ j, a j = x) {k : ℕ}
    {x : ℝ} (hx : x < 0) (hfx : f x = 0)
    (hk : {y : ℝ | x < y ∧ y < 0 ∧ f y = 0}.ncard = k - 1) : x = negativeZero f k :=
  have h := negativeZero_spec ha hS k
  (eq_of_ncard_eq ha hS hx hfx hk).trans (eq_of_ncard_eq ha hS h.1 h.2.1 h.2.2).symm

/-- If the negative zeros of `f` are the values of a strictly decreasing sequence, then
`negativeZero f k` is strictly decreasing in `k ≥ 1`. -/
theorem strictAntiOn_negativeZero (ha : StrictAnti a)
    (hS : ∀ x, x < 0 ∧ f x = 0 ↔ ∃ j, a j = x) : StrictAntiOn (negativeZero f) (Ici 1) := by
  intro i hi j hj hij
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Ici.1 hi)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Ici.1 hj)
  rw [negativeZero_add_one ha hS, negativeZero_add_one ha hS]
  exact ha (by lia)

/-- If the negative zeros of `f` are the values of a strictly decreasing sequence, they are the
numbers `negativeZero f k`, `k ≥ 1`. -/
theorem exists_negativeZero_eq_iff (ha : StrictAnti a)
    (hS : ∀ x, x < 0 ∧ f x = 0 ↔ ∃ j, a j = x) {x : ℝ} :
    (∃ k, 1 ≤ k ∧ negativeZero f k = x) ↔ x < 0 ∧ f x = 0 := by
  rw [hS]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨j, (negativeZero_add_one ha hS j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j + 1, by lia, negativeZero_add_one ha hS j⟩

/-- If the negative zeros of `f` are the values of a strictly decreasing sequence, then `f` has
infinitely many zeros. -/
theorem infinite_setOf_eq_zero_of_strictAnti (ha : StrictAnti a)
    (hS : ∀ x, x < 0 ∧ f x = 0 ↔ ∃ j, a j = x) : {x | f x = 0}.Infinite :=
  (infinite_range_of_injective ha.injective).mono <| range_subset_iff.2 fun j =>
    ((hS (a j)).2 ⟨j, rfl⟩).2

end Real
