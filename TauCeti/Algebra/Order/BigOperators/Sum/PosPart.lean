/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Algebra.Order.Group.PosPart

/-!
# Sums of positive and negative parts

`Finset.sum_posPart_pos_iff` says that a finite sum of positive parts is positive exactly
when at least one of the original values is positive.

When a finite sum in a linearly ordered additive commutative group is zero, its total negative
part equals its total positive part, and twice its total positive part equals the sum of the
absolute values. This expresses the balance of supply and demand without requiring multiplication,
an Archimedean property, or order completeness.
-/

public section

namespace Finset

/-- A finite sum of positive parts is positive exactly when some summand comes from a positive
value of `f`. -/
theorem sum_posPart_pos_iff {ι K : Type*} [SubtractionCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] (s : Finset ι) (f : ι → K) :
    0 < ∑ i ∈ s, (f i)⁺ ↔ ∃ i ∈ s, 0 < f i := by
  simpa only [posPart_pos_iff] using
    (sum_pos_iff_of_nonneg (s := s) (fun i _ ↦ posPart_nonneg (f i)))

variable {ι K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- A balanced finite family has equal total negative and positive parts. -/
theorem sum_max_neg_eq_sum_max (s : Finset ι) (b : ι → K) (hb : ∑ v ∈ s, b v = 0) :
    ∑ v ∈ s, max (-b v) 0 = ∑ v ∈ s, max (b v) 0 := by
  have h : (∑ v ∈ s, max (b v) 0) - ∑ v ∈ s, max (-b v) 0 = 0 := by
    rw [← sum_sub_distrib]
    simpa only [max_zero_sub_max_neg_zero_eq_self] using hb
  exact (sub_eq_zero.1 h).symm

/-- For a balanced finite family, twice the total positive part equals the sum of the absolute
values. -/
theorem two_nsmul_sum_max_eq_sum_abs (s : Finset ι) (b : ι → K) (hb : ∑ v ∈ s, b v = 0) :
    2 • ∑ v ∈ s, max (b v) 0 = ∑ v ∈ s, |b v| := by
  rw [two_nsmul]
  nth_rw 1 [← sum_max_neg_eq_sum_max s b hb]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  rcases le_total 0 (b v) with hv | hv
  · rw [max_eq_right (neg_nonpos.2 hv), max_eq_left hv, zero_add, abs_of_nonneg hv]
  · rw [max_eq_left (neg_nonneg.2 hv), max_eq_right hv, add_zero, abs_of_nonpos hv]

/-- For a balanced finite family that is nonnegative on `p` and nonpositive off `p`, twice the sum
over `p` equals the sum of the absolute values. -/
theorem two_nsmul_sum_filter_eq_sum_abs (s : Finset ι) {p : ι → Prop} [DecidablePred p]
    (f : ι → K) (hsum : ∑ k ∈ s, f k = 0)
    (hpos : ∀ k ∈ s, p k → 0 ≤ f k) (hneg : ∀ k ∈ s, ¬p k → f k ≤ 0) :
    2 • ∑ k ∈ s with p k, f k = ∑ k ∈ s, |f k| := by
  have hbal := two_nsmul_sum_max_eq_sum_abs s f hsum
  have hmax : ∑ k ∈ s, max (f k) 0 = ∑ k ∈ s with p k, f k := by
    rw [sum_filter]
    refine sum_congr rfl fun k hk ↦ ?_
    split_ifs with hp
    · exact max_eq_left (hpos k hk hp)
    · exact max_eq_right (hneg k hk hp)
  rwa [hmax] at hbal

end Finset
