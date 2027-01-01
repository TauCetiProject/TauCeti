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

`Finset.sum_max_neg_eq_of_sum_filter_eq` compares the total negative parts of two families when one
redistributes the values of the other without mixing signs.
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

/-- Let `u` and `v` be finite families such that `u` is nonnegative where `v` is, and nonpositive
where `v` is negative. If `u` and `v` have the same sum over the indices where `v` takes the value
`q`, for every `q < 0`, then they have the same total negative part. -/
theorem sum_max_neg_eq_of_sum_filter_eq (s : Finset ι) {u v : ι → K}
    (hpos : ∀ i ∈ s, 0 ≤ v i → 0 ≤ u i) (hneg : ∀ i ∈ s, v i < 0 → u i ≤ 0)
    (h : ∀ q < 0, ∑ i ∈ s with v i = q, u i = ∑ i ∈ s with v i = q, v i) :
    ∑ i ∈ s, max (-u i) 0 = ∑ i ∈ s, max (-v i) 0 := by
  rw [← sum_fiberwise_of_maps_to fun i ↦ mem_image_of_mem v,
    ← sum_fiberwise_of_maps_to (f := fun i ↦ max (-v i) 0) fun i ↦ mem_image_of_mem v]
  refine sum_congr rfl fun q _ ↦ ?_
  rcases lt_or_ge q 0 with hq | hq
  · trans -∑ i ∈ s with v i = q, v i
    · rw [← h q hq, ← sum_neg_distrib]
      refine sum_congr rfl fun i hi ↦ max_eq_left (neg_nonneg.2 ?_)
      obtain ⟨his, rfl⟩ := mem_filter.1 hi
      exact hneg i his hq
    · rw [← sum_neg_distrib]
      refine sum_congr rfl fun i hi ↦ (max_eq_left (neg_nonneg.2 ?_)).symm
      exact (mem_filter.1 hi).2 ▸ hq.le
  · refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨his, rfl⟩ := mem_filter.1 hi
    rw [max_eq_right (neg_nonpos.2 (hpos i his hq)), max_eq_right (neg_nonpos.2 hq)]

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
