/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Products over a multiset of elements of `[0, 1]`

`Multiset.prod_map_le_one₀` is the multiset analogue of `Finset.prod_le_one₀`: a product of
factors in `[0, 1]` is at most `1`, and `Multiset.prod_map_eq_one_iff_of_nonneg_of_le_one` shows
it equals `1` if and only if every factor equals `1`. `Multiset.prod_map_le_pow_mul_prod_map`
compares a product of nonnegative factors `g i ≤ c q i` with `c ^ card s ∏ q i`.
-/

public section

namespace Multiset

/-- If `0 ≤ f i ≤ 1` for every `i ∈ s`, then `∏_{i ∈ s} f i ≤ 1`. This is the multiset analogue
of `Finset.prod_le_one₀`. -/
theorem prod_map_le_one₀ {R ι : Type*} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R]
    [PosMulMono R] {s : Multiset ι} {f : ι → R} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : (s.map f).prod ≤ 1 :=
  (prod_map_le_prod_map₀ f (fun _ ↦ 1) h0 h1).trans_eq (by simp)

/-- If every value `f x` on a multiset `s` satisfies `0 ≤ f x ≤ 1`, then `(s.map f).prod = 1` if
and only if `f x = 1` for every `x ∈ s`. -/
theorem prod_map_eq_one_iff_of_nonneg_of_le_one {α M : Type*} [CommMonoidWithZero M]
    [PartialOrder M] [PosMulMono M] [ZeroLEOneClass M] {s : Multiset α} {f : α → M}
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) :
    (s.map f).prod = 1 ↔ ∀ x ∈ s, f x = 1 := by
  classical
  refine ⟨fun hprod x hx ↦ ?_, fun hall ↦ Multiset.prod_eq_one fun r hr ↦ ?_⟩
  · have hpm := congrArg (fun t : Multiset α ↦ (t.map f).prod) (Multiset.cons_erase hx)
    rw [hprod, Multiset.map_cons, Multiset.prod_cons] at hpm
    have hrest_le : ((s.erase x).map f).prod ≤ 1 :=
      prod_map_le_one₀ (fun w hw ↦ h0 w (Multiset.mem_of_mem_erase hw))
        (fun w hw ↦ h1 w (Multiset.mem_of_mem_erase hw))
    have hmul : f x * ((s.erase x).map f).prod ≤ f x * 1 :=
      mul_le_mul_of_nonneg_left hrest_le (h0 x hx)
    exact le_antisymm (h1 x hx) (by rw [← hpm]; simpa using hmul)
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hr
    exact hall x hx

/-- If `0 ≤ g i ≤ c q i` for every `i ∈ s`, then `∏_{i ∈ s} g i ≤ c ^ card s ∏_{i ∈ s} q i`. -/
theorem prod_map_le_pow_mul_prod_map {R ι : Type*} [CommMonoidWithZero R] [PartialOrder R]
    [ZeroLEOneClass R] [PosMulMono R] {s : Multiset ι} {g q : ι → R} {c : R}
    (hg : ∀ i ∈ s, 0 ≤ g i) (h : ∀ i ∈ s, g i ≤ c * q i) :
    (s.map g).prod ≤ c ^ card s * (s.map q).prod :=
  (prod_map_le_prod_map₀ g _ hg h).trans_eq (by rw [prod_map_mul]; simp)

end Multiset
