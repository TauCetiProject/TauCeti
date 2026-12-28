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
factors in `[0, 1]` is at most `1`. `Multiset.prod_map_le_pow_mul_prod_map` compares a product of
nonnegative factors `g i ≤ c q i` with `c ^ card s ∏ q i`.
`Multiset.forall_mem_eq_one_of_prod_map_eq_one` is the equality case of the first bound: if a
product of factors in `[0, 1]` is `1`, then every factor is `1`.
-/

public section

namespace Multiset

/-- If `0 ≤ f i ≤ 1` for every `i ∈ s`, then `∏_{i ∈ s} f i ≤ 1`. This is the multiset analogue
of `Finset.prod_le_one₀`. -/
theorem prod_map_le_one₀ {R ι : Type*} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R]
    [PosMulMono R] {s : Multiset ι} {f : ι → R} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : (s.map f).prod ≤ 1 :=
  (prod_map_le_prod_map₀ f (fun _ ↦ 1) h0 h1).trans_eq (by simp)

/-- If `0 ≤ f i ≤ 1` for every `i ∈ s` and `∏_{i ∈ s} f i = 1`, then `f i = 1` for every
`i ∈ s`. This is the equality case of `Multiset.prod_map_le_one₀`. -/
theorem forall_mem_eq_one_of_prod_map_eq_one {R ι : Type*} [CommMonoidWithZero R]
    [PartialOrder R] [PosMulMono R] {s : Multiset ι} {f : ι → R}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) (h : (s.map f).prod = 1) :
    ∀ i ∈ s, f i = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [mem_cons, forall_eq_or_imp, map_cons, prod_cons] at *
    -- The factor `f a` lies in `[0, 1]`, so `0 ≤ 1` holds in `R`.
    have : ZeroLEOneClass R := ⟨h0.1.trans h1.1⟩
    -- `1 = f a * ∏ f ≤ f a ≤ 1`, since the remaining product is at most `1`.
    have ha : f a = 1 :=
      le_antisymm h1.1 (h ▸ mul_le_of_le_one_right h0.1 (prod_map_le_one₀ h0.2 h1.2))
    exact ⟨ha, ih h0.2 h1.2 (by rwa [ha, one_mul] at h)⟩

/-- If `0 ≤ g i ≤ c q i` for every `i ∈ s`, then `∏_{i ∈ s} g i ≤ c ^ card s ∏_{i ∈ s} q i`. -/
theorem prod_map_le_pow_mul_prod_map {R ι : Type*} [CommMonoidWithZero R] [PartialOrder R]
    [ZeroLEOneClass R] [PosMulMono R] {s : Multiset ι} {g q : ι → R} {c : R}
    (hg : ∀ i ∈ s, 0 ≤ g i) (h : ∀ i ∈ s, g i ≤ c * q i) :
    (s.map g).prod ≤ c ^ card s * (s.map q).prod :=
  (prod_map_le_prod_map₀ g _ hg h).trans_eq (by rw [prod_map_mul]; simp)

end Multiset
