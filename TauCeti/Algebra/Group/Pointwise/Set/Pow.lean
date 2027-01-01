/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Pointwise powers of sets

In a commutative monoid, the pointwise power `A ^ n` consists of the products of the multisets of
`n` elements of `A` (`Set.mem_pow_iff_exists_multiset`, `Set.mem_nsmul_iff_exists_multiset`).

## Subadditive bounds

If a function `d : G → α` into an ordered commutative monoid satisfies `d 1 = 0` and
`d (x * z) ≤ d x + d z`, and is bounded by `δ` on a set `A ⊆ G`, then it is bounded by `j • δ`
on the pointwise power `A ^ j` (`Set.le_nsmul_of_mem_pow`, `Set.le_nsmul_of_mem_nsmul`).

Applying this to left-translation differences `x ↦ ν (fun y ↦ h (x⁻¹ * y) - h y)` yields the
general iterated almost-period bound (`Set.comp_inv_mul_sub_le_of_mem_pow`,
`Set.comp_neg_add_sub_le_of_mem_nsmul`).
-/

public section

open scoped Pointwise

namespace Set

/-- In a commutative monoid, the elements of `s ^ n` are the products of the multisets of `n`
elements of `s`. -/
@[to_additive /-- In an additive commutative monoid, the elements of `n • s` are the sums of the
multisets of `n` elements of `s`. -/]
theorem mem_pow_iff_exists_multiset {M : Type*} [CommMonoid M] {s : Set M} {n : ℕ} {a : M} :
    a ∈ s ^ n ↔ ∃ t : Multiset M, Multiset.card t = n ∧ (∀ x ∈ t, x ∈ s) ∧ t.prod = a := by
  constructor
  · intro ha
    induction n generalizing a with
    | zero => exact ⟨0, by simp_all⟩
    | succ n ih =>
      rw [pow_succ] at ha
      obtain ⟨b, hb, c, hc, rfl⟩ := ha
      obtain ⟨t, rfl, ht, rfl⟩ := ih hb
      exact ⟨c ::ₘ t, by simp, by simpa [hc] using ht, by simp [mul_comm]⟩
  · rintro ⟨t, rfl, ht, rfl⟩
    simpa using Set.multiset_prod_mem_multiset_prod t (fun _ ↦ s) id ht

/-- Subadditivity along pointwise powers: if `d 1 = 0`, `d (x * z) ≤ d x + d z`, and `d ≤ δ` on
`A`, then `d ≤ j • δ` on `A ^ j`. -/
@[to_additive /-- Subadditivity along pointwise multiples: if `d 0 = 0`, `d (x + z) ≤ d x + d z`,
and `d ≤ δ` on `A`, then `d ≤ j • δ` on `j • A`. -/]
theorem le_nsmul_of_mem_pow {G α : Type*} [Monoid G] [AddCommMonoid α] [Preorder α]
    [IsOrderedAddMonoid α] {d : G → α} (hd1 : d 1 = 0)
    (hdmul : ∀ x z, d (x * z) ≤ d x + d z) {A : Set G} {δ : α}
    (hA : ∀ x ∈ A, d x ≤ δ) (j : ℕ) {x : G} (hx : x ∈ A ^ j) :
    d x ≤ j • δ := by
  induction j generalizing x with
  | zero => rw [pow_zero, Set.mem_one] at hx; simp [hx, hd1]
  | succ j ih =>
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    exact ((hdmul u v).trans (add_le_add (ih hu) (hA v hv))).trans_eq (succ_nsmul δ j).symm

/-- **General iterated almost periods.** Let `ν` be a left-translation-invariant, subadditive
functional on functions `G → E` with `ν 0 = 0` (for example any left-translation-invariant norm or
`Lᵖ` seminorm). If every `x ∈ A` satisfies `ν (fun y ↦ h (x⁻¹ * y) - h y) ≤ δ`, then every
`x ∈ A ^ j` satisfies `ν (fun y ↦ h (x⁻¹ * y) - h y) ≤ j • δ`. -/
@[to_additive
/-- **General iterated almost periods (additive).** Let `ν` be a left-translation-invariant,
subadditive functional on functions `G → E` with `ν 0 = 0`. If every `x ∈ A` satisfies
`ν (fun y ↦ h (-x + y) - h y) ≤ δ`, then every `x ∈ j • A` satisfies
`ν (fun y ↦ h (-x + y) - h y) ≤ j • δ`. -/]
theorem comp_inv_mul_sub_le_of_mem_pow {G E α : Type*} [Group G] [AddGroup E]
    [AddCommMonoid α] [Preorder α] [IsOrderedAddMonoid α] {ν : (G → E) → α} (hν0 : ν 0 = 0)
    (hνadd : ∀ f g, ν (f + g) ≤ ν f + ν g)
    (hνtrans : ∀ (f : G → E) (g : G), ν (fun y ↦ f (g * y)) = ν f)
    {h : G → E} {A : Set G} {δ : α}
    (hA : ∀ x ∈ A, ν (fun y ↦ h (x⁻¹ * y) - h y) ≤ δ) (j : ℕ) {x : G} (hx : x ∈ A ^ j) :
    ν (fun y ↦ h (x⁻¹ * y) - h y) ≤ j • δ := by
  refine Set.le_nsmul_of_mem_pow (d := fun x ↦ ν (fun y ↦ h (x⁻¹ * y) - h y))
    (by simpa only [inv_one, one_mul, sub_self, Pi.zero_def] using hν0) ?_ hA j hx
  intro u v
  have heq : (fun y ↦ h ((u * v)⁻¹ * y) - h y) =
      (fun y ↦ h (v⁻¹ * (u⁻¹ * y)) - h (u⁻¹ * y)) + (fun y ↦ h (u⁻¹ * y) - h y) := by
    ext y; simp [mul_assoc]
  rw [heq]
  exact (hνadd _ _).trans_eq (by rw [hνtrans (fun y ↦ h (v⁻¹ * y) - h y) u⁻¹, add_comm])

end Set
