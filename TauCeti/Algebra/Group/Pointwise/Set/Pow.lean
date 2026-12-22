/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Monoid.Defs

/-!
# Subadditive bounds along pointwise powers of sets

If a function `d : G → α` into an ordered commutative monoid satisfies `d 1 = 0` and
`d (x * z) ≤ d x + d z`, and is bounded by `δ` on a set `A ⊆ G`, then it is bounded by `j • δ`
on the pointwise power `A ^ j`.
-/

public section

open scoped Pointwise

namespace Set

/-- Subadditivity along pointwise powers: if `d 1 = 0`, `d (x * z) ≤ d x + d z`, and `d ≤ δ` on
`A`, then `d ≤ j • δ` on `A ^ j`. -/
@[to_additive /-- Subadditivity along pointwise multiples: if `d 0 = 0`, `d (x + z) ≤ d x + d z`,
and `d ≤ δ` on `A`, then `d ≤ j • δ` on `j • A`. -/]
theorem le_nsmul_of_mem_pow {G α : Type*} [Monoid G] [AddCommMonoid α] [PartialOrder α]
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

end Set
