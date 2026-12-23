/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bounding individual excesses by their total

For finite families in an ordered additive monoid with a top element, termwise lower bounds
with finite sum let one bound each individual excess by the total excess. In the other direction,
a finite sum in `WithTop β` drops strictly when no term grows, the old terms are finite and one
term drops.

## Main results

* `Finset.le_add_of_sum_le_sum_add`: a total excess bound controls each individual excess.
* `Finset.sum_lt_sum_of_ne_top`: strict monotonicity of finite sums in `WithTop β`.

## Provenance

`Finset.le_add_of_sum_le_sum_add` adapts `New.Selmer.le_add_of_sum_le_sum_add` in
`src/New/Congruences/Selmer/RootsOfUnity.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalizing from extended nonnegative reals to `WithTop Γ`
and from a whole finite type to a finite set. `Finset.sum_lt_sum_of_ne_top` is adapted from
`New.Selmer.sum_lt_sum_of_ne_top` in `src/New/Congruences/Selmer/Descent.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC).

## References

The argument uses cancellation of finite sums in an ordered additive monoid; no separate
literature source is used.
-/

public section

namespace Finset

/-- If every term of `a` is at least its counterpart in `b`, and the sum of `a` exceeds the
finite sum of `b` by at most `c`, then each individual excess is at most `c`. -/
theorem le_add_of_sum_le_sum_add {ι Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [AddLeftReflectLE Γ] (s : Finset ι) {a b : ι → WithTop Γ}
    {c : WithTop Γ} (hba : ∀ i ∈ s, b i ≤ a i) (hb : ∑ i ∈ s, b i ≠ ⊤)
    (hsum : ∑ i ∈ s, a i ≤ ∑ i ∈ s, b i + c) (i : ι) (hi : i ∈ s) : a i ≤ b i + c := by
  classical
  have hfin : ∑ k ∈ s.erase i, b k ≠ ⊤ :=
    WithTop.sum_ne_top.2 fun k hk ↦ WithTop.sum_ne_top.1 hb k (mem_erase.1 hk).2
  rw [← sum_erase_add _ _ hi, ← sum_erase_add _ _ hi] at hsum
  have H := (add_le_add (sum_le_sum fun k hk ↦ hba k (mem_erase.1 hk).2) (le_refl (a i))).trans
    hsum
  rw [add_assoc, WithTop.add_le_add_iff_left hfin] at H
  exact H

/-- A finite sum in `WithTop β` drops when no term grows, the old terms are finite, and one term
drops. -/
theorem sum_lt_sum_of_ne_top {α β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedCancelAddMonoid β] {s : Finset α} {f g : α → WithTop β}
    (hle : ∀ a ∈ s, f a ≤ g a) (hfin : ∀ a ∈ s, g a ≠ ⊤) {b : α} (hb : b ∈ s)
    (hlt : f b < g b) : ∑ a ∈ s, f a < ∑ a ∈ s, g a := by
  classical
  have hrest : ∑ a ∈ s.erase b, f a ≤ ∑ a ∈ s.erase b, g a :=
    sum_le_sum fun a ha ↦ hle a (mem_of_mem_erase ha)
  rw [← add_sum_erase s f hb, ← add_sum_erase s g hb]
  refine WithTop.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ?_ hrest) hlt hrest
  exact WithTop.sum_ne_top.2 fun a ha ↦ hfin a (mem_of_mem_erase ha)

end Finset
