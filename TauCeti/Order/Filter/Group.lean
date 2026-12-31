/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Order.Filter.Defs

import Mathlib.Order.Filter.Basic

/-!
# Eventual inequalities in ordered groups and monoids

Pointwise inversion in an ordered group (respectively negation in an ordered additive group)
reverses eventual inequalities along a filter (`Filter.EventuallyLE.inv` and
`Filter.EventuallyLE.neg`).

An eventual upper bound for a sum of two nonnegative families, on a set of indices, bounds each of
them (`Filter.Eventually.forall_mem_le_and_forall_mem_le_of_add_le`), and likewise for a product of
two families that are at least one
(`Filter.Eventually.forall_mem_le_and_forall_mem_le_of_mul_le`).
-/

public section

namespace Filter.EventuallyLE

variable {α β : Type*} [Group β] [LE β] [MulLeftMono β] [MulRightMono β]
  {l : Filter α} {f g : α → β}

/-- Inversion reverses eventual pointwise inequalities along a filter. -/
@[to_additive (attr := gcongr)
  /-- Negation reverses eventual pointwise inequalities along a filter. -/]
theorem inv (h : f ≤ᶠ[l] g) : g⁻¹ ≤ᶠ[l] f⁻¹ :=
  h.mono fun _ ↦ inv_le_inv_iff.mpr

end Filter.EventuallyLE

/-- If the product of two families that are at least one is eventually bounded on a set of indices,
then so is each of the two families, by the same bound. -/
@[to_additive
  /-- If the sum of two nonnegative families is eventually bounded on a set of indices, then so is
  each of the two families, by the same bound. -/]
theorem Filter.Eventually.forall_mem_le_and_forall_mem_le_of_mul_le {α ι M : Type*}
    [MulOneClass M] [Preorder M] [MulLeftMono M] [MulRightMono M] {l : Filter α} {s : Set ι}
    {f g b : α → ι → M} (h : ∀ᶠ a in l, ∀ i ∈ s, f a i * g a i ≤ b a i)
    (hf : ∀ a i, 1 ≤ f a i) (hg : ∀ a i, 1 ≤ g a i) :
    (∀ᶠ a in l, ∀ i ∈ s, f a i ≤ b a i) ∧ ∀ᶠ a in l, ∀ i ∈ s, g a i ≤ b a i :=
  ⟨h.mono fun _ h i hi ↦ le_of_mul_le_of_one_le_left (h i hi) (hg _ _),
    h.mono fun _ h i hi ↦ le_of_mul_le_of_one_le_right (h i hi) (hf _ _)⟩
