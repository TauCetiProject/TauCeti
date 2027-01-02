/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Hom.Basic

/-!
# Bounds of sublevel sets of order embeddings

Let `f : β ↪o α` be an order embedding and `x : α`. If `x` is the least upper bound of the values
of `f` below it, then the upper bounds of `{y | f y ≤ x}` are exactly the `y` with `x ≤ f y`, and
dually. These are the two polar identities that make `{y | f y ≤ x}` and `{y | x ≤ f y}` the two
sides of a Dedekind cut of `β`.

In a complete linear order, the hypothesis holds at every `x` as soon as every half-open interval
`(a, b]` with `a < b` contains some `f y`, and dually with `[a, b)`. In particular it holds when the
values of `f` are order-dense, every open interval `(a, b)` with `a < b` containing some `f y`.
Order-dense values also determine the ends of the order: `f` sends the least element of `β`, if
there is one, to the least element of `α`.

## Main results

* `OrderEmbedding.upperBounds_setOfPred_apply_le`: `upperBounds {y | f y ≤ x} = {y | x ≤ f y}`.
* `OrderEmbedding.lowerBounds_setOfPred_le_apply`: `lowerBounds {y | x ≤ f y} = {y | f y ≤ x}`.
* `OrderEmbedding.sSup_image_setOfPred_apply_le`: `sSup (f '' {y | f y ≤ x}) = x` in a complete
  linear order when every interval `(a, b]` with `a < b` contains a value of `f`, and the dual
  `OrderEmbedding.sInf_image_setOfPred_le_apply` for intervals `[a, b)`;
  `OrderEmbedding.sSup_image_setOfPred_apply_le_of_forall_lt` and
  `OrderEmbedding.sInf_image_setOfPred_le_apply_of_forall_lt` are the forms for values of `f` that
  are order-dense, meeting every open interval `(a, b)` with `a < b`.
* `OrderEmbedding.isBot_apply_iff_of_forall_lt`, `OrderEmbedding.isTop_apply_iff_of_forall_lt`:
  if the values of `f` are order-dense, `f y` is a least or a greatest element exactly when `y` is.

## References

* The polar identities generalise Mathlib's `EReal.upperBounds_setOfPred_ratCast_le` and
  `EReal.lowerBounds_setOfPred_le_ratCast` (`Mathlib/Data/EReal/DedekindCut.lean`, by Eric Paul
  and Violeta Hernández Palacios), the case of the rationals inside the extended reals.
-/

public section

open Set

namespace OrderEmbedding

variable {α β : Type*}

section Preorder

variable [Preorder α] [Preorder β]

/-- If `x` is the least upper bound of the values of `f` below it, the upper bounds of
`{y | f y ≤ x}` are exactly the `y` with `x ≤ f y`. -/
theorem upperBounds_setOfPred_apply_le (f : β ↪o α) {x : α}
    (hx : IsLUB (f '' {y | f y ≤ x}) x) :
    upperBounds {y | f y ≤ x} = {y | x ≤ f y} := by
  ext y
  refine ⟨fun h ↦ hx.2 ?_, fun h z hz ↦ f.le_iff_le.1 (le_trans hz h)⟩
  rintro _ ⟨z, hz, rfl⟩
  exact f.le_iff_le.2 (h hz)

/-- The dual of `OrderEmbedding.upperBounds_setOfPred_apply_le`: if `x` is the greatest lower
bound of the values of `f` above it, the lower bounds of `{y | x ≤ f y}` are exactly the `y` with
`f y ≤ x`. -/
theorem lowerBounds_setOfPred_le_apply (f : β ↪o α) {x : α}
    (hx : IsGLB (f '' {y | x ≤ f y}) x) :
    lowerBounds {y | x ≤ f y} = {y | f y ≤ x} :=
  upperBounds_setOfPred_apply_le (α := αᵒᵈ) (β := βᵒᵈ) f.dual hx

end Preorder

section LinearOrder

variable [LinearOrder α] [Preorder β]

/-- If the values of `f` are order-dense in a linear order, every interval `(a, b)` with `a < b`
containing some `f y`, then `f y` is a least element exactly when `y` is. -/
theorem isBot_apply_iff_of_forall_lt (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) {y : β} : IsBot (f y) ↔ IsBot y := by
  refine ⟨fun h z ↦ f.le_iff_le.1 (h (f z)), fun h x ↦ le_of_not_gt fun hx ↦ ?_⟩
  obtain ⟨z, -, hz⟩ := hf x (f y) hx
  exact (f.lt_iff_lt.1 hz).not_ge (h z)

/-- If the values of `f` are order-dense in a linear order, every interval `(a, b)` with `a < b`
containing some `f y`, then `f y` is a greatest element exactly when `y` is. -/
theorem isTop_apply_iff_of_forall_lt (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) {y : β} : IsTop (f y) ↔ IsTop y :=
  isBot_apply_iff_of_forall_lt (α := αᵒᵈ) (β := βᵒᵈ) f.dual
    (fun a b hab ↦ let ⟨z, hbz, hza⟩ := hf b a hab; ⟨z, hza, hbz⟩)

end LinearOrder

section CompleteLinearOrder

variable [CompleteLinearOrder α] [Preorder β]

/-- If every interval `(a, b]` of a complete linear order with `a < b` contains a value of `f`,
then every `x` is the supremum of the values of `f` below it. -/
theorem sSup_image_setOfPred_apply_le (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y ≤ b) (x : α) :
    sSup (f '' {y | f y ≤ x}) = x := by
  refine le_antisymm (sSup_le ?_) (le_of_forall_lt fun c hc ↦ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    exact hy
  · obtain ⟨y, hcy, hyx⟩ := hf c x hc
    exact hcy.trans_le (le_sSup ⟨y, hyx, rfl⟩)

/-- The dual of `OrderEmbedding.sSup_image_setOfPred_apply_le`: if every interval `[a, b)` of a
complete linear order with `a < b` contains a value of `f`, then every `x` is the infimum of the
values of `f` above it. -/
theorem sInf_image_setOfPred_le_apply (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a ≤ f y ∧ f y < b) (x : α) :
    sInf (f '' {y | x ≤ f y}) = x :=
  sSup_image_setOfPred_apply_le (α := αᵒᵈ) (β := βᵒᵈ) f.dual
    (fun a b hab ↦ let ⟨y, hby, hya⟩ := hf b a hab; ⟨y, hya, hby⟩) x

/-- If the values of `f` are order-dense in a complete linear order, every interval `(a, b)` with
`a < b` containing some `f y`, then every `x` is the supremum of the values of `f` below it. -/
theorem sSup_image_setOfPred_apply_le_of_forall_lt (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) (x : α) :
    sSup (f '' {y | f y ≤ x}) = x :=
  f.sSup_image_setOfPred_apply_le (fun a b hab ↦ (hf a b hab).imp fun _ h ↦ ⟨h.1, h.2.le⟩) x

/-- If the values of `f` are order-dense in a complete linear order, every interval `(a, b)` with
`a < b` containing some `f y`, then every `x` is the infimum of the values of `f` above it. -/
theorem sInf_image_setOfPred_le_apply_of_forall_lt (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) (x : α) :
    sInf (f '' {y | x ≤ f y}) = x :=
  f.sInf_image_setOfPred_le_apply (fun a b hab ↦ (hf a b hab).imp fun _ h ↦ ⟨h.1.le, h.2⟩) x

end CompleteLinearOrder

end OrderEmbedding
