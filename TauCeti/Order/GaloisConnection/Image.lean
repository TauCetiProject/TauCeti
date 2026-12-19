/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.Set.Image

/-!
# Restricting a Galois connection to an image

For a Galois connection between a partial order and the dual of another, the image of
a family under the lower adjoint, ordered by reverse inclusion when the elements are sets,
is order isomorphic to the family of closures. Both directions are the original adjoints.
-/

public section

open OrderDual

namespace GaloisConnection

variable {α β : Type*} [PartialOrder α] [PartialOrder β] {f : α → β} {g : β → α}
  (gc : GaloisConnection (toDual ∘ f) (g ∘ ofDual))
  {s t : Set α} (h : (g ∘ f) '' s = t)

/-- Restrict an antitone Galois correspondence to the image of a family and the
corresponding family of closures. The latter can be given by any characterization `h`. -/
def orderIsoDualImage : (f '' s)ᵒᵈ ≃o t where
  toFun x := ⟨g (ofDual x).val, by
    obtain ⟨a, ha, e⟩ := (ofDual x).property
    rw [← h]
    exact ⟨a, ha, congrArg g e⟩⟩
  invFun y := toDual ⟨f y.val, by
    obtain ⟨a, ha, e⟩ := h.ge y.property
    exact ⟨a, ha, (congrArg f e.symm).trans (congrArg ofDual (gc.l_u_l_eq_l a)) |>.symm⟩⟩
  left_inv x := by
    apply ofDual.injective
    apply Subtype.ext
    -- Expose the underlying value before rewriting by its image witness.
    change f (g (ofDual x).val) = (ofDual x).val
    obtain ⟨a, _, e⟩ := (ofDual x).property
    rw [← e]
    exact congrArg ofDual (gc.l_u_l_eq_l a)
  right_inv y := by
    apply Subtype.ext
    -- Remove the subtype projections so the witness can rewrite both occurrences.
    change g (f y.val) = y.val
    obtain ⟨a, _, e⟩ := h.ge y.property
    rw [← e]
    exact gc.u_l_u_eq_u (toDual (f a))
  map_rel_iff' := by
    intro x y
    -- Compare in the ambient dual order, where the adjunction applies directly.
    change g (ofDual x).val ≤ g (ofDual y).val ↔ toDual (ofDual x).val ≤ toDual (ofDual y).val
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ gc.monotone_u hxy⟩
    obtain ⟨a, _, e⟩ := (ofDual x).property
    rw [← e] at hxy ⊢
    exact gc.l_le (le_trans (gc.le_u_l a) hxy)

@[simp]
theorem orderIsoDualImage_apply (x : (f '' s)ᵒᵈ) :
    (gc.orderIsoDualImage h x).val = g (ofDual x).val := (rfl)

@[simp]
theorem orderIsoDualImage_symm_apply (y : t) :
    (ofDual ((gc.orderIsoDualImage h).symm y)).val = f y.val := (rfl)

end GaloisConnection
