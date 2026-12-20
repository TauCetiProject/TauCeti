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

For any family in the domain of a lower adjoint, its image is order isomorphic to
the family of closures. Both directions are the original adjoints. Taking the dual of
the codomain specializes this to an antitone correspondence.
-/

public section

open OrderDual

namespace GaloisConnection

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

section

variable {l : α → β} {u : β → α} (gc : GaloisConnection l u)
  {s t : Set α} (h : (u ∘ l) '' s = t)

/-- The upper adjoint identifies the image of a family under the lower adjoint
with the family of closures. -/
def orderIsoImage : (l '' s) ≃o t where
  toFun x := ⟨u x.val, by
    obtain ⟨a, ha, e⟩ := x.property
    rw [← h]
    exact ⟨a, ha, congrArg u e⟩⟩
  invFun y := ⟨l y.val, by
    obtain ⟨a, ha, e⟩ := h.ge y.property
    exact ⟨a, ha, (gc.l_u_l_eq_l a).symm.trans (congrArg l e)⟩⟩
  left_inv := by
    rintro ⟨_, a, _, rfl⟩
    exact Subtype.ext (gc.l_u_l_eq_l a)
  right_inv y := by
    obtain ⟨a, _, e⟩ := h.ge y.property
    exact Subtype.ext ((congrArg (u ∘ l) e.symm).trans ((gc.u_l_u_eq_u (l a)).trans e))
  map_rel_iff' := by
    rintro ⟨_, a, _, rfl⟩ y
    exact ⟨fun hxy ↦ gc.l_le (le_trans (gc.le_u_l a) hxy), fun hxy ↦ gc.monotone_u hxy⟩

@[simp]
theorem orderIsoImage_apply (x : l '' s) :
    (gc.orderIsoImage h x).val = u x.val := (rfl)

@[simp]
theorem orderIsoImage_symm_apply (y : t) :
    ((gc.orderIsoImage h).symm y).val = l y.val := (rfl)

end

variable {f : α → β} {g : β → α} (gc : GaloisConnection (toDual ∘ f) (g ∘ ofDual))
  {s t : Set α} (h : (g ∘ f) '' s = t)

/-- The image of an antitone correspondence carries the reverse order. -/
def orderIsoDualImage : (f '' s)ᵒᵈ ≃o t :=
  -- Dualizing the image subtype or taking the subtype of the dual image gives the
  -- same carrier and reversed order. In the composite, `ofDual` cancels `toDual`,
  -- so the same image equality supplies the closure hypothesis.
  gc.orderIsoImage (s := s) h

@[simp]
theorem orderIsoDualImage_apply (x : (f '' s)ᵒᵈ) :
    (gc.orderIsoDualImage h x).val = g (ofDual x).val := by
  unfold orderIsoDualImage
  exact (gc.orderIsoImage_apply (s := s) h
    ⟨toDual (ofDual x).val, (ofDual x).property⟩).trans (congrArg g (ofDual_toDual _))

@[simp]
theorem orderIsoDualImage_symm_apply (y : t) :
    (ofDual ((gc.orderIsoDualImage h).symm y)).val = f y.val := by
  unfold orderIsoDualImage
  exact (congrArg ofDual (gc.orderIsoImage_symm_apply (s := s) h y)).trans (ofDual_toDual _)

end GaloisConnection
