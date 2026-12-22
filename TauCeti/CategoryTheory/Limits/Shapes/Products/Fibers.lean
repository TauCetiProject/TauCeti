/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Products regrouped along the fibres of a map

Let `p : β → α` be a map of index types, and let `q b : f (p b) ⟶ g b` be morphisms. Mathlib's
`CategoryTheory.Limits.Pi.map' p q : ∏ᶜ f ⟶ ∏ᶜ g` has factor `q b` at `b`, so it groups the
factors of the target along the fibres of `p`. This file shows that it is an isomorphism as soon
as, for every `a`, the map `f a ⟶ ∏_{p b = a} g b` with components `q b` is one
(`CategoryTheory.Limits.Pi.isIso_map'_of_isIso_lift`).

For a sheaf and a refinement of families of opens in which the members over each open are pairwise
disjoint and cover it, the factors of the map of Čech complexes are of this form, with each
grouped map the identification of the sections over a disjoint union with the product of the
sections over the pieces.
-/

public section

namespace CategoryTheory.Limits.Pi

/-- **Products regrouped along the fibres of a map.** The map `Pi.map' p q : ∏ᶜ f ⟶ ∏ᶜ g` is an
isomorphism if for every `a`, the map `f a ⟶ ∏_{p b = a} g b` with components `q b` is one. -/
theorem isIso_map'_of_isIso_lift {C : Type*} [Category* C] {α β : Type*} {f : α → C}
    {g : β → C} [HasProduct f] [HasProduct g] (p : β → α)
    [∀ a, HasProduct fun b : {b // p b = a} ↦ g b.val] (q : ∀ b, f (p b) ⟶ g b)
    (h : ∀ a, IsIso (Pi.lift fun b : {b // p b = a} ↦
      eqToHom (congrArg f b.property.symm) ≫ q b.val)) :
    IsIso (Pi.map' p q) := by
  -- the inverse regroups the factors of `∏ᶜ g` by fibres and inverts each grouped map
  refine ⟨Pi.lift fun a ↦ (Pi.lift fun b : {b // p b = a} ↦ Pi.π g b.val) ≫
    inv (Pi.lift fun b : {b // p b = a} ↦ eqToHom (congrArg f b.property.symm) ≫ q b.val), ?_,
    ?_⟩
  · refine Pi.hom_ext _ _ fun a ↦ ?_
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp, ← Category.assoc, IsIso.comp_inv_eq]
    refine Pi.hom_ext _ _ fun ⟨b, hb⟩ ↦ ?_
    subst hb
    simp
  · refine Pi.hom_ext _ _ fun b ↦ ?_
    have hb := Pi.lift_comp_π
      (fun b' : {b' // p b' = p b} ↦ eqToHom (congrArg f b'.property.symm) ≫ q b'.val) ⟨b, rfl⟩
    rw [eqToHom_refl, Category.id_comp] at hb
    rw [Category.assoc, Pi.map'_comp_π, Pi.lift_comp_π_assoc, Category.assoc, ← hb,
      IsIso.inv_hom_id_assoc, Pi.lift_comp_π, Category.id_comp]

end CategoryTheory.Limits.Pi
