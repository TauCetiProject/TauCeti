/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Basic

/-!
# Invariance of cartesianizations under isomorphism

A natural isomorphism between diagrams on the shape transports both
the pointwise universal property and preservation of exact squares.
-/

public section

universe u v w

namespace CategoryTheory.Cartesianization

open Shape

variable {P : Type u} [PartialOrder P] [OrderTop P] {C : Type v} [Category.{w} C]
    {G H : Shape P ⥤ C} {U : Shape P}

lemma IsLimitAt.of_iso (h : IsLimitAt G U) (e : G ≅ H) : IsLimitAt H U := by
  refine isLimitAt_iff.mpr fun T a ha ↦ ?_
  obtain ⟨l, hl, hu⟩ := isLimitAt_iff.mp h T
    (fun x hx ↦ a x hx ≫ e.inv.app (principal P x)) (by
      intro x y hx hy hxy
      rw [Category.assoc, ← e.inv.naturality, ← Category.assoc, ha x y hx hy hxy])
  refine ⟨l ≫ e.hom.app U, fun x hx ↦ ?_, fun l' hl' ↦ ?_⟩
  · rw [Category.assoc, ← e.hom.naturality, ← Category.assoc, hl, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id]
  · apply (Iso.eq_comp_inv (e.symm.app U)).mpr
    apply hu
    intro x hx
    change (l' ≫ e.inv.app U) ≫ _ = _
    rw [Category.assoc, ← e.inv.naturality, ← Category.assoc, hl']

lemma IsCartesianization.of_iso (h : IsCartesianization G) (e : G ≅ H) :
    IsCartesianization H := fun U ↦ (h U).of_iso e

lemma IsExact.of_iso (h : IsExact G) (e : G ≅ H) : IsExact H := by
  intro U V
  exact (h U V).of_iso (e.app _) (e.app _) (e.app _) (e.app _)
    (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _)

end CategoryTheory.Cartesianization
