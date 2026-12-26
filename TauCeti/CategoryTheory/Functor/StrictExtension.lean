/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Whiskering

/-!
# Strict extensions of functors

If `j : P ⥤ R` is injective on objects, an isomorphism from the restriction of
a diagram on `R` to a diagram `F` on `P` can be lifted to an isomorphism on `R`.
The new diagram restricts to `F` by equality. We use `Functor.copyObj` to transport
maps along the prescribed isomorphisms on objects and the identity elsewhere.
-/

namespace CategoryTheory.Functor

variable {P R C : Type*} [Category* P] [Category* R] [Category* C]
  {j : P ⥤ R} {F : P ⥤ C} {G : R ⥤ C}

/-- Lift a natural isomorphism through restriction along a functor injective
on objects. The lifted isomorphism restricts to the prescribed one. -/
public theorem exists_strictExtension_iso (hj : Function.Injective j.obj) (e : j ⋙ G ≅ F) :
    ∃ (H : R ⥤ C) (u : G ≅ H) (h : j ⋙ H = F), isoWhiskerLeft j u ≪≫ eqToIso h = e := by
  have obj (Y : R) : ∃ (B : C) (i : G.obj Y ≅ B), ∀ (x : P) (h : j.obj x = Y),
      ∃ a : B = F.obj x, i.hom ≫ eqToHom a = eqToHom (congrArg G.obj h.symm) ≫ e.hom.app x := by
    by_cases h : ∃ x, j.obj x = Y
    · obtain ⟨x, rfl⟩ := h
      refine ⟨F.obj x, e.app x, fun y hy ↦ ?_⟩
      obtain rfl := hj hy
      exact ⟨rfl, by simp⟩
    · exact ⟨G.obj Y, Iso.refl _, fun x hx ↦ (h ⟨x, hx⟩).elim⟩
  choose B i hi using obj
  have app (x : P) : ∃ a : B (j.obj x) = F.obj x,
      (i (j.obj x)).hom ≫ eqToHom a = e.hom.app x := by
    simpa using hi (j.obj x) x rfl
  choose a ha using app
  let u := G.isoCopyObj B i
  have h : j ⋙ G.copyObj B i = F := by
    refine ext_of_iso ((isoWhiskerLeft j u).symm ≪≫ e) a fun x ↦ ?_
    change (i (j.obj x)).inv ≫ e.hom.app x = eqToHom (a x)
    rw [← ha x, Iso.inv_hom_id_assoc]
  refine ⟨_, u, h, Iso.ext (NatTrans.ext (funext fun x ↦ ?_))⟩
  rw [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  exact ha x

/-- An extension up to isomorphism along a functor injective on objects is
isomorphic to a strict extension. -/
public theorem exists_strictExtension (hj : Function.Injective j.obj) (e : j ⋙ G ≅ F) :
    ∃ (H : R ⥤ C) (_ : G ≅ H), j ⋙ H = F := by
  obtain ⟨H, u, h, _⟩ := exists_strictExtension_iso hj e
  exact ⟨H, u, h⟩

end CategoryTheory.Functor
