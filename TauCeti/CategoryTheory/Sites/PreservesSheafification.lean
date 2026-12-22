/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-!
# Functors preserving sheafification detect sheaves

Let `U : A ⥤ B` be a functor which reflects isomorphisms, composes sheaves to sheaves and preserves
sheafification for a Grothendieck topology `J`, such as the forgetful functor from modules to sets.
A presheaf `P` with values in `A` is a sheaf as soon as `P ⋙ U` is one
(`CategoryTheory.Presheaf.isSheaf_of_isSheaf_comp_of_preservesSheafification`): the sheafification
map of `P` becomes, after composing with `U`, a sheafification map between sheaves, so an
isomorphism. Unlike Mathlib's `CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp`, this needs no
limits in `A` of the size of the site.
-/

public section

open CategoryTheory

namespace CategoryTheory.Presheaf

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {A B : Type*} [Category* A]
  [Category* B] [HasWeakSheafify J A]

/-- A presheaf is a sheaf as soon as its composite with a functor which reflects isomorphisms and
preserves sheafification is one. -/
theorem isSheaf_of_isSheaf_comp_of_preservesSheafification (U : A ⥤ B) [J.HasSheafCompose U]
    [J.PreservesSheafification U] [U.ReflectsIsomorphisms] {P : Cᵒᵖ ⥤ A}
    (hP : IsSheaf J (P ⋙ U)) : IsSheaf J P := by
  -- The sheafification map of `P` becomes a sheafification map between sheaves, so an
  -- isomorphism.
  have hW : J.W (Functor.whiskerRight (toSheafify J P) U) :=
    J.W_of_preservesSheafification U _ (J.W_toSheafify P)
  have hQ : IsSheaf J (sheafify J P ⋙ U) :=
    ((sheafCompose J U).obj ((presheafToSheaf _ _).obj P)).property
  let φ : (⟨P ⋙ U, hP⟩ : Sheaf J B) ⟶ ⟨_, hQ⟩ :=
    ObjectProperty.homMk (Functor.whiskerRight (toSheafify J P) U)
  have hφ : IsIso φ := (GrothendieckTopology.W_sheafToPresheaf_map_iff_isIso _ φ).1 hW
  have hφ' : IsIso φ.hom := inferInstanceAs (IsIso ((sheafToPresheaf _ _).map φ))
  have (V : Cᵒᵖ) : IsIso ((toSheafify J P).app V) := by
    have : IsIso (U.map ((toSheafify J P).app V)) := inferInstanceAs (IsIso (φ.hom.app V))
    exact isIso_of_reflects_iso _ U
  have : IsIso (toSheafify J P) := NatIso.isIso_of_isIso_app _
  exact (isSheaf_of_iso_iff (asIso (toSheafify J P))).2 ((presheafToSheaf _ _).obj P).property

end CategoryTheory.Presheaf
