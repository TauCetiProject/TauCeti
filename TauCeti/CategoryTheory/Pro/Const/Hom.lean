/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pro.Reindex
public import Mathlib.CategoryTheory.Limits.Final.Type
public import Mathlib.CategoryTheory.Limits.Types.Yoneda

/-!
# Maps from constant pro-objects

Maps from a constant pro-object to a cofiltered presentation are compatible families
of maps to its stages. This packages the presentation's limit property together with
the fully faithful constant-object embedding, and is natural in level maps and reindexing.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti.Pro

universe v u

variable {C : Type u} [Category.{v} C]
  {I J : Type v} [SmallCategory I] [IsCofiltered I] [SmallCategory J] [IsCofiltered J]

/-- Maps from a constant pro-object are compatible families of maps to the stages. -/
def constHomEquiv (X : C) (F : I ⥤ C) :
    (const.obj X ⟶ mk F) ≃ (F ⋙ coyoneda.obj (op X)).sections :=
  (mkConeIsLimit F).homEquiv.trans
    ((Iso.homCongr (Functor.constComp I X const).symm (Iso.refl _)).trans
      (((Functor.FullyFaithful.ofFullyFaithful const).whiskeringRight I).homEquiv.symm.trans
        (compCoyonedaSectionsEquiv F X).symm))

/-- The stage coordinate of a map from a constant pro-object. -/
-- Keep this unfolding explicit so simp uses the naturality rules for sections instead.
theorem constHomEquiv_apply_val (X : C) (F : I ⥤ C) (p : const.obj X ⟶ mk F) (i : I) :
    (constHomEquiv X F p).val i = const.preimage (p ≫ π F i) := by
  -- Compute the component: the constant-functor comparison contributes only identities.
  change const.preimage (𝟙 _ ≫ (p ≫ π F i) ≫ 𝟙 _) = _
  simp

/-- The map constructed from a compatible family has the prescribed stage projections. -/
@[reassoc (attr := simp)]
theorem constHomEquiv_symm_π (X : C) (F : I ⥤ C)
    (x : (F ⋙ coyoneda.obj (op X)).sections) (i : I) :
    (constHomEquiv X F).symm x ≫ π F i = const.map (x.val i) := by
  have h := congrArg const.map
    (constHomEquiv_apply_val X F ((constHomEquiv X F).symm x) i)
  simpa using h.symm

/-- Level maps act by postcomposition on the coordinates of a map from a constant object. -/
@[simp]
theorem constHomEquiv_lim_map (X : C) {F G : I ⥤ C} (a : F ⟶ G)
    (p : const.obj X ⟶ mk F) (i : I) :
    (constHomEquiv X G (p ≫ lim.map a)).val i =
      (constHomEquiv X F p).val i ≫ a.app i := by
  apply const.map_injective
  simp [constHomEquiv_apply_val]

/-- Reindexing restricts the compatible family of stage maps. -/
@[simp]
theorem constHomEquiv_reindex (X : C) (H : J ⥤ I) (F : I ⥤ C)
    (p : const.obj X ⟶ mk F) :
    constHomEquiv X (H ⋙ F) (p ≫ reindex H F) =
      H.sectionsPrecomp (constHomEquiv X F p) := by
  ext j
  apply const.map_injective
  simp [constHomEquiv_apply_val]

/-- A constant presentation gives the same ordinary map at every stage. -/
@[simp]
theorem constHomEquiv_const {X Y : C} (p : X ⟶ Y) (i : I) :
    (constHomEquiv X ((Functor.const I).obj Y)
      (const.map p ≫ (mkConstIso Y).inv)).val i = p := by
  apply const.map_injective
  simp [constHomEquiv_apply_val, π_const]

end TauCeti.Pro
