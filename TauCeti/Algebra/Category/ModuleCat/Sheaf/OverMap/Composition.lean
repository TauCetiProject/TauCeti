/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.Carrier

/-!
# Composition and identity for restriction to slices

Restriction of module sheaves along a map of slices uses the induced map of
coefficient sheaves. The comparison for a composite or an identity respects
these coefficient maps. Given left adjoints to the restrictions, taking mates
gives the corresponding comparisons for extension by zero.

## Main results

* `CategoryTheory.Sheaf.overMapCompIso` and `CategoryTheory.Sheaf.overMapIdIso`
  compare the restriction functors.
* `CategoryTheory.Sheaf.overMapRestrictionSquareIso` compares the two composite restrictions
  around a commutative square.
* `CategoryTheory.Sheaf.overMapExtensionByZeroCompIso` and
  `CategoryTheory.Sheaf.overMapExtensionByZeroIdIso` compare the given left adjoints.
* `CategoryTheory.Sheaf.overMapExtensionByZeroCompIso_unit` and
  `CategoryTheory.Sheaf.overMapExtensionByZeroIdIso_unit` compute the transposes.

## References

* P. Scholze, *Étale cohomology of diamonds*, 2017, Definition/Proposition 19.1.
* `SheafOfModules.pushforwardComp`, `SheafOfModules.pushforwardCongr₂` and
  `CategoryTheory.Adjunction.leftAdjointCompIso` in Mathlib.
-/

public section

open CategoryTheory SheafOfModules

namespace CategoryTheory.Sheaf

universe u v u₁ v₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) {X Y Z : C}

/-- Restricting along `g` and then along `f` agrees with restriction along `f ≫ g`. -/
noncomputable def overMapCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    overMap.{v} R g ⋙ overMap R f ≅ overMap R (f ≫ g) := by
  have := Functor.isContinuous_comp (Over.map f) (Over.map g) (J.over X) (J.over Y) (J.over Z)
  refine pushforwardComp _ _ ≪≫ pushforwardCongr₂ _ (Over.mapComp f g) ?_
  ext : 2
  funext U
  -- On the underlying object of the slice, the two coefficient maps and
  -- the component of the comparison all act by identities.
  change (𝟙 _ ≫ 𝟙 _) ≫ R.obj.map (𝟙 (Opposite.op U.unop.left)) = 𝟙 _
  simp

/-- Restriction along the identity is naturally isomorphic to the identity functor. -/
noncomputable def overMapIdIso (X : C) :
    overMap.{v} R (𝟙 X) ≅ 𝟭 _ := by
  refine pushforwardCongr₂ _ (Over.mapId X).symm ?_ ≪≫ pushforwardId _
  ext : 2
  funext U
  -- The inverse comparison acts by the identity on the underlying object.
  change 𝟙 _ ≫ R.obj.map (𝟙 (Opposite.op U.unop.left)) = 𝟙 _
  simp

/-- Restricting to a slice takes sections on the corresponding object of the larger slice. -/
@[defeq, simp]
theorem overMap_obj_val_obj_carrier (f : X ⟶ Y)
    (M : SheafOfModules.{v} (R.over Y)) (U : (Over X)ᵒᵖ) :
    (↑(((overMap R f).obj M).val.obj U) : Type v) =
      ↑(M.val.obj (Opposite.op ((Over.map f).obj U.unop))) :=
  rfl

/-- Restriction of scalars along a slice morphism preserves the type of sections.
We register only this specialization for `simp` because rewriting arbitrary carriers
can prevent the simplification of maps and scalar actions on ordinary modules. -/
@[defeq, simp]
theorem over_restrictScalars_obj_carrier {V W : (Over Z)ᵒᵖ} (i : V ⟶ W)
    (M : SheafOfModules.{v} (R.over Z)) :
    (↑((ModuleCat.restrictScalars ((R.over Z).obj.map i).hom).obj (M.val.obj W)) : Type v) =
      ↑(M.val.obj W) :=
  ModuleCat.restrictScalars_obj_carrier ((R.over Z).obj.map i).hom (M.val.obj W)

/-- The hom of the composition comparison on sections. -/
@[simp]
theorem overMapCompIso_hom_app_val_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : SheafOfModules.{v} (R.over Z)) (U : (Over X)ᵒᵖ)
    (x : M.val.obj (Opposite.op ((Over.map f ⋙ Over.map g).obj U.unop))) :
    dsimp% ((overMapCompIso R f g).hom.app M).val.app U x =
      M.val.map ((Over.mapComp f g).hom.app U.unop).op x := by
  unfold overMapCompIso
  rfl

/-- The inverse of the composition comparison on sections. -/
@[simp]
theorem overMapCompIso_inv_app_val_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : SheafOfModules.{v} (R.over Z)) (U : (Over X)ᵒᵖ)
    (x : M.val.obj (Opposite.op ((Over.map (f ≫ g)).obj U.unop))) :
    dsimp% ((overMapCompIso R f g).inv.app M).val.app U x =
      M.val.map ((Over.mapComp f g).inv.app U.unop).op x := by
  unfold overMapCompIso
  rfl

/-- A commutative square `fst ≫ f = snd ≫ g` identifies restriction along `f` then `fst`
with restriction along `g` then `snd`. -/
noncomputable def overMapRestrictionSquareIso {P : C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : fst ≫ f = snd ≫ g) :
    overMap.{v} R f ⋙ overMap R fst ≅ overMap R g ⋙ overMap R snd :=
  overMapCompIso R fst f ≪≫ eqToIso (congrArg (overMap.{v} R) w) ≪≫
    (overMapCompIso R snd g).symm

/-- The restriction square isomorphism is the composition comparison of `fst` and `f`, transported
along the square, followed by the inverse comparison of `snd` and `g`. -/
theorem overMapRestrictionSquareIso_def {P : C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : fst ≫ f = snd ≫ g) :
    overMapRestrictionSquareIso.{u, v} R w =
      overMapCompIso R fst f ≪≫ eqToIso (congrArg (overMap.{v} R) w) ≪≫
        (overMapCompIso R snd g).symm :=
  (rfl)

/-- On sections, transport of restriction along an equality of morphisms is the presheaf
restriction map of the induced comparison of slice functors. -/
private theorem eqToHom_overMap_app_val_app {k k' : X ⟶ Z} (e : k = k')
    (M : SheafOfModules.{v} (R.over Z)) (U : (Over X)ᵒᵖ)
    (x : M.val.obj (Opposite.op ((Over.map k).obj U.unop))) :
    ((eqToHom (congrArg (overMap.{v} R) e)).app M).val.app U x =
      M.val.presheaf.map ((Over.mapCongr k' k e.symm).hom.app U.unop).op x := by
  subst e
  rw [eqToHom_refl, Over.mapCongr_rfl]
  -- Both sides are now components of identity transformations; the left one fixes `x`.
  exact (ConcreteCategory.congr_hom (M.val.presheaf.map_id _) x).symm

/-- The hom of the restriction square isomorphism on sections. -/
@[simp]
theorem overMapRestrictionSquareIso_hom_app_val_app {P : C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : fst ≫ f = snd ≫ g)
    (M : SheafOfModules.{v} (R.over Z)) (U : (Over P)ᵒᵖ)
    (x : M.val.obj (Opposite.op ((Over.map fst ⋙ Over.map f).obj U.unop))) :
    (dsimp% ((overMapRestrictionSquareIso R w).hom.app M).val.app U x) =
      M.val.map ((Over.mapComp snd g).inv.app U.unop ≫
        (Over.mapCongr (snd ≫ g) (fst ≫ f) w.symm).hom.app U.unop ≫
        (Over.mapComp fst f).hom.app U.unop).op x := by
  -- The action of `M` on sections is that of its underlying presheaf of abelian groups.
  change _ = M.val.presheaf.map _ x
  rw [overMapRestrictionSquareIso_def, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  -- By definition, the hom of the composite isomorphism applies its three components
  -- successively to a section, so each formula rewrites the outermost remaining component.
  refine (overMapCompIso_inv_app_val_app R snd g M U _).trans (congrArg _ ?_)
  refine (eqToHom_overMap_app_val_app R w M U _).trans (congrArg _ ?_)
  exact overMapCompIso_hom_app_val_app R fst f M U x

/-- The inverse of the restriction square isomorphism on sections. -/
@[simp]
theorem overMapRestrictionSquareIso_inv_app_val_app {P : C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : fst ≫ f = snd ≫ g)
    (M : SheafOfModules.{v} (R.over Z)) (U : (Over P)ᵒᵖ)
    (x : M.val.obj (Opposite.op ((Over.map snd ⋙ Over.map g).obj U.unop))) :
    (dsimp% ((overMapRestrictionSquareIso R w).inv.app M).val.app U x) =
      M.val.map ((Over.mapComp fst f).inv.app U.unop ≫
        (Over.mapCongr (fst ≫ f) (snd ≫ g) w).hom.app U.unop ≫
        (Over.mapComp snd g).hom.app U.unop).op x := by
  -- The action of `M` on sections is that of its underlying presheaf of abelian groups.
  change _ = M.val.presheaf.map _ x
  rw [overMapRestrictionSquareIso_def, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  -- By definition, the inverse of the composite isomorphism applies its three components
  -- successively to a section, so each formula rewrites the outermost remaining component.
  refine (overMapCompIso_inv_app_val_app R fst f M U _).trans (congrArg _ ?_)
  refine (eqToHom_overMap_app_val_app R w.symm M U _).trans (congrArg _ ?_)
  exact overMapCompIso_hom_app_val_app R snd g M U x

/-- The hom of the identity comparison on sections. -/
@[simp]
theorem overMapIdIso_hom_app_val_app (X : C)
    (M : SheafOfModules.{v} (R.over X)) (U : (Over X)ᵒᵖ)
    (x : M.val.obj (Opposite.op ((Over.map (𝟙 X)).obj U.unop))) :
    dsimp% ((overMapIdIso R X).hom.app M).val.app U x =
      M.val.map ((Over.mapId X).inv.app U.unop).op x := by
  unfold overMapIdIso
  rfl

/-- The inverse of the identity comparison on sections. -/
@[simp]
theorem overMapIdIso_inv_app_val_app (X : C)
    (M : SheafOfModules.{v} (R.over X)) (U : (Over X)ᵒᵖ)
    (x : M.val.obj (Opposite.op ((𝟭 (Over X)).obj U.unop))) :
    dsimp% ((overMapIdIso R X).inv.app M).val.app U x =
      M.val.map ((Over.mapId X).hom.app U.unop).op x := by
  unfold overMapIdIso
  rfl

variable {f : X ⟶ Y} {g : Y ⟶ Z}
  {F : SheafOfModules.{v} (R.over X) ⥤ SheafOfModules.{v} (R.over Y)}
  {G : SheafOfModules.{v} (R.over Y) ⥤ SheafOfModules.{v} (R.over Z)}
  {H : SheafOfModules.{v} (R.over X) ⥤ SheafOfModules.{v} (R.over Z)}
  (a : F ⊣ overMap R f) (b : G ⊣ overMap R g) (c : H ⊣ overMap R (f ≫ g))

/-- The composite of the given left adjoints agrees with the left adjoint to
restriction along `f ≫ g`. -/
noncomputable def overMapExtensionByZeroCompIso : F ⋙ G ≅ H :=
  Adjunction.leftAdjointCompIso a b c (overMapCompIso R f g)

/-- The transpose of the composition comparison is the unit for the composite
map followed by the inverse comparison of restrictions. -/
theorem overMapExtensionByZeroCompIso_unit (M : SheafOfModules.{v} (R.over X)) :
    c.unit.app M ≫ (overMapCompIso R f g).inv.app (H.obj M) =
      (a.comp b).unit.app M ≫ (overMap R g ⋙ overMap R f).map
        ((overMapExtensionByZeroCompIso R a b c).hom.app M) :=
  unit_conjugateEquiv_symm c (a.comp b) (overMapCompIso R f g).inv M

variable {L : SheafOfModules.{v} (R.over X) ⥤ SheafOfModules.{v} (R.over X)}
  (d : L ⊣ overMap R (𝟙 X))

/-- A given left adjoint to restriction along the identity agrees with the identity functor. -/
noncomputable def overMapExtensionByZeroIdIso : L ≅ 𝟭 _ :=
  Adjunction.leftAdjointIdIso d (overMapIdIso R X)

/-- The transpose of the identity comparison is the inverse comparison of restrictions. -/
theorem overMapExtensionByZeroIdIso_unit (M : SheafOfModules.{v} (R.over X)) :
    (overMapIdIso R X).inv.app M =
      d.unit.app M ≫ (overMap R (𝟙 X)).map ((overMapExtensionByZeroIdIso R d).hom.app M) := by
  unfold overMapExtensionByZeroIdIso
  have h := unit_conjugateEquiv Adjunction.id d (d.leftAdjointIdIso (overMapIdIso R X)).hom M
  rw [Adjunction.conjugateEquiv_leftAdjointIdIso_hom] at h
  simpa only [Adjunction.id_unit, NatTrans.id_app, Category.id_comp, Functor.id_obj] using h

end CategoryTheory.Sheaf
