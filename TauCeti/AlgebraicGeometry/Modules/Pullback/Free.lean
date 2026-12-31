/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Pullback of free sheaves of modules along identities and composites

For a morphism of schemes `f : X ⟶ Y`, Mathlib's `SheafOfModules.pullbackObjFreeIso` identifies
`f^* 𝒪_Y^I` with `𝒪_X^I`. This file shows that these identifications are compatible with the
isomorphisms `(𝟙 X)^* ≅ 𝟭` and `f^* g^* ≅ (f ≫ g)^*` of pullback.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.pullbackObjFreeIso_comp` and
  `AlgebraicGeometry.Scheme.Modules.pullbackObjFreeIso_inv_comp`: the compatibility for
  `f^* 𝒪_Y^I ≅ 𝒪_X^I` and for its inverse;
* `AlgebraicGeometry.Scheme.Modules.pullbackObjFreeIso_id`: for the identity of `X` the
  identification is the comparison `(𝟙 X)^* ≅ 𝟭`.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (I : Type u)

/-- The identification `𝒪_X^I ≅ (f ≫ g)^* 𝒪_Z^I` is the composite of `𝒪_X^I ≅ f^* 𝒪_Y^I` and
`f^* (𝒪_Y^I ≅ g^* 𝒪_Z^I)`, through the composition isomorphism of pullback. -/
@[reassoc]
lemma pullbackObjFreeIso_inv_comp :
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).inv ≫
        (pullback f).map (SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom I).inv ≫
        (pullbackComp f g).hom.app (SheafOfModules.free (R := Z.ringCatSheaf) I) =
      (SheafOfModules.pullbackObjFreeIso (f ≫ g).toRingCatSheafHom I).inv := by
  -- Mathlib's `free`, `ιFree` and `pullbackObjFreeIso`, stated in the categories `S.Modules`.
  let O (S : Scheme.{u}) : S.Modules := SheafOfModules.free (R := S.ringCatSheaf) I
  let e {S T : Scheme.{u}} (h : S ⟶ T) : (pullback h).obj (O T) ≅ O S :=
    SheafOfModules.pullbackObjFreeIso h.toRingCatSheafHom I
  let ι (S : Scheme.{u}) (i : I) : 𝟙_ S.Modules ⟶ O S := SheafOfModules.ιFree i
  have hι {S T : Scheme.{u}} (h : S ⟶ T) (i : I) :
      ι S i ≫ (e h).inv = (pullbackObjUnitIso h).inv ≫ (pullback h).map (ι T i) :=
    ιFree_pullbackObjFreeIso_inv h i
  refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I) _ _ fun i ↦ ?_
  -- The goal in terms of `e` and `ι`, which are Mathlib's morphisms by definition.
  change ι X i ≫ (e f).inv ≫ (pullback f).map (e g).inv ≫ _ = ι X i ≫ (e (f ≫ g)).inv
  rw [reassoc_of% hι f i, ← Functor.map_comp_assoc, hι g i, hι (f ≫ g) i, Functor.map_comp_assoc,
    ← pullbackObjUnitIso_inv_comp]
  simp only [Category.assoc]
  congr 2
  exact (pullbackComp f g).hom.naturality (ι Z i)

/-- The identification `(f ≫ g)^* 𝒪_Z^I ≅ 𝒪_X^I` is the composite of `f^* (g^* 𝒪_Z^I ≅ 𝒪_Y^I)` and
`f^* 𝒪_Y^I ≅ 𝒪_X^I`, through the composition isomorphism of pullback. -/
@[reassoc]
lemma pullbackObjFreeIso_comp :
    (pullbackComp f g).inv.app (SheafOfModules.free (R := Z.ringCatSheaf) I) ≫
        (pullback f).map (SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom I).hom ≫
        (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom =
      (SheafOfModules.pullbackObjFreeIso (f ≫ g).toRingCatSheafHom I).hom := by
  -- Mathlib's `free` and `pullbackObjFreeIso`, stated in the categories `S.Modules` as in
  -- `pullbackObjFreeIso_inv_comp`. The two statements agree by definition, and `change` passes to
  -- the one in terms of `e`, where the lemmas on isomorphisms of `X.Modules` apply.
  let O (S : Scheme.{u}) : S.Modules := SheafOfModules.free (R := S.ringCatSheaf) I
  let e {S T : Scheme.{u}} (h : S ⟶ T) : (pullback h).obj (O T) ≅ O S :=
    SheafOfModules.pullbackObjFreeIso h.toRingCatSheafHom I
  have h : (e f).inv ≫ (pullback f).map (e g).inv ≫ (pullbackComp f g).hom.app _ =
      (e (f ≫ g)).inv :=
    pullbackObjFreeIso_inv_comp f g I
  change (pullbackComp f g).inv.app (O Z) ≫ (pullback f).map (e g).hom ≫ (e f).hom = (e (f ≫ g)).hom
  refine (Iso.comp_inv_eq_id _).1 ?_
  rw [← h]
  simp

/-- For the identity of `X`, the identification `(𝟙 X)^* 𝒪_X^I ≅ 𝒪_X^I` is the comparison of
pullback along the identity with the identity functor. For the unit sheaf this is
`pullbackObjUnitIso_id`. -/
lemma pullbackObjFreeIso_id (X : Scheme.{u}) (I : Type u) :
    (SheafOfModules.pullbackObjFreeIso (𝟙 X : X ⟶ X).toRingCatSheafHom I).hom =
      (pullbackId X).hom.app (SheafOfModules.free (R := X.ringCatSheaf) I) := by
  -- Mathlib's `free`, `ιFree` and `pullbackObjFreeIso`, stated in `X.Modules` as in
  -- `pullbackObjFreeIso_inv_comp`.
  let O : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) I
  let e : (pullback (𝟙 X)).obj O ≅ O :=
    SheafOfModules.pullbackObjFreeIso (𝟙 X : X ⟶ X).toRingCatSheafHom I
  let ι (i : I) : 𝟙_ X.Modules ⟶ O := SheafOfModules.ιFree i
  have hι (i : I) : ι i ≫ e.inv = (pullbackObjUnitIso (𝟙 X)).inv ≫ (pullback (𝟙 X)).map (ι i) :=
    ιFree_pullbackObjFreeIso_inv (𝟙 X) i
  have h : e.inv ≫ (pullbackId X).hom.app O = 𝟙 O := by
    refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I) _ _ fun i ↦ ?_
    -- The goal in terms of `e` and `ι`, which are Mathlib's morphisms by definition.
    change ι i ≫ e.inv ≫ _ = ι i ≫ 𝟙 O
    rw [reassoc_of% hι i, (pullbackId X).hom.naturality (ι i), ← pullbackObjUnitIso_id,
      Iso.inv_hom_id_assoc, Functor.id_map, Category.comp_id]
  exact ((Iso.inv_comp_eq_id e).mp h).symm

end AlgebraicGeometry.Scheme.Modules
