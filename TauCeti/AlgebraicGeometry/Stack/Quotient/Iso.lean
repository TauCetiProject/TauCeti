/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Quotient.Action

/-!
# Isomorphisms between points of a quotient stack

The sections `y` and `z` over a scheme `T` of the sheaf of objects of a groupoid `X ⇉ R` have
isomorphic images in the quotient stack `[X/R]` exactly when there is an arrow of the groupoid over
`T` from `y` to `z`. For the quotient stack `[X/G]` of an action of a group scheme `G` over `S` this
means that the morphisms `y z : T ⟶ X` lie over the same morphism `T ⟶ S` and that `g • y = z` for a
point `g` of `G` over it.

## Main results

* `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.nonempty_π_obj_iso_iff`: the quotient stack
  of a groupoid.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient.nonempty_π_obj_iso_iff`: the quotient
  stack of an action of a group scheme.
-/

public section

open CategoryTheory Bicategory Limits Opposite MonoidalCategory
open scoped Pseudofunctor.StrongTrans MonObj
open TauCeti.CategoryTheory (GroupoidObject)
open TauCeti.CategoryTheory.GroupoidObject (toPseudofunctor)

universe u

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

/-- Two sections `y` and `z` of the sheaf of objects of a groupoid have isomorphic images in the
quotient stack exactly when there is an arrow from `y` to `z`. -/
theorem quotient.nonempty_π_obj_iso_iff {𝒢 : GroupoidObject.{u} Scheme.{u}}
    [(toPseudofunctor.{u + 1} 𝒢).IsPrestack Scheme.fppfTopology]
    (hX : Presheaf.IsSheaf Scheme.fppfTopology 𝒢.X) {T : Scheme.{u}} (y z : 𝒢.X.obj (op T)) :
    Nonempty (((π 𝒢 hX).app (.mk (op T))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (op T)).symm y) ≅
      ((π 𝒢 hX).app (.mk (op T))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (op T)).symm z)) ↔
      ∃ r : 𝒢.R.obj (op T), 𝒢.s.app _ r = y ∧ 𝒢.t.app _ r = z := by
  rw [π_def]
  -- The value of the projection at `y` is the image of the object `y` of the prestack of `𝒢`, by
  -- `Stack.quotient.objApp_π`, and the map from the prestack is fully faithful.
  have : ((Stack.quotient.unit Scheme.fppfTopology 𝒢).app (.mk (op T))).toFunctor.Full :=
    Stack.full_toStackification_app.{u, u, u} Scheme.fppfTopology _ _
  constructor
  · rintro ⟨e⟩
    let f : GroupoidObject.Fiber.Hom (G := 𝒢) ⟨y⟩ ⟨z⟩ :=
      ((Stack.quotient.unit Scheme.fppfTopology 𝒢).app (.mk (op T))).toFunctor.preimage e.hom
    exact ⟨f.arr, f.s_arr, f.t_arr⟩
  · rintro ⟨r, rfl, rfl⟩
    exact ⟨((Stack.quotient.unit Scheme.fppfTopology 𝒢).app (.mk (op T))).toFunctor.mapIso
      (GroupoidObject.arrowObjIso r)⟩

namespace actionQuotient

variable {S : Scheme.{u}} (G : Grp (Over S)) (X : Over S) [ModObj G.X X]

/-- There is an arrow between the objects of the action groupoid given by two morphisms
`y z : T ⟶ X` exactly when `g • y = z` for a point `g` of `G`. -/
private theorem exists_arrow_iff {T : Scheme.{u}} (y z : T ⟶ X.left) :
    (∃ r : ((Scheme.fppfTopology.over S).uliftYonedaMulActionSheaf.{u} G
        X).actionGroupoid.sigmaOver.R.obj (op T),
      ((Scheme.fppfTopology.over S).uliftYonedaMulActionSheaf.{u} G
        X).actionGroupoid.sigmaOver.s.app _ r = ⟨y ≫ X.hom,
          (GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv G X
            (op (Over.mk (y ≫ X.hom)))).symm (Over.homMk y)⟩ ∧
      ((Scheme.fppfTopology.over S).uliftYonedaMulActionSheaf.{u} G
        X).actionGroupoid.sigmaOver.t.app _ r = ⟨z ≫ X.hom,
          (GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv G X
            (op (Over.mk (z ≫ X.hom)))).symm (Over.homMk z)⟩) ↔
      ∃ g : Over.mk (y ≫ X.hom) ⟶ G.X,
        (g • (Over.homMk y : Over.mk (y ≫ X.hom) ⟶ X)).left = z := by
  let 𝒳 := (Scheme.fppfTopology.over S).uliftYonedaMulActionSheaf.{u} G X
  let E (V : (Over S)ᵒᵖ) : 𝒳.sheaf.obj.obj V ≃ (unop V ⟶ X) :=
    GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv G X V
  let E' (V : (Over S)ᵒᵖ) := GrothendieckTopology.uliftYonedaGrpObjEquiv.{u}
    (J := Scheme.fppfTopology.over S) G V
  have hsmul {V : (Over S)ᵒᵖ} (g : unop V ⟶ G.X) (x : unop V ⟶ X) :
      (E' V).symm g • (E V).symm x = (E V).symm (g • x) := by
    refine (E V).injective ?_
    rw [Equiv.apply_symm_apply]
    refine (GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv_smul G X _ _).trans ?_
    exact congrArg₂ (· • ·) ((E' V).apply_symm_apply g) ((E V).apply_symm_apply x)
  let P (h : T ⟶ S) (s : 𝒳.sheaf.obj.obj (op (Over.mk h))) :
    (Over.sigmaPresheaf 𝒳.sheaf.obj).obj (op T) := ⟨h, s⟩
  constructor
  · rintro ⟨⟨h, g, x⟩, hs, ht⟩
    replace hs := (Over.sigmaPresheafMap_app_apply _ _ _).symm.trans hs
    obtain rfl : h = y ≫ X.hom := congrArg Sigma.fst hs
    obtain rfl : x = (E _).symm (Over.homMk y) := Over.sigmaPresheaf_mk_inj.1 hs
    obtain ⟨g, rfl⟩ := (E' _).symm.surjective g
    refine ⟨g, ?_⟩
    replace ht := (Over.sigmaPresheafMap_app_apply _ _ _).symm.trans ht
    -- Compare the morphisms `T ⟶ X` underlying the two sides of `ht`.
    let F (p : (Over.sigmaPresheaf 𝒳.sheaf.obj).obj (op T)) : T ⟶ X.left :=
      (E (op (Over.mk p.1)) p.2).left
    have hF (h : T ⟶ S) (x : Over.mk h ⟶ X) : F (P h ((E _).symm x)) = x.left :=
      congrArg (fun w : Over.mk h ⟶ X ↦ w.left) ((E (op (Over.mk h))).apply_symm_apply x)
    have h' : P (y ≫ X.hom) ((E _).symm (g • Over.homMk y)) =
        P (z ≫ X.hom) ((E _).symm (Over.homMk z)) :=
      (congrArg (P (y ≫ X.hom)) (hsmul (V := op (Over.mk (y ≫ X.hom))) g
        (Over.homMk y)).symm).trans ht
    exact (hF _ _).symm.trans ((congrArg F h').trans (hF _ _))
  · rintro ⟨g, rfl⟩
    -- A point of `X` over `h` is determined by the underlying morphism `f : T ⟶ X`.
    have key (h : T ⟶ S) (f : T ⟶ X.left) (hf : f ≫ X.hom = h) :
        P h ((E _).symm (Over.homMk f hf)) = P (f ≫ X.hom) ((E _).symm (Over.homMk f)) := by
      subst hf
      rfl
    refine ⟨⟨y ≫ X.hom, (E' _).symm g, (E _).symm (Over.homMk y)⟩,
      Over.sigmaPresheafMap_app_apply _ _ _, ?_⟩
    refine (Over.sigmaPresheafMap_app_apply _ _ _).trans (.trans ?_
      (key (y ≫ X.hom) (g • (Over.homMk y : Over.mk (y ≫ X.hom) ⟶ X)).left (Over.w _)))
    exact congrArg (P (y ≫ X.hom)) (hsmul (V := op (Over.mk (y ≫ X.hom))) g (Over.homMk y))

/-- **Isomorphisms in a quotient stack.** Let `G` be a group scheme over `S` acting on a scheme `X`
over `S`. Two morphisms `y z : T ⟶ X` have isomorphic images in `[X/G]` exactly when `g • y = z` for
a point `g : T ⟶ G` over the composite `T ⟶ X ⟶ S` of `y` with the structure morphism. -/
theorem nonempty_π_obj_iso_iff {T : Scheme.{u}} (y z : T ⟶ X.left) :
    Nonempty (((π G X).app (.mk (op T))).toFunctor.obj ((ofScheme.objEquiv X.left T).symm y) ≅
      ((π G X).app (.mk (op T))).toFunctor.obj ((ofScheme.objEquiv X.left T).symm z)) ↔
      ∃ g : Over.mk (y ≫ X.hom) ⟶ G.X,
        (g • (Over.homMk y : Over.mk (y ≫ X.hom) ⟶ X)).left = z := by
  have hπ (w : T ⟶ X.left) :
      ((π G X).app (.mk (op T))).toFunctor.obj ((ofScheme.objEquiv X.left T).symm w) =
        ((sheafActionQuotient.π _).app (.mk (op T))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (op T)).symm ⟨w ≫ X.hom,
            (GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv G X
              (op (Over.mk (w ≫ X.hom)))).symm (Over.homMk w)⟩) := by
    rw [π_def, ofScheme.objEquiv_eq_ofPresheaf_objEquiv]
    exact congrArg _ (ofSchemeToObjects_app_toFunctor_obj G X w)
  rw [hπ, hπ, sheafActionQuotient.π_def]
  exact (quotient.nonempty_π_obj_iso_iff (isSheaf_sigmaOver_actionGroupoid_X _) _ _).trans
    (exists_arrow_iff G X y z)

end actionQuotient

end TauCeti.AlgebraicGeometry.StackInGroupoids
