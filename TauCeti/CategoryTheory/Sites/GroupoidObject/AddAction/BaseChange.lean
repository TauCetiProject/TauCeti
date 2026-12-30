/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Over.IsPullback
public import TauCeti.CategoryTheory.Sites.GroupoidObject.AddAction
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Constructions

/-!
# Base change of the action groupoid of an additive group object

Let `g : Y ⟶ X` be a morphism of a category `B`, let `E` be an additive group object of `Over X`
acting on `C`, and let `E'` be an additive group object of `Over Y` acting on `C'`. Maps
`ψE : E' ⟶ E` and `ψC : C' ⟶ C` over `g`, compatible with the group laws and the actions, induce a
morphism from the action groupoid of `E'` on `C'` to the restriction along `Over.map g` of the
action groupoid of `E` on `C`. If the squares of `ψE` and `ψC` over `g` are cartesian, then the
points of `C'` and `E' ⊗ C'` over `T` are the points of `C` and `E ⊗ C` over `Over.map g T`, so this
morphism is an isomorphism.

## Main declarations

* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.baseChangeHom`: the morphism from the action
  groupoid of `E'` on `C'` to the restriction of the action groupoid of `E` on `C`.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isIso_baseChangeHom_homX`,
  `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isIso_baseChangeHom_homR`: it is an isomorphism
  on objects and on arrows if the squares are cartesian.
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj AddMonObj

namespace TauCeti.CategoryTheory.AddModObj.actionGroupoid

variable {B : Type u} [Category.{v} B] {X Y : B} {g : Y ⟶ X}
  [CartesianMonoidalCategory (Over X)] [CartesianMonoidalCategory (Over Y)]
  {E C : Over X} [AddGrpObj E] [AddModObj E C] {E' C' : Over Y} [AddGrpObj E'] [AddModObj E' C']
  {ψE : (Over.map g).obj E' ⟶ E} {ψC : (Over.map g).obj C' ⟶ C}

variable (hE : IsPullback ψE.left E'.hom E.hom g) (hC : IsPullback ψC.left C'.hom C.hom g)
  (hadd : ∀ ⦃T : Over Y⦄ (e e' : T ⟶ E'),
    (Over.map g).map (e + e') ≫ ψE = (Over.map g).map e ≫ ψE + (Over.map g).map e' ≫ ψE)
  (hvadd : ∀ ⦃T : Over Y⦄ (e : T ⟶ E') (x : T ⟶ C'),
    (Over.map g).map (e +ᵥ x) ≫ ψC = ((Over.map g).map e ≫ ψE) +ᵥ ((Over.map g).map x ≫ ψC))

/-- The morphism from `Over.map g (E' ⊗ C')` to `E ⊗ C` given by `ψE` and `ψC`. -/
abbrev baseChangeArrows : (Over.map g).obj (E' ⊗ C') ⟶ E ⊗ C :=
  lift ((Over.map g).map (fst E' C') ≫ ψE) ((Over.map g).map (snd E' C') ≫ ψC)

include hadd hvadd in
/-- The morphism from the action groupoid of `E'` on `C'` to the restriction along `Over.map g` of
the action groupoid of `E` on `C`: a point `x` of `C'` goes to the point `ψC x` of `C`, and an arrow
`(e, x)` to the arrow `(ψE e, ψC x)`. -/
-- The construction and its proofs are modelled on
-- `TauCeti.CategoryTheory.AddModObj.actionGroupoid.hom`, with `Over.map g` inserted.
def baseChangeHom :
    GroupoidObject.Hom (actionGroupoid E' C') ((actionGroupoid E C).precomp (Over.map g)) where
  homX := yonedaMap (Over.map g) C' ≫ Functor.whiskerLeft (Over.map g).op (yoneda.map ψC)
  homR := yonedaMap (Over.map g) (E' ⊗ C') ≫
    Functor.whiskerLeft (Over.map g).op (yoneda.map (baseChangeArrows (ψE := ψE) (ψC := ψC)))
  -- `show` unfolds the sections of representable presheaves to morphisms.
  s_homR T := fun (r : unop T ⟶ E' ⊗ C') ↦
    show ((Over.map g).map r ≫ baseChangeArrows) ≫ snd E C =
      (Over.map g).map (r ≫ snd E' C') ≫ ψC by simp
  t_homR T := fun (r : unop T ⟶ E' ⊗ C') ↦
    show ((Over.map g).map r ≫ baseChangeArrows) ≫ δ[E,C] =
      (Over.map g).map (r ≫ δ[E',C']) ≫ ψC by
    rw [TauCeti.comp_vadd_eq_fst_vadd_snd, TauCeti.comp_vadd_eq_fst_vadd_snd r, hvadd]
    simp
  homR_c T := fun (r r' : unop T ⟶ E' ⊗ C') _ ↦
    show (Over.map g).map (lift (r' ≫ fst E' C' + r ≫ fst E' C') (r ≫ snd E' C')) ≫
        baseChangeArrows =
      lift (((Over.map g).map r' ≫ baseChangeArrows) ≫ fst E C +
          ((Over.map g).map r ≫ baseChangeArrows) ≫ fst E C)
        (((Over.map g).map r ≫ baseChangeArrows) ≫ snd E C) by
    ext1
    · simp only [comp_lift, lift_fst, ← Functor.map_comp_assoc, hadd]
    · simp only [comp_lift, lift_snd, ← Functor.map_comp_assoc]

/-- The morphism `baseChangeHom` on objects is `Over.map g` followed by composition with `ψC`. -/
@[simp]
lemma baseChangeHom_homX : (baseChangeHom hadd hvadd).homX =
    yonedaMap (Over.map g) C' ≫ Functor.whiskerLeft (Over.map g).op (yoneda.map ψC) :=
  (rfl)

/-- The morphism `baseChangeHom` on arrows is `Over.map g` followed by composition with
`baseChangeArrows`. -/
@[simp]
lemma baseChangeHom_homR : (baseChangeHom hadd hvadd).homR =
    yonedaMap (Over.map g) (E' ⊗ C') ≫
      Functor.whiskerLeft (Over.map g).op (yoneda.map (baseChangeArrows (ψE := ψE) (ψC := ψC))) :=
  (rfl)

/-- The morphism `baseChangeHom` sends a point `x` of `C'` to the point `ψC x` of `C`. -/
lemma baseChangeHom_homX_app {T : (Over Y)ᵒᵖ} (x : unop T ⟶ C') :
    (baseChangeHom hadd hvadd).homX.app T x = (Over.map g).map x ≫ ψC :=
  (rfl)

/-- The morphism `baseChangeHom` sends an arrow `r = (e, x)` to the arrow `(ψE e, ψC x)`. -/
lemma baseChangeHom_homR_app {T : (Over Y)ᵒᵖ} (r : unop T ⟶ E' ⊗ C') :
    (baseChangeHom hadd hvadd).homR.app T r =
      (Over.map g).map r ≫ baseChangeArrows (ψE := ψE) (ψC := ψC) :=
  (rfl)

include hC in
/-- If `C' ⟶ C` is cartesian over `g`, then `baseChangeHom` is an isomorphism on objects. -/
lemma isIso_baseChangeHom_homX : IsIso (baseChangeHom hadd hvadd).homX := by
  have hbij (T : Over Y) : Function.Bijective fun x : T ⟶ C' ↦ (Over.map g).map x ≫ ψC := by
    convert (Over.homEquivOfIsPullback hC T).bijective using 1
    funext x
    ext
    simp
  have (T : (Over Y)ᵒᵖ) : IsIso ((baseChangeHom hadd hvadd).homX.app T) :=
    (isIso_iff_bijective _).2 (hbij (unop T))
  exact NatIso.isIso_of_isIso_app _

include hE hC in
/-- If `E' ⟶ E` and `C' ⟶ C` are cartesian over `g`, then `baseChangeHom` is an isomorphism on
arrows: a point of `E ⊗ C` over `Over.map g T` is a pair of points of `E` and `C`, which come from
unique points of `E'` and `C'` over `T`. -/
lemma isIso_baseChangeHom_homR : IsIso (baseChangeHom hadd hvadd).homR := by
  have hbij (T : Over Y) : Function.Bijective fun r : T ⟶ E' ⊗ C' ↦
      (Over.map g).map r ≫ baseChangeArrows (ψE := ψE) (ψC := ψC) := by
    convert homEquivToProd.symm.bijective.comp
      (((Over.homEquivOfIsPullback hE T).bijective.prodMap
        (Over.homEquivOfIsPullback hC T).bijective).comp homEquivToProd.bijective) using 1
    funext r
    simp only [Function.comp_apply, Prod.map, homEquivToProd, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, baseChangeArrows, comp_lift]
    congr 1 <;> ext <;> simp
  have (T : (Over Y)ᵒᵖ) : IsIso ((baseChangeHom hadd hvadd).homR.app T) :=
    (isIso_iff_bijective _).2 (hbij (unop T))
  exact NatIso.isIso_of_isIso_app _

end TauCeti.CategoryTheory.AddModObj.actionGroupoid
