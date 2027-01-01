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

Let `P : D' ⥤ D` be a functor between cartesian monoidal categories, let `E` be an additive group
object of `D` acting on `C`, and let `E'` be an additive group object of `D'` acting on `C'`. Maps
`ψE : P E' ⟶ E` and `ψC : P C' ⟶ C`, compatible with the group laws and the actions, induce a
morphism from the action groupoid of `E'` on `C'` to the restriction along `P` of the action
groupoid of `E` on `C`.

For a morphism `g : Y ⟶ X` of a category `B` and `P = Over.map g`, this is the base change of action
groupoids: if the squares of `ψE` and `ψC` over `g` are cartesian, then the points of `C'` and
`E' ⊗ C'` over `T` are the points of `C` and `E ⊗ C` over `Over.map g T`, so this morphism is an
isomorphism.

## Main declarations

* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.precompHom`: the morphism from the action
  groupoid of `E'` on `C'` to the restriction along `P` of the action groupoid of `E` on `C`.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isIso_precompHom_homX`,
  `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isIso_precompHom_homR`: for `P = Over.map g`, it
  is an isomorphism on objects and on arrows if the squares over `g` are cartesian.
-/

public section

universe v u u'

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj AddMonObj

namespace TauCeti.CategoryTheory.AddModObj.actionGroupoid

section Precomp

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D]
  {D' : Type u'} [Category.{v} D'] [CartesianMonoidalCategory D'] {P : D' ⥤ D}
  {E C : D} [AddGrpObj E] [AddModObj E C] {E' C' : D'} [AddGrpObj E'] [AddModObj E' C']
  {ψE : P.obj E' ⟶ E} {ψC : P.obj C' ⟶ C}

variable (hadd : ∀ ⦃T : D'⦄ (e e' : T ⟶ E'), P.map (e + e') ≫ ψE = P.map e ≫ ψE + P.map e' ≫ ψE)
  (hvadd : ∀ ⦃T : D'⦄ (e : T ⟶ E') (x : T ⟶ C'),
    P.map (e +ᵥ x) ≫ ψC = (P.map e ≫ ψE) +ᵥ (P.map x ≫ ψC))

/-- The morphism from `P (E' ⊗ C')` to `E ⊗ C` given by `ψE` and `ψC`. -/
abbrev precompArrows : P.obj (E' ⊗ C') ⟶ E ⊗ C :=
  lift (P.map (fst E' C') ≫ ψE) (P.map (snd E' C') ≫ ψC)

include hadd hvadd in
/-- The morphism from the action groupoid of `E'` on `C'` to the restriction along `P` of the
action groupoid of `E` on `C`: a point `x` of `C'` goes to the point `ψC (P x)` of `C`, and an arrow
`(e, x)` to the arrow `(ψE (P e), ψC (P x))`. -/
-- The construction and its proofs are modelled on
-- `TauCeti.CategoryTheory.AddModObj.actionGroupoid.hom`, with `P` inserted. That morphism is not
-- a special case for `P = 𝟭 D`: its arrow map is `τ ⊗ₘ f`, which is only propositionally equal to
-- the corresponding `precompArrows`, and its target is not a restriction.
def precompHom : GroupoidObject.Hom (actionGroupoid E' C') ((actionGroupoid E C).precomp P) where
  homX := yonedaMap P C' ≫ Functor.whiskerLeft P.op (yoneda.map ψC)
  homR := yonedaMap P (E' ⊗ C') ≫
    Functor.whiskerLeft P.op (yoneda.map (precompArrows (ψE := ψE) (ψC := ψC)))
  -- `show` unfolds the sections of representable presheaves to morphisms.
  s_homR T := fun (r : unop T ⟶ E' ⊗ C') ↦
    show (P.map r ≫ precompArrows) ≫ snd E C = P.map (r ≫ snd E' C') ≫ ψC by simp
  t_homR T := fun (r : unop T ⟶ E' ⊗ C') ↦
    show (P.map r ≫ precompArrows) ≫ δ[E,C] = P.map (r ≫ δ[E',C']) ≫ ψC by
    rw [TauCeti.comp_vadd_eq_fst_vadd_snd, TauCeti.comp_vadd_eq_fst_vadd_snd r, hvadd]
    simp
  homR_c T := fun (r r' : unop T ⟶ E' ⊗ C') _ ↦
    show P.map (lift (r' ≫ fst E' C' + r ≫ fst E' C') (r ≫ snd E' C')) ≫ precompArrows =
      lift ((P.map r' ≫ precompArrows) ≫ fst E C + (P.map r ≫ precompArrows) ≫ fst E C)
        ((P.map r ≫ precompArrows) ≫ snd E C) by
    ext1
    · simp only [comp_lift, lift_fst, ← Functor.map_comp_assoc, hadd]
    · simp only [comp_lift, lift_snd, ← Functor.map_comp_assoc]

/-- The morphism `precompHom` on objects is `P` followed by composition with `ψC`. -/
@[simp]
lemma precompHom_homX :
    (precompHom hadd hvadd).homX = yonedaMap P C' ≫ Functor.whiskerLeft P.op (yoneda.map ψC) :=
  (rfl)

/-- The morphism `precompHom` on arrows is `P` followed by composition with `precompArrows`. -/
@[simp]
lemma precompHom_homR : (precompHom hadd hvadd).homR =
    yonedaMap P (E' ⊗ C') ≫
      Functor.whiskerLeft P.op (yoneda.map (precompArrows (ψE := ψE) (ψC := ψC))) :=
  (rfl)

/-- The morphism `precompHom` sends a point `x` of `C'` to the point `ψC (P x)` of `C`. -/
lemma precompHom_homX_app {T : D'ᵒᵖ} (x : unop T ⟶ C') :
    (precompHom hadd hvadd).homX.app T x = P.map x ≫ ψC :=
  (rfl)

/-- The morphism `precompHom` sends an arrow `r = (e, x)` to the arrow `(ψE (P e), ψC (P x))`. -/
lemma precompHom_homR_app {T : D'ᵒᵖ} (r : unop T ⟶ E' ⊗ C') :
    (precompHom hadd hvadd).homR.app T r = P.map r ≫ precompArrows (ψE := ψE) (ψC := ψC) :=
  (rfl)

end Precomp

section BaseChange

variable {B : Type u} [Category.{v} B] {X Y : B} {g : Y ⟶ X}
  [CartesianMonoidalCategory (Over X)] [CartesianMonoidalCategory (Over Y)]
  {E C : Over X} [AddGrpObj E] [AddModObj E C] {E' C' : Over Y} [AddGrpObj E'] [AddModObj E' C']
  {ψE : (Over.map g).obj E' ⟶ E} {ψC : (Over.map g).obj C' ⟶ C}

variable (hE : IsPullback ψE.left E'.hom E.hom g) (hC : IsPullback ψC.left C'.hom C.hom g)
  (hadd : ∀ ⦃T : Over Y⦄ (e e' : T ⟶ E'),
    (Over.map g).map (e + e') ≫ ψE = (Over.map g).map e ≫ ψE + (Over.map g).map e' ≫ ψE)
  (hvadd : ∀ ⦃T : Over Y⦄ (e : T ⟶ E') (x : T ⟶ C'),
    (Over.map g).map (e +ᵥ x) ≫ ψC = ((Over.map g).map e ≫ ψE) +ᵥ ((Over.map g).map x ≫ ψC))

include hC in
/-- If `C' ⟶ C` is cartesian over `g`, then `precompHom` along `Over.map g` is an isomorphism on
objects. -/
lemma isIso_precompHom_homX : IsIso (precompHom hadd hvadd).homX := by
  have hbij (T : Over Y) : Function.Bijective fun x : T ⟶ C' ↦ (Over.map g).map x ≫ ψC := by
    convert (Over.homEquivOfIsPullback hC T).bijective using 1
    funext x
    ext
    simp
  have (T : (Over Y)ᵒᵖ) : IsIso ((precompHom hadd hvadd).homX.app T) :=
    (isIso_iff_bijective _).2 (hbij (unop T))
  exact NatIso.isIso_of_isIso_app _

include hE hC in
/-- If `E' ⟶ E` and `C' ⟶ C` are cartesian over `g`, then `precompHom` along `Over.map g` is an
isomorphism on arrows: a point of `E ⊗ C` over `Over.map g T` is a pair of points of `E` and `C`,
which come from unique points of `E'` and `C'` over `T`. -/
lemma isIso_precompHom_homR : IsIso (precompHom hadd hvadd).homR := by
  have hbij (T : Over Y) : Function.Bijective fun r : T ⟶ E' ⊗ C' ↦
      (Over.map g).map r ≫ precompArrows (ψE := ψE) (ψC := ψC) := by
    convert homEquivToProd.symm.bijective.comp
      (((Over.homEquivOfIsPullback hE T).bijective.prodMap
        (Over.homEquivOfIsPullback hC T).bijective).comp homEquivToProd.bijective) using 1
    funext r
    simp only [Function.comp_apply, Prod.map, homEquivToProd, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, precompArrows, comp_lift]
    congr 1 <;> ext <;> simp
  have (T : (Over Y)ᵒᵖ) : IsIso ((precompHom hadd hvadd).homR.app T) :=
    (isIso_iff_bijective _).2 (hbij (unop T))
  exact NatIso.isIso_of_isIso_app _

end BaseChange

end TauCeti.CategoryTheory.AddModObj.actionGroupoid
