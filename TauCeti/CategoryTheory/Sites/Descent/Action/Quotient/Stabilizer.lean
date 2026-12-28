/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Basic
public import TauCeti.CategoryTheory.Sites.Descent.AutomorphismGroup

/-!
# Automorphism groups of points of a quotient stack

Let a group object `G` act on `X`, and let `x : T ⟶ X`. The automorphism group sheaf of the point
of the quotient stack `[X/G]` given by `x` is the stabilizer of `x`: for `f : V ⟶ T`, the
automorphisms of the pullback along `f` of this point are the sections `g : V ⟶ G` with
`g • (f ≫ x) = f ≫ x`.

## Main declarations

* `CategoryTheory.ModObj.actionQuotient.autMulEquivStabilizer J x`: the automorphism group of the
  point of `[X/G]` given by `x : T ⟶ X` is the stabilizer of `x` in `T ⟶ G`.
* `CategoryTheory.ModObj.actionQuotient.automorphismPresheafObjMulEquivStabilizer J x f`: the
  sections over `f : V ⟶ T` of the automorphism group presheaf of this point are the stabilizer
  of `f ≫ x` in `V ⟶ G`, compatibly with restriction
  (`automorphismPresheafObjMulEquivStabilizer_map`).

## References

* [Stacks Project, Lemma 78.20.3 (044S)](https://stacks.math.columbia.edu/tag/044S)
-/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory
open scoped MonObj

namespace CategoryTheory.ModObj.actionQuotient

universe v u

open Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G X : C} [GrpObj G] [ModObj G X] (J : GrothendieckTopology C) [(actionCategory G X).IsPrestack J]
  {T V : C}

/-- Conjugation by `P ≪≫ E = k ≪≫ K Q ≪≫ R`, for a functor `K` and a morphism `m` read through
`k`. -/
private lemma conj_eq {D D' : Type*} [Category D] [Category D'] (K : D ⥤ D') {B B₁ : D}
    {A A₁ A₂ : D'} (k : A ≅ K.obj B) (P : A ≅ A₁) (E : A₁ ≅ A₂) (Q : B ≅ B₁) (R : K.obj B₁ ≅ A₂)
    (m : B ⟶ B) (hP : P ≪≫ E = k ≪≫ K.mapIso Q ≪≫ R) :
    E.inv ≫ (P.inv ≫ (k.hom ≫ K.map m ≫ k.inv) ≫ P.hom) ≫ E.hom =
      R.inv ≫ K.map (Q.inv ≫ m ≫ Q.hom) ≫ R.hom := by
  obtain rfl : P = (k ≪≫ K.mapIso Q ≪≫ R) ≪≫ E.symm := by rw [← hP]; simp
  simp

/-- **Automorphisms in a quotient stack are stabilizers.** The automorphism group of the point of
`[X/G]` given by `x : T ⟶ X` is the stabilizer of `x` in the group `T ⟶ G`. -/
def autMulEquivStabilizer (x : T ⟶ X) :
    Aut (point J (G := G) x) ≃* MulAction.stabilizer (T ⟶ G) x where
  toFun a := ⟨(homEquiv J x x a.asIso.hom).val, (homEquiv J x x a.asIso.hom).property⟩
  invFun g := .of
    { hom := (homEquiv J x x).symm ⟨g.val, g.property⟩
      inv := (homEquiv J x x).symm ⟨g⁻¹.val, g⁻¹.property⟩
      hom_inv_id := hom_ext_of_homEquiv J (by simp)
      inv_hom_id := hom_ext_of_homEquiv J (by simp) }
  left_inv a := Aut.ext (Iso.ext ((homEquiv J x x).symm_apply_apply _))
  right_inv g := Subtype.ext (congrArg Subtype.val ((homEquiv J x x).apply_symm_apply _))
  map_mul' a b := Subtype.ext (homEquiv_comp J x x x b.asIso.hom a.asIso.hom)

/-- The section of `G` attached to an automorphism is its label. -/
@[simp]
theorem autMulEquivStabilizer_apply_coe (x : T ⟶ X) (a : Aut (point J (G := G) x)) :
    (autMulEquivStabilizer J x a : T ⟶ G) = (homEquiv J x x a.asIso.hom).val :=
  (rfl)

/-- The automorphism attached to an element of the stabilizer is the morphism with that label. -/
@[simp]
theorem autMulEquivStabilizer_symm_apply_asIso_hom (x : T ⟶ X)
    (g : MulAction.stabilizer (T ⟶ G) x) :
    ((autMulEquivStabilizer J x).symm g).asIso.hom = (homEquiv J x x).symm ⟨g.val, g.property⟩ :=
  (rfl)

/-- **The automorphism group presheaf of a point of `[X/G]` is its stabilizer.** Over `f : V ⟶ T`,
the automorphisms of the pullback along `f` of the point given by `x : T ⟶ X` are the stabilizer of
`f ≫ x` in the group `V ⟶ G`. -/
def automorphismPresheafObjMulEquivStabilizer (x : T ⟶ X) (f : V ⟶ T) :
    ((actionQuotient G X J).automorphismPresheaf (point J (G := G) x)).obj (op (Over.mk f)) ≃*
      MulAction.stabilizer (V ⟶ G) (f ≫ x) :=
  (Aut.autMulEquivOfIso (pointPullbackIso J x f)).trans (autMulEquivStabilizer J (f ≫ x))

/-- The section of `G` attached to an automorphism of the pullback of the point given by `x` is the
label of its conjugate by `pointPullbackIso`. -/
@[simp]
theorem automorphismPresheafObjMulEquivStabilizer_apply_coe (x : T ⟶ X) (f : V ⟶ T)
    (a : Aut (((actionQuotient G X J).map f.op.toLoc).toFunctor.obj (point J (G := G) x))) :
    (automorphismPresheafObjMulEquivStabilizer J x f a : V ⟶ G) =
      (homEquiv J (f ≫ x) (f ≫ x) ((pointPullbackIso J x f).inv ≫ a.asIso.hom ≫
        (pointPullbackIso J x f).hom)).val :=
  (rfl)

/-- The automorphism of the pullback of the point given by `x` attached to an element of the
stabilizer is the conjugate by `pointPullbackIso` of the morphism with that label. -/
@[simp]
theorem automorphismPresheafObjMulEquivStabilizer_symm_apply_asIso_hom (x : T ⟶ X) (f : V ⟶ T)
    (g : MulAction.stabilizer (V ⟶ G) (f ≫ x)) :
    ((automorphismPresheafObjMulEquivStabilizer J x f).symm g).asIso.hom =
      (pointPullbackIso J x f).hom ≫ (homEquiv J (f ≫ x) (f ≫ x)).symm ⟨g.val, g.property⟩ ≫
        (pointPullbackIso J x f).inv :=
  (rfl)

/-- Restricting an automorphism along `h : W ⟶ V` precomposes the attached section of `G` with
`h`. -/
theorem automorphismPresheafObjMulEquivStabilizer_map (x : T ⟶ X) (f : V ⟶ T) {W : C} (h : W ⟶ V)
    (a : Aut (((actionQuotient G X J).map f.op.toLoc).toFunctor.obj (point J (G := G) x))) :
    (automorphismPresheafObjMulEquivStabilizer J x (h ≫ f)
        (((actionQuotient G X J).automorphismPresheaf (point J (G := G) x)).map
          (Over.homMk h rfl : Over.mk (h ≫ f) ⟶ Over.mk f).op a) : W ⟶ G) =
      h ≫ (automorphismPresheafObjMulEquivStabilizer J x f a : V ⟶ G) := by
  refine (automorphismPresheafObjMulEquivStabilizer_apply_coe J x (h ≫ f) _).trans (Eq.trans ?_
    ((homEquiv_pullback J (f ≫ x) (f ≫ x) h _).trans
      (congrArg (h ≫ ·) (automorphismPresheafObjMulEquivStabilizer_apply_coe J x f a).symm)))
  let k := (Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' f.op.toLoc h.op.toLoc
    (h ≫ f).op.toLoc)).app (point J (G := G) x)
  let P := pointPullbackIso J (G := G) x (h ≫ f)
  let E : point J (G := G) ((h ≫ f) ≫ x) ≅ point J (G := G) (h ≫ f ≫ x) :=
    eqToIso (congrArg (point J (G := G)) (Category.assoc h f x))
  let K := ((actionQuotient G X J).map h.op.toLoc).toFunctor
  let Q := pointPullbackIso J (G := G) x f
  let R := pointPullbackIso J (G := G) (f ≫ x) h
  -- The coherence of `pointPullbackIso` for the composite `h ≫ f`.
  have hP : P ≪≫ E = k ≪≫ K.mapIso Q ≪≫ R := Iso.ext (pointPullbackIso_comp_hom J x f h)
  have ha := (actionQuotient G X J).automorphismPresheaf_map_hom_eq_mapComp' (point J (G := G) x)
    (Over.homMk h rfl : Over.mk (h ≫ f) ⟶ Over.mk f).op a
  let m := k.hom ≫ K.map a.asIso.hom ≫ k.inv
  have hE : E.inv ≫ (P.inv ≫ m ≫ P.hom) ≫ E.hom =
      R.inv ≫ K.map (Q.inv ≫ a.asIso.hom ≫ Q.hom) ≫ R.hom :=
    conj_eq K k P E Q R a.asIso.hom hP
  -- The identification `E` has label `1`, so conjugating by it does not change labels.
  have hE₁ : (homEquiv J _ _ E.hom).val = 1 := homEquiv_eqToHom J (Category.assoc h f x)
  have hE₂ : (homEquiv J _ _ E.inv).val = 1 := homEquiv_eqToHom J (Category.assoc h f x).symm
  refine Eq.trans ?_ (congrArg (fun c ↦ (homEquiv J _ _ c).val) hE)
  rw [homEquiv_comp, homEquiv_comp, hE₁, hE₂, _root_.one_mul, _root_.mul_one]
  -- The right side of `ha` is `m`, with the components of the isomorphism `k` written out.
  rw [ha]
  rfl

end CategoryTheory.ModObj.actionQuotient
