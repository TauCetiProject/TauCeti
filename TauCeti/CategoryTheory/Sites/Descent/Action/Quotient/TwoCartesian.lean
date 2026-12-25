/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Cartesian
public import TauCeti.CategoryTheory.Sites.Descent.Discrete.StrongTrans

/-!
# The 2-cartesian square of the quotient by a group action

Let a group object `G` act on `X` in a cartesian monoidal category with a topology `J`, and let
`π : X ⟶ [X/G]` be the projection to the quotient. The fibre over `T` of the 2-fibre product
`X ×_{[X/G]} X` is the discrete category on the pairs `(g, x)` of sections of `G` and of `X`
(`ModObj.actionQuotient.twoFiberProductObjEquiv`). This file shows that these identifications
are compatible with pullback, and so assemble into an equivalence of pseudofunctors
`G × X ≃ X ×_{[X/G]} X`, the 2-cartesian square of the quotient (Stacks, Lemma 78.22.2 (04M9),
for the groupoid of the action).

The key input is the compatibility of the identifications `πAppIso x : π(x) ≅ point x` with the
naturality isomorphisms of `π` and the restriction isomorphisms `pointPullbackIso`
(`ModObj.actionQuotient.π_naturality_hom_app_comp_map_πAppIso_hom`). It comes from the
compatibility of the unit of the stackification with composition,
`TauCeti.Stack.toStackificationNatIso_hom_app_comp_pullFunctorComp_hom_app`. Hence restricting an
object of `X ×_{[X/G]} X` along `f` precomposes its label with `f`
(`ModObj.actionQuotient.twoFiberProductLabel_map`).

## Main definitions and results

* `ModObj.actionQuotient.twoFiberProductLabel_map`, `twoFiberProductObjEquiv_map`: the label and
  the point of a restricted object are restricted.
* `ModObj.actionQuotient.πHomEquiv_map`: restricting a morphism between the images of two points
  precomposes the corresponding section of `G`.
* `ModObj.actionQuotient.toTwoFiberProduct`: the strong transformation `G × X ⟶ X ×_{[X/G]} X`
  sending `p : T ⟶ G ⊗ X` to the object labelled by `(p ≫ fst, p ≫ snd)`
  (`twoFiberProductObjEquiv_toTwoFiberProduct_app_obj`), an equivalence on every fibre
  (`isEquivalence_toTwoFiberProduct_app`).
* `ModObj.actionQuotient.twoFiberProductEquivalence`: the equivalence of pseudofunctors
  `G × X ≃ X ×_{[X/G]} X`.

## References

* [Stacks Project, Lemma 78.22.2 (04M9)](https://stacks.math.columbia.edu/tag/04M9)
-/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory
open Pseudofunctor.StrongTrans (objAppIso objAppIso_hom objAppIso_inv objAppMap objAppMap_rfl)
open scoped MonObj Pseudofunctor.StrongTrans

namespace CategoryTheory.ModObj.actionQuotient

universe v u

open TauCeti.Stack TauCeti.Stack.Stackification

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G X : C} [GrpObj G] [ModObj G X] (J : GrothendieckTopology C)
  [(actionCategory G X).IsPrestack J] {T V : C}

omit [HasPullbacks C] [CartesianMonoidalCategory C] [GrpObj G] [ModObj G X] in
private lemma conj_of_comp_eq {D D' : Type*} [Category D] [Category D'] (Qf : D ⥤ D')
    {A₁ B₁ P₁ Q₁ : D} {S S' P₁' Q₁' : D'} (natA : S ≅ Qf.obj A₁) (natB : S' ≅ Qf.obj B₁)
    (iX : A₁ ≅ P₁) (iY : B₁ ≅ Q₁) (pX : Qf.obj P₁ ≅ P₁') (pY : Qf.obj Q₁ ≅ Q₁')
    (iFX : S ≅ P₁') (iFY : S' ≅ Q₁') (hX : natA.hom ≫ Qf.map iX.hom ≫ pX.hom = iFX.hom)
    (hY : natB.hom ≫ Qf.map iY.hom ≫ pY.hom = iFY.hom) (e : A₁ ⟶ B₁) :
    iFX.inv ≫ (natA.hom ≫ Qf.map e ≫ natB.inv) ≫ iFY.hom =
      pX.inv ≫ Qf.map (iX.inv ≫ e ≫ iY.hom) ≫ pY.hom := by
  obtain rfl : iFX = natA ≪≫ Qf.mapIso iX ≪≫ pX := Iso.ext (by simpa using hX.symm)
  obtain rfl : iFY = natB ≪≫ Qf.mapIso iY ≪≫ pY := Iso.ext (by simpa using hY.symm)
  simp

/-- Restricting an object of the fibre of `X ×_{[X/G]} X` along `f` precomposes its label with
`f`. -/
@[simp]
theorem twoFiberProductLabel_map (f : V ⟶ T) (o : TwoFiberProductFiber J (G := G) (X := X) T) :
    (twoFiberProductLabel J ((twoFiberProduct.map (π J) (π J) f.op).obj o)).val =
      f ≫ (twoFiberProductLabel J o).val := by
  obtain ⟨a, b, e⟩ := o
  have key := conj_of_comp_eq ((actionQuotient G X J).map f.op.toLoc).toFunctor
    ((Cat.Hom.toNatIso ((π J (G := G) (X := X)).naturality f.op.toLoc)).app a)
    ((Cat.Hom.toNatIso ((π J (G := G) (X := X)).naturality f.op.toLoc)).app b)
    (πAppIso J (discreteObjEquiv T a)) (πAppIso J (discreteObjEquiv T b))
    (pointPullbackIso J (discreteObjEquiv T a) f) (pointPullbackIso J (discreteObjEquiv T b) f)
    (πAppIso J (f ≫ discreteObjEquiv T a)) (πAppIso J (f ≫ discreteObjEquiv T b))
    (π_naturality_hom_app_comp_map_πAppIso_hom J _ f)
    (π_naturality_hom_app_comp_map_πAppIso_hom J _ f) e.hom
  rw [twoFiberProductLabel_apply, twoFiberProductLabel_apply]
  calc
    -- Unfold the label of the restricted isomorphism.
    _ = _ := congrArg Subtype.val (πIsoEquiv_apply J _ _ _)
    -- By `key`, the conjugated restricted isomorphism is the restriction of the conjugated `e`.
    _ = _ := congrArg (fun m ↦ (homEquiv J _ _ m).val) key
    -- Restriction precomposes labels.
    _ = _ := homEquiv_pullback J _ _ f ((πAppIso J _).inv ≫ e.hom ≫ (πAppIso J _).hom)
    -- Fold the label of `e`.
    _ = _ := congrArg (f ≫ ·) (congrArg Subtype.val (πIsoEquiv_apply J _ _ e).symm)

/-- Restriction of morphisms along `f : V ⟶ T` corresponds to composition with `f`. -/
lemma πHomEquiv_map (f : V ⟶ T) {x y : T ⟶ X} (φ : πObj J (G := G) x ⟶ πObj J y)
    (φ' : πObj J (G := G) (f ≫ x) ⟶ πObj J (f ≫ y))
    (h : φ' ≫ (objAppIso (π J (G := G)) f.op.toLoc y).hom =
      (objAppIso (π J (G := G)) f.op.toLoc x).hom ≫
        ((actionQuotient G X J).map f.op.toLoc).toFunctor.map φ) :
    (πHomEquiv J (f ≫ x) (f ≫ y) φ').val = f ≫ (πHomEquiv J x y φ).val := by
  let o : TwoFiberProductFiber J (G := G) (X := X) T :=
    ⟨(discreteObjEquiv T).symm x, (discreteObjEquiv T).symm y, asIso φ⟩
  have hl := twoFiberProductLabel_map J f o
  rw [twoFiberProductLabel_apply, twoFiberProductLabel_apply] at hl
  refine (Eq.trans (congrArg Subtype.val ?_) hl).trans ?_
  · refine Eq.trans ?_ (πHomEquiv_hom J (f ≫ x) (f ≫ y) _)
    refine congrArg _ (((Iso.eq_comp_inv _).2 h).trans ((Category.assoc _ _ _).trans ?_))
    rw [objAppIso_hom, objAppIso_inv]
    exact (TauCeti.Stack.twoFiberProduct.mapIso_hom _ _ f.op o).symm
  · exact congrArg (f ≫ ·) (congrArg Subtype.val (πHomEquiv_hom J x y (asIso φ))).symm

/-- The lemma `πHomEquiv_map` for points that are equal to the restrictions of `x` and `y`. -/
lemma πHomEquiv_map_of_eq (f : V ⟶ T) {x y : T ⟶ X} {x' y' : V ⟶ X} (hx : x' = f ≫ x)
    (hy : y' = f ≫ y) (φ : πObj J (G := G) x ⟶ πObj J y) (φ' : πObj J (G := G) x' ⟶ πObj J y')
    (h : φ' ≫ objAppMap (π J (G := G)) (a := .mk (op V)) hy ≫
        (objAppIso (π J (G := G)) f.op.toLoc y).hom =
      objAppMap (π J (G := G)) (a := .mk (op V)) hx ≫
        (objAppIso (π J (G := G)) f.op.toLoc x).hom ≫
          ((actionQuotient G X J).map f.op.toLoc).toFunctor.map φ) :
    (πHomEquiv J x' y' φ').val = f ≫ (πHomEquiv J x y φ).val := by
  subst hx hy
  rw [objAppMap_rfl, objAppMap_rfl] at h
  exact πHomEquiv_map J f φ φ' (((congrArg (φ' ≫ ·) (Category.id_comp _)).symm.trans h).trans
    (Category.id_comp _))

/-- Restricting an object of the fibre of `X ×_{[X/G]} X` along `f` restricts its label and its
point. -/
theorem twoFiberProductObjEquiv_map (f : V ⟶ T)
    (o : TwoFiberProductFiber J (G := G) (X := X) T) :
    twoFiberProductObjEquiv J ((twoFiberProduct.map (π J) (π J) f.op).obj o) =
      (f ≫ (twoFiberProductLabel J o).val, f ≫ discreteObjEquiv T o.fst) :=
  (twoFiberProductObjEquiv_apply J _).trans (Prod.ext (twoFiberProductLabel_map J f o) rfl)

open MonoidalCategory CartesianMonoidalCategory

variable (G X) in
/-- The object of the fibre of `X ×_{[X/G]} X` over `G ⊗ X` labelled by the projections:
`(snd, fst • snd, e)` with `e` labelled by `fst`. -/
abbrev universalObj : TwoFiberProductFiber J (G := G) (X := X) (G ⊗ X) :=
  (twoFiberProductObjEquiv J).symm (fst G X, snd G X)

/-- The comparison `G × X ⟶ X ×_{[X/G]} X`, the 2-Yoneda transformation of `universalObj`: it
sends `p : T ⟶ G ⊗ X` to the pullback of `universalObj` along `p`. -/
def toTwoFiberProduct : Pseudofunctor.ofPresheaf.{max (v + 1) u} (yoneda.obj (G ⊗ X)) ⟶
    twoFiberProduct.{max u (v + 1), v} (π J (G := G) (X := X)) (π J) :=
  Pseudofunctor.yonedaPullbackObj.{max (v + 1) u}
    (twoFiberProduct.{max u (v + 1), v} (π J (G := G) (X := X)) (π J)) (G ⊗ X)
    (universalObj G X J)

/-- The comparison sends `p : T ⟶ G ⊗ X` to the object labelled by `(p ≫ fst, p ≫ snd)`. -/
theorem twoFiberProductObjEquiv_toTwoFiberProduct_app_obj
    (a : (Pseudofunctor.ofPresheaf.{max (v + 1) u} (yoneda.obj (G ⊗ X))).obj (.mk (op T))) :
    twoFiberProductObjEquiv J (((toTwoFiberProduct J).app (.mk (op T))).toFunctor.obj a) =
      (Pseudofunctor.ofPresheaf.objEquiv (op T) a ≫ fst G X,
        Pseudofunctor.ofPresheaf.objEquiv (op T) a ≫ snd G X) := by
  refine (twoFiberProductObjEquiv_apply J _).trans (Prod.ext ?_ ?_)
  · exact (twoFiberProductLabel_map J (Pseudofunctor.ofPresheaf.objEquiv (op T) a)
    (universalObj G X J)).trans
      (congrArg _ (twoFiberProductLabel_twoFiberProductObjEquiv_symm_apply J _))
  · exact congrArg (Pseudofunctor.ofPresheaf.objEquiv (op T) a ≫ ·)
      (discreteObjEquiv_twoFiberProductObjEquiv_symm_apply_fst J (fst G X, snd G X))

/-- The comparison `G × X ⟶ X ×_{[X/G]} X` is an equivalence on the fibre over every object. -/
instance isEquivalence_toTwoFiberProduct_app (T : LocallyDiscrete Cᵒᵖ) :
    ((toTwoFiberProduct J (G := G) (X := X)).app T).toFunctor.IsEquivalence := by
  obtain ⟨⟨T⟩⟩ := T
  set Φ := ((toTwoFiberProduct J (G := G) (X := X)).app (.mk (op T))).toFunctor
  have hΦ := twoFiberProductObjEquiv_toTwoFiberProduct_app_obj J (G := G) (X := X) (T := T)
  have : Φ.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have : Φ.Full := ⟨fun {a b} φ ↦ by
    have h := congrArg (twoFiberProductObjEquiv J) (IsDiscrete.eq_of_hom φ)
    rw [hΦ, hΦ] at h
    exact ⟨Pseudofunctor.ofPresheaf.homMk (hom_ext _ _ (Prod.mk.inj h).1 (Prod.mk.inj h).2),
      Subsingleton.elim _ _⟩⟩
  have : Φ.EssSurj := ⟨fun z ↦ by
    refine ⟨(Pseudofunctor.ofPresheaf.objEquiv (op T)).symm
      (lift (twoFiberProductObjEquiv J z).1 (twoFiberProductObjEquiv J z).2),
      ⟨eqToIso ((twoFiberProductObjEquiv J).injective ?_)⟩⟩
    rw [hΦ]
    simp⟩
  exact { }

/-- **The 2-cartesian square of a quotient.** The 2-fibre product `X ×_{[X/G]} X` of the
projection with itself is equivalent to `G × X`, through `toTwoFiberProduct` (Stacks, Lemma
78.22.2 (04M9), for the groupoid of the action). -/
noncomputable def twoFiberProductEquivalence :
    Bicategory.Equivalence (Pseudofunctor.ofPresheaf.{max (v + 1) u} (yoneda.obj (G ⊗ X)))
      (twoFiberProduct.{max u (v + 1), v} (π J (G := G) (X := X)) (π J)) :=
  (toTwoFiberProduct J (G := G) (X := X)).equivalenceOfIsEquivalence

/-- The forward map of `twoFiberProductEquivalence` is `toTwoFiberProduct`. -/
@[simp]
theorem twoFiberProductEquivalence_hom :
    (twoFiberProductEquivalence J (G := G) (X := X)).hom = toTwoFiberProduct J :=
  (rfl)

end CategoryTheory.ModObj.actionQuotient
