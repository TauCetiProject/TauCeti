/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Cartesian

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
open scoped MonObj

namespace CategoryTheory.ModObj.actionQuotient

universe v u

open TauCeti.Stack TauCeti.Stack.Stackification

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G X : C} [GrpObj G] [ModObj G X] (J : GrothendieckTopology C)
  [(actionCategory G X).IsPrestack J] {T V : C}

omit [CartesianMonoidalCategory C] [HasPullbacks C] in
private lemma objEquiv_symm' (x : T ⟶ X) :
    Pseudofunctor.ofPresheaf.objEquiv.{max (v + 1) u} (P := yoneda.obj X) (op T)
      ((discreteObjEquiv T).symm x) = x :=
  rfl

omit [CartesianMonoidalCategory C] [HasPullbacks C] in
private lemma objEquiv_map_symm' (x : T ⟶ X) (f : V ⟶ T) :
    Pseudofunctor.ofPresheaf.objEquiv.{max (v + 1) u} (P := yoneda.obj X) (op V)
      (((Pseudofunctor.ofPresheaf.{max (v + 1) u} (yoneda.obj X)).map f.op.toLoc).toFunctor.obj
        ((discreteObjEquiv T).symm x)) = f ≫ x :=
  rfl

omit [CartesianMonoidalCategory C] [HasPullbacks C] in
private lemma op_toLoc_as_unop {A B : C} (f : A ⟶ B) : f.op.toLoc.as.unop = f :=
  rfl

omit [HasPullbacks C] [CartesianMonoidalCategory C] [GrpObj G] [ModObj G X] in
private lemma inv_comp_of_hom_comp {D : Type*} [Category D] {A B E F' H : D} (a : A ≅ B)
    (b : B ⟶ E) (c : A ⟶ F')
    (d : F' ≅ H) (e : H ≅ E) (h : a.hom ≫ b = c ≫ d.hom ≫ e.hom) :
    b ≫ e.inv ≫ d.inv = a.inv ≫ c := by
  rw [← cancel_epi a.hom, reassoc_of% h]
  simp

omit [HasPullbacks C] [CartesianMonoidalCategory C] [GrpObj G] [ModObj G X] in
private lemma comp_map_eqToHom_naturality {A A' O O' : Type*} [Category A] [Category A']
    [Category O] [Category O']
    (E : A ⥤ O) (E' : A' ⥤ O') (Pf : O ⥤ O') (Ff : A ⥤ A') (N : Ff ⋙ E' ≅ E ⋙ Pf)
    {S : O'} {B : O} {m0 m1 m2 : A} {n3 k : A'} (Cm : S ⟶ Pf.obj B) (n1 : B ⟶ E.obj m0)
    (φ1 : m0 ⟶ m1) (h : m1 = m2) (φ3 : Ff.obj m2 ⟶ n3) (nfx : S ⟶ E'.obj k)
    (mc : k ⟶ Ff.obj m0) (hc : Cm ≫ Pf.map n1 ≫ N.inv.app m0 = nfx ≫ E'.map mc) :
    Cm ≫ ((Pf.map n1 ≫ Pf.map (E.map φ1)) ≫ Pf.map (eqToHom (congrArg E.obj h))) ≫
        N.inv.app m2 ≫ E'.map φ3 =
      nfx ≫ E'.map (mc ≫ Ff.map (φ1 ≫ eqToHom h) ≫ φ3) := by
  subst h
  have hn := N.inv.naturality φ1
  simp only [Functor.comp_map] at hn
  simp only [eqToHom_refl, Functor.map_id, Category.comp_id, Category.assoc, reassoc_of% hn,
    reassoc_of% hc, Functor.map_comp]

omit [HasPullbacks C] [CartesianMonoidalCategory C] [GrpObj G] [ModObj G X] in
private lemma comp_map_comp_eqToHom {A' O' : Type*} [Category A'] [Category O'] (E' : A' ⥤ O')
    {S : O'}
    {k n m : A'} (nfx : S ⟶ E'.obj k) (ψ : k ⟶ n) (h : n = m) :
    (nfx ≫ E'.map ψ) ≫ eqToHom (congrArg E'.obj h) = nfx ≫ E'.map (ψ ≫ eqToHom h) := by
  subst h
  simp

/-- The composition condition for `toStackificationNatIso`, with the inverse isomorphisms. -/
private lemma toStackificationNatIso_inv_comp {U V' W : C} (q : V' ⟶ U) (r : W ⟶ V')
    (M : (actionCategory G X).obj (.mk (op U))) :
    (Obj.pullFunctorComp J (actionCategory G X) q r (r ≫ q) rfl).hom.app
        ((Obj.toObjFunctor.{v} J (actionCategory G X) U).obj M) ≫
      (Obj.pullFunctor J (actionCategory G X) r).map
        ((toStackificationNatIso.{v} J (actionCategory G X) q).inv.app M) ≫
      (toStackificationNatIso.{v} J (actionCategory G X) r).inv.app
        (((actionCategory G X).map q.op.toLoc).toFunctor.obj M) =
    (toStackificationNatIso.{v} J (actionCategory G X) (r ≫ q)).inv.app M ≫
      (Obj.toObjFunctor.{v} J (actionCategory G X) W).map
        (((actionCategory G X).mapComp' q.op.toLoc r.op.toLoc (r ≫ q).op.toLoc
          rfl).hom.toNatTrans.app M) := by
  have h := toStackificationNatIso_hom_app_comp_pullFunctorComp_hom_app.{v} J
    (actionCategory G X) q r M
  exact inv_comp_of_hom_comp ((toStackificationNatIso.{v} J (actionCategory G X) (r ≫ q)).app M) _ _
    ((toStackificationNatIso.{v} J (actionCategory G X) r).app _)
    ((Obj.pullFunctor J (actionCategory G X) r).mapIso
      ((toStackificationNatIso.{v} J (actionCategory G X) q).app M)) h

/-- The identifications `πAppIso x : π(x) ≅ point x` are compatible with restriction: the
naturality isomorphism of `π` at `x` along `f`, followed by the restriction of `πAppIso x` and
`pointPullbackIso x f`, is `πAppIso (f ≫ x)`. -/
theorem π_naturality_hom_app_comp_map_πAppIso_hom (x : T ⟶ X) (f : V ⟶ T) :
    ((π J (G := G) (X := X)).naturality f.op.toLoc).hom.toNatTrans.app
        ((discreteObjEquiv T).symm x) ≫
      ((actionQuotient G X J).map f.op.toLoc).toFunctor.map (πAppIso J x).hom ≫
        (pointPullbackIso J x f).hom = (πAppIso J (f ≫ x)).hom := by
  simp only [π, Pseudofunctor.yonedaPullbackObj_naturality,
    Pseudofunctor.yonedaPullbackNaturality_hom_toNatTrans_app,
    stackification_mapComp'_hom_toNatTrans_app, πAppIso_hom, pointPullbackIso_hom]
  dsimp only [objEquiv_symm', objEquiv_map_symm', op_toLoc_as_unop]
  -- The objects of the descent categories appear both as fibres of `[X/G]` and as `Obj`, whose
  -- categories agree only up to unfolding, so these rewrites are by `erw`.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, Functor.map_comp,
    Functor.map_comp]
  refine (comp_map_eqToHom_naturality (Obj.toObjFunctor.{v} J (actionCategory G X) T)
    (Obj.toObjFunctor.{v} J (actionCategory G X) V) (Obj.pullFunctor J (actionCategory G X) f)
    ((actionCategory G X).map f.op.toLoc).toFunctor
    (toStackificationNatIso.{v} J (actionCategory G X) f) _ _ _ ?h _ _ _
    (toStackificationNatIso_inv_comp J x f _)).trans ?_
  · exact congrArg _ (Category.comp_id x)
  refine Eq.trans ?_ (comp_map_comp_eqToHom _ _ _ (congrArg _ (Category.comp_id (f ≫ x)))).symm
  congr 2
  have hcomp : (actionCategory G X).mapComp' x.op.toLoc f.op.toLoc (f ≫ x).op.toLoc =
      eqToIso ((actionCategoryFunctor G X).map_comp x.op f.op) := by
    rw [Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso, Functor.toPseudofunctor'_mapComp]
    exact eqToIso_trans _ _
  apply Functor.Elements.hom_ext
  rw [hcomp]
  simp only [eqToIso.hom, Cat.eqToHom_app]
  -- The fibres of `actionCategory` are action categories only up to unfolding.
  erw [ActionCategory.comp_hom, ActionCategory.comp_hom, ActionCategory.comp_hom,
    ActionCategory.map_map_hom, ActionCategory.comp_hom]
  erw [ActionCategory.eqToHom_hom, ActionCategory.eqToHom_hom, ActionCategory.eqToHom_hom,
    ActionCategory.eqToHom_hom, ActionCategory.eqToHom_hom, ActionCategory.eqToHom_hom]
  have h1 : (1 : V ⟶ G) * (f ≫ ((1 : T ⟶ G) * 1)) * 1 = (1 : V ⟶ G) * 1 := by
    rw [mul_one, mul_one, one_mul, mul_one, MonObj.comp_one]
  exact h1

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
  exact (congrArg Subtype.val (πIsoEquiv_apply J _ _ _)).trans
    ((congrArg (fun m ↦ (homEquiv J _ _ m).val) key).trans
      ((homEquiv_pullback J _ _ f ((πAppIso J _).inv ≫ e.hom ≫ (πAppIso J _).hom)).trans
        (congrArg (f ≫ ·) (congrArg Subtype.val (πIsoEquiv_apply J _ _ e).symm))))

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
def toTwoFiberProduct :=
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
noncomputable def twoFiberProductEquivalence :=
  (toTwoFiberProduct J (G := G) (X := X)).equivalenceOfIsEquivalence

end CategoryTheory.ModObj.actionQuotient
