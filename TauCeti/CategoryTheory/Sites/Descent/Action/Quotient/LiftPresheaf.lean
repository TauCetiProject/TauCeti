/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Torsor

/-!
# The presheaf of lifts along the projection to a quotient

Let a group object `G` act on `X` in a cartesian monoidal category with a topology `J`, let
`π : X ⟶ [X/G]` be the projection to the quotient, and let `a` be an object of `[X/G]` over `T`.
`Torsor.lean` defines the lifts of `a` along `π` (`ModObj.actionQuotient.Lift`), the action of
the sections of `G` on them and their restriction `Lift.pullback` along a single map. This file
proves that restriction is functorial, up to the unit and composition isomorphisms of `[X/G]`,
and assembles the lifts into a presheaf of sets on the slice over `T`, with the sections of `G`
acting compatibly with restriction. This is the presheaf whose torsor property under `G`
expresses that `π` is a `G`-torsor (Stacks, Lemma 78.22.2 (04M9) for the groupoid of the
action); its sheaf property and its packaging as a torsor under the sheaf of points of `G` are
not done here.

The functoriality rests on two coherence statements for the identification
`pointPullbackIso x f` of the restriction of the point of `x` with the point of `f ≫ x`: along
an identity it is the unit isomorphism of `[X/G]` (`pointPullbackIso_id_hom`), and along a
composite it is the composition isomorphism followed by the two restrictions
(`mapComp'_hom_app_point`).

## Main definitions and results

* `ModObj.actionQuotient.pointPullbackIso_id_hom`, `mapComp'_hom_app_point`: the coherence of
  `pointPullbackIso` with the unit and composition isomorphisms of `[X/G]`.
* `ModObj.actionQuotient.Lift.map`: transport of lifts along an isomorphism of objects of
  `[X/G]`, compatible with the action (`Lift.map_smul`) and with restriction (`Lift.pullback_map`).
* `ModObj.actionQuotient.Lift.pullback_id`, `Lift.pullback_comp`: restriction of lifts along an
  identity and along a composite.
* `ModObj.actionQuotient.liftPresheaf`: the presheaf of lifts of `a` on `Over T`, with
  `liftPresheaf_map_smul` (restriction is equivariant), `liftPresheaf_bijective_smul_prod`
  (simply transitive action) and `exists_covering_nonempty_liftPresheaf` (local nonemptiness).

## References

* [Stacks Project, Lemma 78.22.2 (04M9)](https://stacks.math.columbia.edu/tag/04M9)
-/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory
open scoped MonObj

namespace CategoryTheory.ModObj.actionQuotient

universe v u

open TauCeti.Stack

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G X : C} [GrpObj G] [ModObj G X] (J : GrothendieckTopology C)
  [(actionCategory G X).IsPrestack J] {T V W : C}

-- Restriction along `Pf` of `n1 ≫ E.map (eqToHom h)`, followed by `N.inv` and `E'.map φ`, given
-- the equation `hc` for `n1` alone. Stated for arbitrary functors because the goal it is applied
-- to is not type correct at implicit transparency, so `rw` cannot move the `eqToHom` in place.
omit [HasPullbacks C] [CartesianMonoidalCategory C] [GrpObj G] [ModObj G X] in
private lemma comp_map_comp_eqToHom_naturality {A A' O O' : Type*} [Category A] [Category A']
    [Category O] [Category O'] (E : A ⥤ O) (E' : A' ⥤ O') (Pf : O ⥤ O') (Ff : A ⥤ A')
    (N : Ff ⋙ E' ≅ E ⋙ Pf) {S : O'} {B : O} {m1 m2 : A} {k n3 : A'} (Cm : S ⟶ Pf.obj B)
    (n1 : B ⟶ E.obj m1) (h : m1 = m2) (φ : Ff.obj m2 ⟶ n3) (nfx : S ⟶ E'.obj k)
    (mc : k ⟶ Ff.obj m1) (hc : Cm ≫ Pf.map n1 ≫ N.inv.app m1 = nfx ≫ E'.map mc) :
    Cm ≫ Pf.map (n1 ≫ E.map (eqToHom h)) ≫ N.inv.app m2 ≫ E'.map φ =
      nfx ≫ E'.map (mc ≫ Ff.map (eqToHom h) ≫ φ) := by
  subst h
  simp only [eqToHom_refl, Functor.map_id, Category.comp_id, Category.id_comp, Functor.map_comp]
  rw [reassoc_of% hc]

-- An `eqToHom` between images of `E'` is the image of an `eqToHom`; for the same reason as above.
omit [HasPullbacks C] [CartesianMonoidalCategory C] [GrpObj G] [ModObj G X] in
private lemma comp_map_comp_eqToHom_of_eq {A' O' : Type*} [Category A'] [Category O']
    (E' : A' ⥤ O') {S : O'} {k n m : A'} (nfx : S ⟶ E'.obj k) (ψ : k ⟶ n) (h : n = m) :
    (nfx ≫ E'.map ψ) ≫ eqToHom (congrArg E'.obj h) = nfx ≫ E'.map (ψ ≫ eqToHom h) := by
  subst h
  simp

/-- The identifications `pointPullbackIso` are compatible with the composition isomorphisms of
`[X/G]`: restricting the point of `x` along `h ≫ f` and identifying it with the point of
`(h ≫ f) ≫ x` is the same as restricting along `f`, then along `h`, and identifying in two
steps. -/
theorem mapComp'_hom_app_point (x : T ⟶ X) (f : V ⟶ T) (h : W ⟶ V) :
    ((actionQuotient G X J).mapComp' f.op.toLoc h.op.toLoc (h ≫ f).op.toLoc).hom.toNatTrans.app
        (point J (G := G) x) ≫
      ((actionQuotient G X J).map h.op.toLoc).toFunctor.map (pointPullbackIso J x f).hom ≫
        (pointPullbackIso J (f ≫ x) h).hom =
    (pointPullbackIso J x (h ≫ f)).hom ≫
      eqToHom (congrArg (point J (G := G)) (Category.assoc h f x)) := by
  simp only [stackification_mapComp'_hom_toNatTrans_app, pointPullbackIso_hom]
  -- Move the `eqToHom` restricted along `h` past `toStackificationNatIso h` and apply the
  -- composition condition of the naturality isomorphisms of the stackification embedding.
  refine (comp_map_comp_eqToHom_naturality
    (Stackification.Obj.toObjFunctor.{v} J (actionCategory G X) V)
    (Stackification.Obj.toObjFunctor.{v} J (actionCategory G X) W)
    (Stackification.Obj.pullFunctor J (actionCategory G X) h)
    ((actionCategory G X).map h.op.toLoc).toFunctor
    (toStackificationNatIso.{v} J (actionCategory G X) h) _ _ _ _ _ _
    (pullFunctorComp_hom_app_comp_toStackificationNatIso_inv_app.{v} J
      (actionCategory G X) f h _)).trans ?_
  -- It remains to compare two morphisms of the fibre of the action prestack, through labels.
  have hcomp : (actionCategory G X).mapComp' f.op.toLoc h.op.toLoc (h ≫ f).op.toLoc =
      eqToIso ((actionCategoryFunctor G X).map_comp f.op h.op) := by
    rw [Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso, Functor.toPseudofunctor'_mapComp]
    exact eqToIso_trans _ _
  refine Eq.trans ?_
    (comp_map_comp_eqToHom_of_eq _ _ _ (congrArg _ (Category.assoc h f x))).symm
  congr 2
  apply Functor.Elements.hom_ext
  rw [hcomp]
  simp only [eqToIso.hom, Cat.eqToHom_app]
  -- The points are objects of `ActionCategory (W ⟶ G) (W ⟶ X)`, which is the fibre of
  -- `actionCategory G X` only after unfolding, so the label lemmas are applied by `erw`.
  erw [ActionCategory.comp_hom, ActionCategory.comp_hom, ActionCategory.map_map_hom]
  erw [ActionCategory.eqToHom_hom, ActionCategory.eqToHom_hom, ActionCategory.comp_hom,
    ActionCategory.eqToHom_hom, ActionCategory.eqToHom_hom]
  erw [ActionCategory.eqToHom_hom]
  have h1 : (1 : W ⟶ G) * (h ≫ (1 : V ⟶ G)) * 1 = (1 : W ⟶ G) * 1 := by
    rw [mul_one, mul_one, one_mul, MonObj.comp_one]
  exact h1

/-- The identification `pointPullbackIso` along an identity is the unit isomorphism of `[X/G]`. -/
theorem pointPullbackIso_id_hom (x : T ⟶ X) :
    (pointPullbackIso J x (𝟙 T)).hom ≫
      eqToHom (congrArg (point J (G := G)) (Category.id_comp x)) =
    ((actionQuotient G X J).mapId (.mk (op T))).hom.toNatTrans.app (point J (G := G) x) := by
  simp only [stackification_mapId_hom_toNatTrans_app, pointPullbackIso_hom]
  refine (comp_map_comp_eqToHom_of_eq
    (Stackification.Obj.toObjFunctor.{v} J (actionCategory G X) T) _ _
    (congrArg (ActionCategory.objEquiv (T ⟶ G) (T ⟶ X)) (Category.id_comp x))).trans ?_
  refine (Iso.inv_comp_eq ((toStackificationNatIso.{v} J (actionCategory G X) (𝟙 T)).app
    (ActionCategory.objEquiv (T ⟶ G) (T ⟶ X) x))).2 ?_
  refine Eq.trans ?_ (toStackificationNatIso_hom_app_comp_pullFunctorId_hom_app.{v} J
    (actionCategory G X) (ActionCategory.objEquiv (T ⟶ G) (T ⟶ X) x)).symm
  congr 1
  apply Functor.Elements.hom_ext
  have hid : (actionCategory G X).mapId' (𝟙 T).op.toLoc (by simp) =
      eqToIso ((actionCategoryFunctor G X).map_id (op T)) := by
    simp only [Pseudofunctor.mapId', PrelaxFunctor.map₂Iso_eqToIso,
      Functor.toPseudofunctor'_mapId]
    exact eqToIso_trans _ _
  rw [hid]
  simp only [eqToIso.hom, Cat.eqToHom_app]
  -- As in `mapComp'_hom_app_point`, the label lemmas are applied by `erw`.
  erw [ActionCategory.comp_hom, ActionCategory.eqToHom_hom, ActionCategory.eqToHom_hom]
  erw [ActionCategory.eqToHom_hom]
  exact mul_one (1 : T ⟶ G)

/-- `pointPullbackIso_id_hom` with the identification inverted. -/
theorem pointPullbackIso_inv_comp_mapId (x : T ⟶ X) :
    (pointPullbackIso J x (𝟙 T)).inv ≫
      ((actionQuotient G X J).mapId (.mk (op T))).hom.toNatTrans.app (point J (G := G) x) =
    eqToHom (congrArg (point J (G := G)) (Category.id_comp x)) := by
  rw [← pointPullbackIso_id_hom, Iso.inv_hom_id_assoc]

/-- `mapComp'_hom_app_point` with the identification along `h ≫ f` inverted. -/
theorem pointPullbackIso_inv_comp_mapComp' (x : T ⟶ X) (f : V ⟶ T) (h : W ⟶ V) :
    (pointPullbackIso J x (h ≫ f)).inv ≫
      ((actionQuotient G X J).mapComp' f.op.toLoc h.op.toLoc (h ≫ f).op.toLoc).hom.toNatTrans.app
        (point J (G := G) x) =
    eqToHom (congrArg (point J (G := G)) (Category.assoc h f x)) ≫
      (pointPullbackIso J (f ≫ x) h).inv ≫
        ((actionQuotient G X J).map h.op.toLoc).toFunctor.map (pointPullbackIso J x f).inv := by
  rw [Iso.inv_comp_eq, ← reassoc_of% mapComp'_hom_app_point, Iso.hom_inv_id_assoc]
  exact (Category.comp_id _).symm.trans (congrArg _ (((actionQuotient G X J).map
    h.op.toLoc).toFunctor.mapIso (pointPullbackIso J x f)).hom_inv_id.symm)

omit [HasPullbacks C] [CartesianMonoidalCategory C] [GrpObj G] [ModObj G X] in
private lemma comp_map_eq_of_isoId {D : Type*} [Category D] (M : D ⥤ D) (N : M ≅ 𝟭 D)
    {P Q A : D} (i : Q ⟶ M.obj P) (φ : P ⟶ A) (e : Q ⟶ P) (h : i ≫ N.hom.app P = e) :
    i ≫ M.map φ = e ≫ φ ≫ N.inv.app A := by
  rw [← h, ← NatIso.naturality_2 N φ]
  simp

omit [HasPullbacks C] [CartesianMonoidalCategory C] [GrpObj G] [ModObj G X] in
private lemma comp_map_eq_of_isoComp {D₁ D₂ D₃ : Type*} [Category D₁] [Category D₂]
    [Category D₃] (M₁ : D₁ ⥤ D₂) (M₂ : D₂ ⥤ D₃) (M : D₁ ⥤ D₃) (N : M ≅ M₁ ⋙ M₂) {P A : D₁}
    {Q R : D₃} {S : D₂} (i : Q ⟶ M.obj P) (φ : P ⟶ A) (q : Q ⟶ R) (j : R ⟶ M₂.obj S)
    (k : S ⟶ M₁.obj P) (h : i ≫ N.hom.app P = q ≫ j ≫ M₂.map k) :
    i ≫ M.map φ = q ≫ (j ≫ M₂.map (k ≫ M₁.map φ)) ≫ N.inv.app A := by
  rw [← NatIso.naturality_2 N φ, reassoc_of% h]
  simp

omit [HasPullbacks C] [CartesianMonoidalCategory C] [GrpObj G] [ModObj G X] in
private lemma inv_comp_inv_eq_id {D : Type*} [Category D] {A B : D} (f : A ≅ B) (g : B ≅ A)
    (h : f.hom ≫ g.hom = 𝟙 A) : g.inv ≫ f.inv = 𝟙 A := by
  rw [← (Iso.hom_comp_eq_id f).1 h, Iso.inv_hom_id]

omit [HasPullbacks C] [CartesianMonoidalCategory C] [GrpObj G] [ModObj G X] in
private lemma symm_trans_symm_eq {D D' : Type*} [Category D] [Category D'] (F : D ⥤ D')
    {P R : D'} {P' S : D} (A : P ≅ F.obj S) (B : R ≅ P) (C : P' ≅ S) (E : R ≅ F.obj P')
    (h : E.hom ≫ F.map C.hom = B.hom ≫ A.hom) :
    A.symm ≪≫ B.symm = F.mapIso C.symm ≪≫ E.symm := by
  ext
  rw [← cancel_epi (B.hom ≫ A.hom)]
  conv_rhs => rw [← h]
  simp

namespace Lift

variable {J} {a b c : (actionQuotient G X J).obj (.mk (op T))}

/-- Transport of a lift of `a` along an isomorphism `a ≅ b`. -/
@[expose] def map (e : a ≅ b) (l : Lift J a) : Lift J b where
  x := l.x
  iso := l.iso ≪≫ e

@[simp]
theorem map_x (e : a ≅ b) (l : Lift J a) : (l.map e).x = l.x :=
  (rfl)

@[simp]
theorem map_iso (e : a ≅ b) (l : Lift J a) : (l.map e).iso = l.iso ≪≫ e :=
  (rfl)

@[simp]
theorem map_refl (l : Lift J a) : l.map (Iso.refl a) = l := by
  simp [map]

theorem map_map (e : a ≅ b) (e' : b ≅ c) (l : Lift J a) :
    (l.map e).map e' = l.map (e ≪≫ e') := by
  simp [map]

theorem map_congr {e e' : a ≅ b} (h : e = e') (l : Lift J a) : l.map e = l.map e' := by
  rw [h]

/-- Transport of lifts is equivariant. -/
theorem map_smul (e : a ≅ b) (g : T ⟶ G) (l : Lift J a) : (g • l).map e = g • l.map e := by
  simp [map, HSMul.hSMul, SMul.smul]

/-- Restriction commutes with transport of lifts. -/
theorem pullback_map (f : V ⟶ T) (e : a ≅ b) (l : Lift J a) :
    pullback f (l.map e) =
      (pullback f l).map (((actionQuotient G X J).map f.op.toLoc).toFunctor.mapIso e) := by
  refine ext rfl ?_
  change _ = 𝟙 _ ≫ _
  simp [pullback, map]

/-- Restriction of lifts along an identity is transport along the unit isomorphism of
`[X/G]`. -/
theorem pullback_id (l : Lift J a) :
    pullback (𝟙 T) l = l.map ((Cat.Hom.toNatIso
      ((actionQuotient G X J).mapId (.mk (op T)))).app a).symm := by
  refine ext (Category.id_comp l.x) ?_
  exact comp_map_eq_of_isoId _ (Cat.Hom.toNatIso ((actionQuotient G X J).mapId (.mk (op T))))
    _ l.iso.hom _ (pointPullbackIso_inv_comp_mapId J l.x)

/-- Restriction of lifts along a composite is restriction in two steps, followed by transport
along the composition isomorphism of `[X/G]`. -/
theorem pullback_comp (f : V ⟶ T) (h : W ⟶ V) (l : Lift J a) :
    pullback (h ≫ f) l = (pullback h (pullback f l)).map ((Cat.Hom.toNatIso
      ((actionQuotient G X J).mapComp' f.op.toLoc h.op.toLoc (h ≫ f).op.toLoc)).app a).symm := by
  refine ext (Category.assoc h f l.x) ?_
  exact comp_map_eq_of_isoComp _ _ _ (Cat.Hom.toNatIso
      ((actionQuotient G X J).mapComp' f.op.toLoc h.op.toLoc (h ≫ f).op.toLoc)) _ l.iso.hom _ _ _
    (pointPullbackIso_inv_comp_mapComp' J l.x f h)

/-- The unit law of the restriction of lifts of `(u^*) a`: restricting along the identity and
transporting back along the composition isomorphism gives the original lift. -/
theorem map_pullback_id (u : V ⟶ T) (hu : u.op.toLoc ≫ (𝟙 V).op.toLoc = u.op.toLoc)
    (l : Lift J (((actionQuotient G X J).map u.op.toLoc).toFunctor.obj a)) :
    (pullback (𝟙 V) l).map ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' u.op.toLoc
      (𝟙 V).op.toLoc u.op.toLoc hu)).app a).symm = l := by
  rw [pullback_id]
  refine (map_map _ _ _).trans ((map_congr ?_ l).trans (map_refl l))
  have h := (actionQuotient G X J).mapComp'_hom_app_comp_mapId'_hom_app
    (𝟙 (LocallyDiscrete.mk (op V))) rfl u.op.toLoc hu a
  rw [Pseudofunctor.mapId'_eq_mapId] at h
  exact Iso.ext (inv_comp_inv_eq_id _ _ h)

/-- The composition law of the restriction of lifts of `(u₀^*) a` along `p` and then `q`, each
followed by transport along the composition isomorphism of `[X/G]`. -/
theorem map_pullback_comp {V₀ V₁ V₂ : C} (u₀ : V₀ ⟶ T) (u₁ : V₁ ⟶ T) (u₂ : V₂ ⟶ T)
    (p : V₁ ⟶ V₀) (q : V₂ ⟶ V₁) (hp : u₀.op.toLoc ≫ p.op.toLoc = u₁.op.toLoc)
    (hq : u₁.op.toLoc ≫ q.op.toLoc = u₂.op.toLoc)
    (hqp : u₀.op.toLoc ≫ (q ≫ p).op.toLoc = u₂.op.toLoc)
    (l : Lift J (((actionQuotient G X J).map u₀.op.toLoc).toFunctor.obj a)) :
    (pullback (q ≫ p) l).map ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' u₀.op.toLoc
      (q ≫ p).op.toLoc u₂.op.toLoc hqp)).app a).symm =
    (pullback q ((pullback p l).map ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp'
      u₀.op.toLoc p.op.toLoc u₁.op.toLoc hp)).app a).symm)).map ((Cat.Hom.toNatIso
        ((actionQuotient G X J).mapComp' u₁.op.toLoc q.op.toLoc u₂.op.toLoc hq)).app a).symm := by
  rw [pullback_comp, pullback_map, map_map, map_map]
  refine map_congr ?_ _
  have h := (actionQuotient G X J).mapComp'_hom_app_comp_map_mapComp'_hom_app u₀.op.toLoc
    p.op.toLoc q.op.toLoc u₁.op.toLoc (q ≫ p).op.toLoc u₂.op.toLoc hp rfl hq hqp a
  exact symm_trans_symm_eq ((actionQuotient G X J).map q.op.toLoc).toFunctor
    ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' p.op.toLoc q.op.toLoc
      (q ≫ p).op.toLoc rfl)).app _)
    ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' u₀.op.toLoc (q ≫ p).op.toLoc
      u₂.op.toLoc hqp)).app a)
    ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' u₀.op.toLoc p.op.toLoc
      u₁.op.toLoc hp)).app a)
    ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' u₁.op.toLoc q.op.toLoc
      u₂.op.toLoc hq)).app a) h

end Lift

/-- The presheaf of lifts of an object `a` of `[X/G]` over `T` on the slice over `T`: its
sections over `u : U ⟶ T` are the lifts of `u^* a`, restricted by `Lift.pullback` followed by
the composition isomorphism of `[X/G]`. -/
@[expose] def liftPresheaf (a : (actionQuotient G X J).obj (.mk (op T))) :
    (Over T)ᵒᵖ ⥤ Type v where
  obj U := Lift J (((actionQuotient G X J).map U.unop.hom.op.toLoc).toFunctor.obj a)
  map {U U'} g := ↾fun l ↦ (Lift.pullback g.unop.left l).map ((Cat.Hom.toNatIso
    ((actionQuotient G X J).mapComp' U.unop.hom.op.toLoc g.unop.left.op.toLoc
      U'.unop.hom.op.toLoc (congrArg (fun k ↦ k.op.toLoc) (Over.w g.unop)))).app a).symm
  map_id U := by
    ext l
    exact Lift.map_pullback_id _ _ l
  map_comp g g' := by
    ext l
    exact Lift.map_pullback_comp _ _ _ _ _ _ _ _ l

theorem liftPresheaf_obj (a : (actionQuotient G X J).obj (.mk (op T))) (U : (Over T)ᵒᵖ) :
    (liftPresheaf J a).obj U =
      Lift J (((actionQuotient G X J).map U.unop.hom.op.toLoc).toFunctor.obj a) :=
  (rfl)

theorem liftPresheaf_map_apply (a : (actionQuotient G X J).obj (.mk (op T)))
    {U U' : (Over T)ᵒᵖ} (g : U ⟶ U') (l : (liftPresheaf J a).obj U) :
    (liftPresheaf J a).map g l = (Lift.pullback g.unop.left l).map ((Cat.Hom.toNatIso
      ((actionQuotient G X J).mapComp' U.unop.hom.op.toLoc g.unop.left.op.toLoc
        U'.unop.hom.op.toLoc (congrArg (fun k ↦ k.op.toLoc) (Over.w g.unop)))).app a).symm :=
  (rfl)

/-- The sections of `G` over `U` act on the sections of the presheaf of lifts over `U`. -/
instance instMulActionLiftPresheafObj (a : (actionQuotient G X J).obj (.mk (op T)))
    (U : (Over T)ᵒᵖ) : MulAction (U.unop.left ⟶ G) ((liftPresheaf J a).obj U) :=
  inferInstanceAs (MulAction _ (Lift J _))

/-- Restriction in the presheaf of lifts is equivariant. -/
theorem liftPresheaf_map_smul (a : (actionQuotient G X J).obj (.mk (op T)))
    {U U' : (Over T)ᵒᵖ} (g : U ⟶ U') (s : U.unop.left ⟶ G) (l : (liftPresheaf J a).obj U) :
    (liftPresheaf J a).map g (s • l) = (g.unop.left ≫ s) • (liftPresheaf J a).map g l :=
  (congrArg (Lift.map _) (Lift.pullback_smul _ _ _)).trans (Lift.map_smul _ _ _)

/-- The sections of `G` act simply transitively on the sections of the presheaf of lifts. -/
theorem liftPresheaf_bijective_smul_prod (a : (actionQuotient G X J).obj (.mk (op T)))
    (U : (Over T)ᵒᵖ) :
    Function.Bijective
      fun p : (U.unop.left ⟶ G) × (liftPresheaf J a).obj U ↦ (p.1 • p.2, p.2) :=
  Lift.bijective_smul_prod

/-- The presheaf of lifts is locally nonempty: over every `u : U ⟶ T` it has sections after
restriction along the arrows of a covering sieve of `U`. -/
theorem exists_covering_nonempty_liftPresheaf (a : (actionQuotient G X J).obj (.mk (op T)))
    (U : Over T) :
    ∃ R ∈ J U.left, ∀ ⦃V : C⦄ (f : V ⟶ U.left), R f →
      Nonempty ((liftPresheaf J a).obj (op (Over.mk (f ≫ U.hom)))) := by
  obtain ⟨R, hR, h⟩ := exists_covering_nonempty_lift J
    (((actionQuotient G X J).map U.hom.op.toLoc).toFunctor.obj a)
  refine ⟨R, hR, fun V f hf ↦ ?_⟩
  obtain ⟨l⟩ := h f hf
  exact ⟨l.map ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' U.hom.op.toLoc f.op.toLoc
    (f ≫ U.hom).op.toLoc)).app a).symm⟩

end CategoryTheory.ModObj.actionQuotient
