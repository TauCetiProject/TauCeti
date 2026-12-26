/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.AutomorphismGroup
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying.Torsor
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Isom
public import TauCeti.CategoryTheory.Sites.Descent.IsGerbe

/-!
# A gerbe with an object is a classifying stack

Let `F` be a stack in groupoids on a site `(C, J)` with pullbacks and `x` an object of `F` over `U`.
The automorphisms of the restrictions of `x` form a sheaf of groups `Aut x` on the slice site over
`U` (`CategoryTheory.Pseudofunctor.automorphismGroup`). There is a canonical fully faithful morphism
`B(Aut x) ⟶ F|_U` from the classifying stack, which sends the trivial torsor to `x` and an
automorphism of the trivial torsor, that is a section of `Aut x`, to the automorphism of `x` which
it is. If `F` is a gerbe, every object of `F|_U` is locally isomorphic to a restriction of `x`, so
this morphism is an equivalence (`TauCeti.Stack.gerbeClassifyingEquivalence`), and `F|_U` is
equivalent to the stack of torsors under `Aut x` (`TauCeti.Stack.gerbeTorsorEquivalence`).

No commutativity is assumed. For a gerbe banded by a sheaf of abelian groups `A`, the equivalence
with the stack of `A`-torsors is
`CategoryTheory.Pseudofunctor.AbelianBanding.neutralizationTorsorEquivalence`.

## Main declarations

* `CategoryTheory.Pseudofunctor.constantObject F x P`: for a presheaf `P` on the slice over `U`, the
  strong transformation `P ⟶ F|_U` which sends every section over `T` to the restriction of `x` to
  `T`.
* `TauCeti.CategoryTheory.GroupoidObject.automorphismGroupHom F x J`: the morphism from the action
  groupoid of `Aut x` on the point to the groupoid of isomorphisms of `constantObject F x`, and
  `TauCeti.CategoryTheory.GroupoidObject.isRestriction_automorphismGroupHom`.
* `TauCeti.Stack.classifyingOfObject J F x`: the canonical morphism `B(Aut x) ⟶ F|_U`.
* `TauCeti.Stack.gerbeClassifyingEquivalence J F x`,
  `TauCeti.Stack.gerbeTorsorEquivalence J F x`: the equivalences for a gerbe.

## References

* [Stacks Project, Lemma 101.28.6](https://stacks.math.columbia.edu/tag/06QB)
-/

public noncomputable section

universe w' w v' u' v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

open StrongTrans

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}) {U : C}
  (x : F.obj (.mk (op U))) (P : (Over U)ᵒᵖ ⥤ Type w)

/-- The comparison of the restriction of `x` to `V` with the restriction to `V` of its restriction
to `T`, for a morphism `V ⟶ T` over `U`. -/
def restrictObjectIso {T V : (Over U)ᵒᵖ} (f : T ⟶ V) :
    (F.map V.unop.hom.op.toLoc).toFunctor.obj x ≅
      ((F.over U).map f.toLoc).toFunctor.obj ((F.map T.unop.hom.op.toLoc).toFunctor.obj x) :=
  F.compIso T.unop.hom.op f.unop.left.op V.unop.hom.op (by rw [← op_comp, Over.w]) x

/-- The definition of `restrictObjectIso`, whose body is not exposed. -/
lemma restrictObjectIso_def {T V : (Over U)ᵒᵖ} (f : T ⟶ V) : F.restrictObjectIso x f =
    F.compIso T.unop.hom.op f.unop.left.op V.unop.hom.op (by rw [← op_comp, Over.w]) x :=
  (rfl)

/-- The comparison `restrictObjectIso` for an identity is given by the unit of `F|_U`. -/
lemma restrictObjectIso_id_hom_comp_mapId (T : (Over U)ᵒᵖ) :
    (F.restrictObjectIso x (𝟙 T)).hom ≫ ((F.over U).mapId (.mk T)).hom.toNatTrans.app _ = 𝟙 _ := by
  have h : ((F.over U).mapId (.mk T)).hom.toNatTrans.app
      ((F.map T.unop.hom.op.toLoc).toFunctor.obj x) = (F.idIso _).hom := by
    rw [comp_mapId]
    -- The unit of the pseudofunctor of `Over.forget U` is an identity by definition.
    change (F.map₂ (𝟙 (𝟙 (op T.unop.left)).toLoc) ≫ (F.mapId _).hom).toNatTrans.app _ = _
    rw [F.map₂_id]
    exact Category.id_comp ((F.mapId (.mk (op T.unop.left))).hom.toNatTrans.app
      ((F.map T.unop.hom.op.toLoc).toFunctor.obj x))
  exact (congrArg₂ (· ≫ ·) (F.compIso_comp_id_hom T.unop.hom.op x) h).trans (Iso.inv_hom_id _)

/-- The comparison `restrictObjectIso` for a composite is given by the compositor of `F|_U`. -/
lemma restrictObjectIso_comp_hom_comp_mapComp {T V W : (Over U)ᵒᵖ} (f : T ⟶ V) (g : V ⟶ W) :
    (F.restrictObjectIso x (f ≫ g)).hom ≫
        ((F.over U).mapComp f.toLoc g.toLoc).hom.toNatTrans.app _ =
      (F.restrictObjectIso x g).hom ≫
        ((F.over U).map g.toLoc).toFunctor.map (F.restrictObjectIso x f).hom := by
  have h : ((F.over U).mapComp f.toLoc g.toLoc).hom.toNatTrans.app
      ((F.map T.unop.hom.op.toLoc).toFunctor.obj x) =
        (F.compIso f.unop.left.op g.unop.left.op (f ≫ g).unop.left.op rfl _).hom := by
    rw [comp_mapComp_eq_mapComp']
    rfl
  exact (congrArg (_ ≫ ·) h).trans (F.compIso_hom_comp_map_compIso_hom T.unop.hom.op
    f.unop.left.op g.unop.left.op V.unop.hom.op (f ≫ g).unop.left.op W.unop.hom.op _ rfl _ x).symm

private lemma constantObject_id_aux {D : Type*} [Category* D] {a b : D} {f : a ⟶ b} {g : b ⟶ a}
    {i j k : a ⟶ a} (h : f ≫ g = 𝟙 a) (hi : i = 𝟙 a) (hj : j = 𝟙 a) (hk : k = 𝟙 a) :
    f ≫ g = i ≫ j ≫ k := by
  simp [h, hi, hj, hk]

private lemma constantObject_comp_aux {D : Type*} [Category* D] {a b c d : D} {f : a ⟶ b}
    {g : b ⟶ c} {f' : a ⟶ d} {g' : d ⟶ c} {i : a ⟶ a} {j : a ⟶ a} {k : d ⟶ d} {l : c ⟶ c}
    (h : f ≫ g = f' ≫ g') (hi : i = 𝟙 _) (hj : j = 𝟙 _) (hk : k = 𝟙 _) (hl : l = 𝟙 _) :
    f ≫ g = i ≫ j ≫ f' ≫ k ≫ g' ≫ l := by
  simp [h, hi, hj, hk, hl]

/-- The component of `constantObject F x P` over `T`: the constant functor at the restriction of `x`
to `T`. -/
@[expose] def constantObjectApp (T : LocallyDiscrete (Over U)ᵒᵖ) :
    (ofPresheaf.{w'} P).obj T ⟶ (F.over U).obj T :=
  ((Functor.const ((ofPresheaf.{w'} P).obj T)).obj
    ((F.map T.as.unop.hom.op.toLoc).toFunctor.obj x)).toCatHom

/-- The naturality isomorphism of `constantObject F x P`, with components `restrictObjectIso`. -/
@[expose] def constantObjectNaturality {T V : LocallyDiscrete (Over U)ᵒᵖ} (f : T ⟶ V) :
    (ofPresheaf.{w'} P).map f ≫ constantObjectApp F x P V ≅
      constantObjectApp F x P T ≫ (F.over U).map f :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun _ ↦ F.restrictObjectIso x f.as) (fun _ ↦ by
    exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg _ (Functor.map_id _ _).symm))))

/-- The strong transformation from a presheaf `P` on the slice over `U` to `F|_U` which sends every
section of `P` over `T` to the restriction of `x` to `T`. If `P` is the point, it is the section of
`F|_U` given by `x`.

The body is exposed because its values are, by definition, the restrictions of `x`. -/
@[expose] def constantObject : ofPresheaf.{w'} P ⟶ F.over U where
  app T := constantObjectApp F x P T
  naturality f := constantObjectNaturality F x P f
  naturality_naturality η := naturality_naturality_of_locallyDiscrete _ _ _ _ η
  naturality_id T := by
    ext p
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
    exact constantObject_id_aux (F.restrictObjectIso_id_hom_comp_mapId x T.as) rfl
      (Cat.leftUnitor_hom_app _ _) (Cat.rightUnitor_inv_app _ _)
  naturality_comp f g := by
    ext p
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
    exact constantObject_comp_aux (F.restrictObjectIso_comp_hom_comp_mapComp x f.as g.as) rfl
      rfl rfl rfl

variable {P}

/-- The comparison of `constantObject F x P` with restriction is `restrictObjectIso F x`. -/
lemma objAppIso_constantObject_hom {T V : (Over U)ᵒᵖ} (f : T ⟶ V) (p : P.obj T) :
    (objAppIso (F.constantObject x P) (a := .mk T) (b := .mk V) f.toLoc p).hom =
      (F.restrictObjectIso x f).hom :=
  objAppIso_hom _ _ _

/-- The comparison of `constantObject F x P` with restriction is `restrictObjectIso F x`. -/
lemma objAppIso_constantObject_inv {T V : (Over U)ᵒᵖ} (f : T ⟶ V) (p : P.obj T) :
    (objAppIso (F.constantObject x P) (a := .mk T) (b := .mk V) f.toLoc p).inv =
      (F.restrictObjectIso x f).inv :=
  objAppIso_inv _ _ _

variable {F}

/-- If any two objects of `F` over the same base are locally isomorphic and `P` has a section over
every object, then every object of `F|_U` is locally isomorphic to a restriction of `x`. -/
theorem isLocallyEssSurj_constantObject {J : GrothendieckTopology C} [F.IsGerbe J]
    [∀ T, Nonempty (P.obj T)] : (F.constantObject x P).IsLocallyEssSurj (J.over U) where
  exists_covering_lift {T} y := by
    obtain ⟨R, hR, h⟩ := IsGerbe.exists_covering_iso (F := F.over U) (J := J.over U)
      ((F.map T.hom.op.toLoc).toFunctor.obj x) y
    exact ⟨R, hR, fun V f hf ↦ ⟨(ofPresheaf.objEquiv (op V)).symm (Classical.arbitrary _),
      ⟨F.restrictObjectIso x f.op ≪≫ (h f hf).some⟩⟩⟩

end CategoryTheory.Pseudofunctor

namespace TauCeti.CategoryTheory.GroupoidObject

open CategoryTheory.Sheaf CategoryTheory.Sheaf.MulActionSheaf StrongTrans

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}) {U : C}
  (x : F.obj (.mk (op U))) (J : GrothendieckTopology C) [F.IsPrestack J]
  [∀ T : LocallyDiscrete (Over U)ᵒᵖ, IsGroupoid ((F.over U).obj T)]

/-- The morphism from the action groupoid of the sheaf of automorphisms of `x` on the point to the
groupoid of isomorphisms of the strong transformation from the point given by `x`: it sends an
automorphism to itself. -/
def automorphismGroupHom :
    Hom (point (F.automorphismGroup x J)).actionGroupoid
      (isom (F.constantObject x (point (F.automorphismGroup x J)).sheaf.obj)) where
  homX := 𝟙 _
  homR :=
    { app T := ↾fun a : Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj x) × PUnit ↦
        (⟨a.2, a.2, a.1.asIso.hom⟩ : IsomArrow (F.constantObject x _) T)
      naturality T V f := by
        ext a
        refine congrArg (IsomArrow.mk (h := F.constantObject x _) _ _)
          ((F.automorphismPresheaf_map_hom_eq_mapComp' x f a.1).trans ?_)
        rw [objAppIso_constantObject_hom, objAppIso_constantObject_inv, restrictObjectIso_def]
        rfl }
  s_homR _ _ := rfl
  t_homR _ _ := rfl
  homR_c T a b _ := congrArg (IsomArrow.mk (h := F.constantObject x _) _ _)
    (congrArg (a.1.asIso.hom ≫ ·) ((congrArg (· ≫ b.1.asIso.hom)
      (objAppMap_rfl (F.constantObject x _) (a := .mk T) _)).trans (Category.id_comp _))).symm

/-- The morphism `automorphismGroupHom` is the identity on objects. -/
@[simp]
lemma automorphismGroupHom_homX : (automorphismGroupHom F x J).homX = 𝟙 _ :=
  (rfl)

/-- The morphism `automorphismGroupHom` sends an automorphism to itself. -/
@[simp]
lemma automorphismGroupHom_homR_app_apply {T : (Over U)ᵒᵖ}
    (a : (F.automorphismPresheaf x).obj T) (p : PUnit) :
    (automorphismGroupHom F x J).homR.app T (a, p) =
      (⟨p, p, (Aut.asIso a).hom⟩ : IsomArrow (F.constantObject x _) T) :=
  (rfl)

/-- The action groupoid of the sheaf of automorphisms of `x` on the point is the groupoid of
isomorphisms of the strong transformation from the point given by `x`. -/
theorem isRestriction_automorphismGroupHom : (automorphismGroupHom F x J).IsRestriction :=
  (Hom.isRestriction_iff _).2 fun T p _ (r : IsomArrow (F.constantObject x _) T) _ _ ↦
    ⟨(Aut.of (X := (F.map T.unop.hom.op.toLoc).toFunctor.obj x) r.iso, p), ⟨rfl, rfl, rfl⟩,
      fun b ⟨hb, _, _⟩ ↦ Prod.ext (Aut.ext (Iso.ext (by subst hb; rfl))) rfl⟩

end TauCeti.CategoryTheory.GroupoidObject

namespace TauCeti.Stack

open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject StrongTrans
open CategoryTheory.Sheaf CategoryTheory.Sheaf.MulActionSheaf

section Object

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max (w + 1) u v}) [F.IsStack J] {U : C}
  [∀ T : LocallyDiscrete (Over U)ᵒᵖ, IsGroupoid ((F.over U).obj T)] (x : F.obj (.mk (op U)))

/-- The canonical morphism `B(Aut x) ⟶ F|_U` from the classifying stack of the sheaf of
automorphisms of an object `x` of `F` over `U` to the restriction of `F` to the slice over `U`. It
sends the trivial torsor to `x` (`classifyingOfObjectTrivialIso`). -/
def classifyingOfObject : classifying (J.over U) (F.automorphismGroup x J) ⟶ F.over U :=
  quotient.map (J.over U) (automorphismGroupHom F x J) ≫
    quotient.isomDesc (J.over U) (F.constantObject x _)

/-- The definition of `classifyingOfObject`, whose body is not exposed. -/
lemma classifyingOfObject_def : classifyingOfObject J F x =
    quotient.map (J.over U) (automorphismGroupHom F x J) ≫
      quotient.isomDesc (J.over U) (F.constantObject x _) :=
  (rfl)

/-- The restriction of `B(Aut x) ⟶ F|_U` to the prestack of the action groupoid of `Aut x` on the
point. -/
def unitCompClassifyingOfObjectIso :
    quotient.unit (J.over U) (point (F.automorphismGroup x J)).actionGroupoid ≫
        classifyingOfObject J F x ≅
      (automorphismGroupHom F x J).toPseudofunctorMap ≫
        isom.toStrongTrans (F.constantObject x _) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (quotient.unitCompMapIso (J.over U) _) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (quotient.unitCompIsomDescIso (J.over U) _)

/-- **The trivial torsor corresponds to `x`**: the morphism `B(Aut x) ⟶ F|_U` sends the trivial
torsor over `T` to the restriction of `x` to `T`. -/
def classifyingOfObjectTrivialIso (T : Over U) :
    ((classifyingOfObject J F x).app (.mk (op T))).toFunctor.obj
        (classifying.trivial (J.over U) (F.automorphismGroup x J) T) ≅
      (F.map T.hom.op.toLoc).toFunctor.obj x :=
  (Cat.Hom.toNatIso (StrongTrans.isoApp (unitCompClassifyingOfObjectIso J F x) (.mk (op T)))).app
    (classifying.pointObj (J.over U) (F.automorphismGroup x J) T)

/-- **Automorphisms of the trivial torsor correspond to automorphisms of `x`**: the morphism
`B(Aut x) ⟶ F|_U` sends the automorphism of the trivial torsor over `T` given by a section `a` of
`Aut x`, that is an automorphism `a` of the restriction of `x` to `T`, to `a`. -/
@[reassoc]
lemma classifyingOfObject_map_endTrivialEquiv_symm (T : Over U)
    (a : (F.automorphismPresheaf x).obj (op T)) :
    ((classifyingOfObject J F x).app (.mk (op T))).toFunctor.map
        ((classifying.endTrivialEquiv (J.over U) (F.automorphismGroup x J) T).symm a).asHom ≫
        (classifyingOfObjectTrivialIso J F x T).hom =
      (classifyingOfObjectTrivialIso J F x T).hom ≫ (Aut.asIso a).hom := by
  refine (congrArg (fun k ↦ ((classifyingOfObject J F x).app (.mk (op T))).toFunctor.map k ≫
    (classifyingOfObjectTrivialIso J F x T).hom)
      (classifying.endTrivialEquiv_symm_apply_asHom (J.over U) (F.automorphismGroup x J) T a)).trans
      ?_
  refine ((Cat.Hom.toNatIso (StrongTrans.isoApp (unitCompClassifyingOfObjectIso J F x)
    (.mk (op T)))).hom.naturality ((actionGroupoid.homEquiv (U := op T) _ _).symm ⟨a, rfl⟩)).trans
      (congrArg ((classifyingOfObjectTrivialIso J F x T).hom ≫ ·) ?_)
  refine (isom.toStrongTrans_app_toFunctor_map _ _).trans ?_
  let h := F.constantObject.{max (w + 1) u v, w} x (point (F.automorphismGroup x J)).sheaf.obj
  let p : (point (F.automorphismGroup x J)).sheaf.obj.obj (op T) := PUnit.unit
  have key (r : IsomArrow h (op T)) (hr : r = ⟨p, p, (Aut.asIso a).hom⟩) (hs : p = r.source)
      (ht : r.target = p) : objAppMap h (a := .mk (op T)) hs ≫ r.hom ≫
        objAppMap h (a := .mk (op T)) ht = (Aut.asIso a).hom := by
    subst hr
    exact (congrArg₂ (fun s t ↦ s ≫ (Aut.asIso a).hom ≫ t) (objAppMap_rfl h (a := .mk (op T)) p)
      (objAppMap_rfl h (a := .mk (op T)) p)).trans ((Category.id_comp _).trans (Category.comp_id _))
  exact key _ ((Hom.toPseudofunctorMap_app_toFunctor_map_arr _ _).trans
    ((congrArg ((automorphismGroupHom.{max (w + 1) u v, w} F x J).homR.app (op T))
      (actionGroupoid.homEquiv_symm_apply_arr _)).trans
        (automorphismGroupHom_homR_app_apply.{max (w + 1) u v, w} F x J a p))) _ _

/-- **The classifying stack of `Aut x` embeds in `F|_U`**: the morphism `B(Aut x) ⟶ F|_U` is fully
faithful on fibres. -/
def fullyFaithfulClassifyingOfObjectApp (T : Over U) :
    ((classifyingOfObject J F x).app (.mk (op T))).toFunctor.FullyFaithful :=
  ((quotient.nonempty_fullyFaithful_map_app_iff (J.over U) (automorphismGroupHom F x J)).2
    (isRestriction_automorphismGroupHom F x J) T).some.comp
      (quotient.fullyFaithfulIsomDescApp (J.over U) _ T)

end Object

section Gerbe

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max (w + 1) u v}) [F.IsGerbe J] {U : C}
  (x : F.obj (.mk (op U)))

omit [HasPullbacks C] in
include J in
/-- The fibres of the restriction of a gerbe to a slice are groupoids. -/
theorem isGroupoid_over_obj_of_isGerbe (U : C) (T : LocallyDiscrete (Over U)ᵒᵖ) :
    IsGroupoid ((F.over U).obj T) :=
  IsGerbe.isGroupoid (F := F.over U) (J := J.over U) T.as.unop

/-- For a gerbe `F`, every object of `F|_U` is locally isomorphic to a restriction of `x`, so the
morphism `B(Aut x) ⟶ F|_U` is locally essentially surjective. -/
theorem isLocallyEssSurj_classifyingOfObject :
    have := isGroupoid_over_obj_of_isGerbe J F U
    (classifyingOfObject J F x).IsLocallyEssSurj (J.over U) := by
  have := isGroupoid_over_obj_of_isGerbe J F U
  let h := F.constantObject.{max (w + 1) u v, w} x (point (F.automorphismGroup x J)).sheaf.obj
  have : h.IsLocallyEssSurj (J.over U) := isLocallyEssSurj_constantObject x
  have : Presheaf.IsLocallySurjective (J.over U)
      (automorphismGroupHom.{max (w + 1) u v, w} F x J).homX := by
    rw [automorphismGroupHom_homX]
    -- the presheaf of objects of an action groupoid is the sheaf acted on, by definition
    exact inferInstanceAs (Presheaf.IsLocallySurjective (J.over U)
      (𝟙 (point (F.automorphismGroup x J)).sheaf.obj))
  intro _
  rw [classifyingOfObject_def]
  infer_instance

variable [(classifying (J.over U) (F.automorphismGroup x J)).IsStack (J.over U)]

/-- **A gerbe with an object is a classifying stack** (Stacks, Lemma 101.28.6 (06QB), on a site): if
`x` is an object over `U` of a gerbe `F`, then the restriction of `F` to the slice over `U` is
equivalent to the classifying stack of the sheaf of automorphisms of `x`. -/
def gerbeClassifyingEquivalence :
    Bicategory.Equivalence (classifying (J.over U) (F.automorphismGroup x J)) (F.over U) :=
  have := isGroupoid_over_obj_of_isGerbe J F U
  have := isLocallyEssSurj_classifyingOfObject J F x
  have (a : LocallyDiscrete (Over U)ᵒᵖ) :
      ((classifyingOfObject J F x).app a).toFunctor.IsEquivalence :=
    StrongTrans.isEquivalence_of_isLocallyEssSurj (J := J.over U) _
      (fullyFaithfulClassifyingOfObjectApp J F x) a.as.unop
  (classifyingOfObject J F x).equivalenceOfIsEquivalence

/-- The equivalence `gerbeClassifyingEquivalence` is the canonical morphism `classifyingOfObject`,
so it sends the trivial torsor over `T` to the restriction of `x` to `T`
(`classifyingOfObjectTrivialIso`). -/
@[simp]
lemma gerbeClassifyingEquivalence_hom :
    have := isGroupoid_over_obj_of_isGerbe J F U
    (gerbeClassifyingEquivalence J F x).hom = classifyingOfObject J F x :=
  (rfl)

end Gerbe

section Torsor

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]

/-- The classifying stack of a sheaf of groups with values in `Type (max u v w)` is a stack, because
it is equivalent to the stack of torsors. -/
theorem classifying.isStack (G : Sheaf J GrpCat.{max u v w}) : (classifying J G).IsStack J :=
  have := isStack_torsorPseudofunctor.{w} G
  (isStack_iff_of_isEquivalence (classifying.toTorsor J G)
    fun U ↦ classifying.isEquivalence_toTorsor_app J G (.mk (op U))).2 inferInstance

variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v w, max (max u v w + 1) u v}) [F.IsGerbe J] {U : C}
  (x : F.obj (.mk (op U)))

/-- **A gerbe with an object is a stack of torsors**: if `x` is an object over `U` of a gerbe `F`,
then the restriction of `F` to the slice over `U` is equivalent to the stack of torsors under the
sheaf of automorphisms of `x`. -/
def gerbeTorsorEquivalence :
    Bicategory.Equivalence (F.over U) (torsorPseudofunctor (F.automorphismGroup x J)) :=
  have := classifying.isStack.{w} (J.over U) (F.automorphismGroup x J)
  (gerbeClassifyingEquivalence J F x).symm.trans
    (classifying.torsorEquivalence (J.over U) (F.automorphismGroup x J))

/-- The equivalence `gerbeTorsorEquivalence` is the inverse of the equivalence with the classifying
stack, followed by the comparison of the classifying stack with torsors. -/
lemma gerbeTorsorEquivalence_hom :
    have := classifying.isStack.{w} (J.over U) (F.automorphismGroup x J)
    (gerbeTorsorEquivalence.{w} J F x).hom = (gerbeClassifyingEquivalence J F x).inv ≫
      classifying.toTorsor (J.over U) (F.automorphismGroup x J) :=
  have := classifying.isStack.{w} (J.over U) (F.automorphismGroup x J)
  (Bicategory.Equivalence.trans_hom _ _).trans
    (congrArg ((gerbeClassifyingEquivalence J F x).inv ≫ ·)
      (classifying.torsorEquivalence_hom (J.over U) (F.automorphismGroup x J)))

/-- The equivalence `gerbeTorsorEquivalence` sends the restriction of `x` to `T` to the trivial
torsor. -/
def gerbeTorsorEquivalenceObjIso (T : Over U) :
    ((gerbeTorsorEquivalence.{w} J F x).hom.app (.mk (op T))).toFunctor.obj
        ((F.map T.hom.op.toLoc).toFunctor.obj x) ≅
      Torsor.trivial ((F.automorphismGroup x J).over T) :=
  have := classifying.isStack.{w} (J.over U) (F.automorphismGroup x J)
  have := isGroupoid_over_obj_of_isGerbe J F U
  let E := gerbeClassifyingEquivalence J F x
  let A := F.automorphismGroup x J
  (Cat.Hom.toNatIso (StrongTrans.isoApp (eqToIso (gerbeTorsorEquivalence_hom.{w} J F x))
    (.mk (op T)))).app _ ≪≫
  ((classifying.toTorsor (J.over U) A).app (.mk (op T))).toFunctor.mapIso
    ((E.inv.app (.mk (op T))).toFunctor.mapIso (classifyingOfObjectTrivialIso J F x T).symm ≪≫
      ((Cat.Hom.toNatIso (StrongTrans.isoApp E.unit (.mk (op T)))).app
        (classifying.trivial (J.over U) A T)).symm) ≪≫
    classifying.toTorsorObjTrivialIso (J.over U) A T

end Torsor

end TauCeti.Stack
