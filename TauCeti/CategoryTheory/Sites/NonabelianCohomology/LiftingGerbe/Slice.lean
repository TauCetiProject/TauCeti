/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.Gerbe
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Slice
public import TauCeti.CategoryTheory.Sites.Over.Iterated

/-!
# Restriction of the lifting gerbe to a slice site

Let `φ : B ⟶ D` be a homomorphism of sheaves of groups on a site `(C, J)`, `P` a `D`-torsor, and
`U : C`. This file proves that restricting the stack of lifts `Torsor.liftingPseudofunctor φ P` to
the slice site `(Over U, J.over U)` yields a stack equivalent to the stack of lifts of the
restricted torsor `P.restrict (J.over U) (Over.forget U)` along the restriction of `φ`
(`Torsor.liftingPseudofunctorOverEquivalence`). When `B` is commutative and `A` is identified with
the kernel of `φ`, this equivalence preserves the positive kernel bandings (and in particular the
abelian bandings of a monic exact sequence of abelian sheaves).

The fibrewise equivalence rests on `Torsor.LiftingFiber.isEquivalence_restrict`: restricting the
groupoid of lifts along an equivalence of sites is an equivalence of categories.

## References

* J. S. Milne, *Étale Cohomology*, IV §2, p. 9.
* M. Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.), Remark 31.8.
-/

public noncomputable section

universe w v₁ v₂ v u₁ u₂ u

namespace CategoryTheory.Sheaf.Torsor

open Opposite Bicategory Limits
open scoped Pseudofunctor.StrongTrans

section LiftingFiberEquivalence

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {E : Type u₂} [Category.{v₂} E] {K : GrothendieckTopology E}
  (e : E ≌ C) [e.inverse.IsDenseSubsite J K]
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]
  {B D : Sheaf J GrpCat.{w}} (φ : B ⟶ D) (P : Torsor D)

/-- Restriction of lifts along the functor of an equivalence of sites is faithful, since
restriction of torsors is. -/
instance LiftingFiber.faithful_restrict :
    (LiftingFiber.restrict K e.functor φ P).Faithful where
  map_injective {_ _} _ _ h :=
    CostructuredArrow.hom_ext _ _ <|
      (restrictFunctor K e.functor B).map_injective (congrArg CostructuredArrow.Hom.left h)

/-- Restriction of lifts along the functor of an equivalence of sites is full. -/
instance LiftingFiber.full_restrict :
    (LiftingFiber.restrict K e.functor φ P).Full where
  map_surjective {L M} ψ := by
    let g : L.left ⟶ M.left := (restrictFunctor K e.functor B).preimage ψ.left
    have hg : restrictMap K e.functor g = ψ.left :=
      (restrictFunctor K e.functor B).map_preimage ψ.left
    have hw : (mapFunctor φ).map g ≫ M.hom = L.hom := by
      apply (restrictFunctor K e.functor D).map_injective
      -- Unfold `(restrictFunctor K e.functor D).map` to `restrictMap K e.functor`.
      change restrictMap K e.functor ((mapFunctor φ).map g ≫ M.hom) = restrictMap K e.functor L.hom
      rw [restrictMap_comp]
      apply (cancel_epi (L.left.mapRestrictCanonicalIso e.functor φ).hom).mp
      refine (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _)
          (L.left.mapRestrictCanonicalIso_hom_naturality e.functor φ g).symm).trans <|
        (Category.assoc _ _ _).trans <|
        (congrArg (fun k ↦ (mapFunctor _).map k ≫ _) hg).trans (CostructuredArrow.w ψ)
    exact ⟨CostructuredArrow.homMk g hw, CostructuredArrow.hom_ext _ _ hg⟩

/-- Restriction of lifts along the functor of an equivalence of sites is essentially surjective. -/
instance LiftingFiber.essSurj_restrict :
    (LiftingFiber.restrict K e.functor φ P).EssSurj where
  mem_essImage L' := by
    let Q := restrictInverse (e := e) (J := K) (K := J) L'.left
    let ηQ : L'.left ≅ Q.restrict K e.functor :=
      restrictRestrictInverseIso (e := e) (J := K) (K := J) L'.left
    let α' : (Q.map φ).restrict K e.functor ≅ P.restrict K e.functor :=
      (Q.mapRestrictCanonicalIso e.functor φ).symm ≪≫
        (mapFunctor _).mapIso ηQ.symm ≪≫
        @asIso _ _ _ _ L'.hom (IsGroupoid.all_isIso _)
    let α : Q.map φ ≅ P := (restrictFunctor K e.functor D).preimageIso α'
    refine ⟨CostructuredArrow.mk α.hom, ⟨CostructuredArrow.isoMk ηQ.symm ?_⟩⟩
    have hα : restrictMap K e.functor α.hom = α'.hom :=
      (restrictFunctor K e.functor D).map_preimage α'.hom
    rw [LiftingFiber.restrict_obj_hom]
    exact Eq.symm <| (congrArg (fun k ↦ (Q.mapRestrictCanonicalIso e.functor φ).hom ≫ k) hα).trans
      (by
        simp only [α', Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
        rfl)

/-- **Restriction of lifts along an equivalence of sites is an equivalence.** -/
instance LiftingFiber.isEquivalence_restrict :
    (LiftingFiber.restrict K e.functor φ P).IsEquivalence where

end LiftingFiberEquivalence

section Slice

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  {B D : Sheaf J GrpCat.{w}} (φ : B ⟶ D) (P : Torsor D) (U : C)

/-- Left whiskering of an invertible modification by a pseudofunctor. -/
private def pseudofunctorWhiskerLeftIso {E₁ E₂ C' : Type*} [Bicategory E₁] [Bicategory E₂]
    [Bicategory C'] (p : E₁ ⥤ᵖ E₂) {F₁ F₂ : E₂ ⥤ᵖ C'} {η θ : F₁ ⟶ F₂}
    (e : η ≅ θ) : p.whiskerLeft η ≅ p.whiskerLeft θ :=
  Pseudofunctor.StrongTrans.isoMk
    (fun a ↦ Pseudofunctor.StrongTrans.isoApp e (p.obj a))
    (fun f ↦ by
      rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      exact e.hom.as.naturality (p.map f))

private lemma whiskerLeftComp_inv_comp_pseudofunctorWhiskerLeftIso_comp_hom
    {E₁ E₂ C' : Type*} [Bicategory E₁] [Bicategory E₂] [Bicategory C']
    (p : E₁ ⥤ᵖ E₂) {F₁ F₂ F₃ F₄ : E₂ ⥤ᵖ C'}
    (a : F₁ ⟶ F₂) (b : F₂ ⟶ F₃) (c : F₁ ⟶ F₄) (d : F₄ ⟶ F₃)
    (θ : a ≫ b ≅ c ≫ d) (X : E₁) :
    ((p.whiskerLeftComp a b).inv ≫
        (pseudofunctorWhiskerLeftIso p θ).hom ≫
        (p.whiskerLeftComp c d).hom).as.app X =
      θ.hom.as.app (p.obj X) := by
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.whiskerLeftComp_inv_as_app, Pseudofunctor.whiskerLeftComp_hom_as_app]
  exact (Category.id_comp _).trans <| (Category.comp_id _).trans
    (Pseudofunctor.StrongTrans.isoApp_hom θ (p.obj X))

/-- The `2`-cell entering the definition of `liftingPseudofunctorOverHom`: it compares the two
ways of passing from a lift over `X.left` to a `((D.over U).over X)`-torsor. -/
def liftingPseudofunctorOverHomIso :
    Iso (C := ((liftingPseudofunctor φ P).over U ⟶ torsorPseudofunctor (D.over U)))
      ((((Over.forget U).op.toPseudofunctor.whiskerLeft
          (TauCeti.Stack.twoFiberProduct.fst (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor)) ≫
          torsorPseudofunctorOverHom B U) ≫
        torsorPseudofunctorMap ((J.overPullback GrpCat.{w} U).map φ))
      ((((Over.forget U).op.toPseudofunctor.whiskerLeft
          (TauCeti.Stack.twoFiberProduct.snd (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor)) ≫
          TauCeti.Stack.terminal.lift
            ((TauCeti.Stack.terminal.{max u v (w + 1), max u v w} (C := C)).over U)) ≫
        (P.restrict (J.over U) (Over.forget U)).toTorsorPseudofunctor) :=
  let p := (Over.forget U).op.toPseudofunctor
  let fst := TauCeti.Stack.twoFiberProduct.fst (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor
  let snd := TauCeti.Stack.twoFiberProduct.snd (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor
  let a := p.whiskerLeft fst
  let b := p.whiskerLeft snd
  let θ := TauCeti.Stack.twoFiberProduct.iso (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor
  (α_ a (torsorPseudofunctorOverHom B U)
      (torsorPseudofunctorMap ((J.overPullback GrpCat.{w} U).map φ))) ≪≫
    Bicategory.whiskerLeftIso a (torsorPseudofunctorOverHomMapIso U φ) ≪≫
    (α_ a (p.whiskerLeft (torsorPseudofunctorMap φ)) (torsorPseudofunctorOverHom D U)).symm ≪≫
    Bicategory.whiskerRightIso
      ((p.whiskerLeftComp fst (torsorPseudofunctorMap φ)).symm ≪≫
        pseudofunctorWhiskerLeftIso p θ ≪≫
        p.whiskerLeftComp snd P.toTorsorPseudofunctor)
      (torsorPseudofunctorOverHom D U) ≪≫
    (α_ b (p.whiskerLeft P.toTorsorPseudofunctor) (torsorPseudofunctorOverHom D U)) ≪≫
    Bicategory.whiskerLeftIso b (torsorPseudofunctorOverHomCompToTorsorPseudofunctor D U P).symm ≪≫
    (α_ b (TauCeti.Stack.terminal.lift
        ((TauCeti.Stack.terminal.{max u v (w + 1), max u v w} (C := C)).over U))
      (P.restrict (J.over U) (Over.forget U)).toTorsorPseudofunctor).symm

/-- On components, `liftingPseudofunctorOverHomIso` applies `mapRestrictCanonicalIso` along
`X.iteratedSliceForward` followed by the restriction of the structure isomorphism of `x`. -/
@[simp]
lemma liftingPseudofunctorOverHomIso_hom_as_app_toNatTrans_app (X : LocallyDiscrete (Over U)ᵒᵖ)
    (x : ((liftingPseudofunctor φ P).over U).obj X) :
    ((liftingPseudofunctorOverHomIso φ P U).hom.as.app X).toNatTrans.app x =
      ((x.fst : Torsor (B.over X.as.unop.left)).mapRestrictCanonicalIso
          (K := (J.over U).over X.as.unop) (J := J.over X.as.unop.left)
          X.as.unop.iteratedSliceForward ((J.overPullback GrpCat.{w} X.as.unop.left).map φ)).hom ≫
        Torsor.restrictMap ((J.over U).over X.as.unop) (K := J.over X.as.unop.left)
          X.as.unop.iteratedSliceForward x.iso.hom := by
  simp only [liftingPseudofunctorOverHomIso, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app]
  rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
    Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
  simp only [Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app,
    torsorPseudofunctorOverHomCompToTorsorPseudofunctor_inv_as_app_toNatTrans_app]
  refine (Category.id_comp _).trans <| (congrArg (_ ≫ ·) <|
    (Category.id_comp _).trans <| (congrArg (_ ≫ ·) <|
      (Category.id_comp _).trans <| (Category.id_comp _))).trans ?_
  -- Reduce the remaining factor: `torsorPseudofunctorOverHomMapIso` followed by the restriction
  -- of `x.iso.hom`.
  have hmid := whiskerLeftComp_inv_comp_pseudofunctorWhiskerLeftIso_comp_hom
    (C' := Cat.{max u v w, max u v (w + 1)})
    (Over.forget U).op.toPseudofunctor
    (TauCeti.Stack.twoFiberProduct.fst.{max u v (w + 1), max u v w}
      (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor)
    (torsorPseudofunctorMap φ)
    (TauCeti.Stack.twoFiberProduct.snd.{max u v (w + 1), max u v w}
      (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor)
    P.toTorsorPseudofunctor
    (TauCeti.Stack.twoFiberProduct.iso.{max u v (w + 1), max u v w}
      (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor) X
  refine (congrArg
    (((torsorPseudofunctorOverHomMapIso U φ).hom.as.app X).toNatTrans.app x.fst ≫ ·)
    (congrArg (fun m ↦ ((D.torsorPseudofunctorOverHom U).app X).toFunctor.map (m.toNatTrans.app x))
      hmid)).trans ?_
  -- `x.fst` and `x.iso.hom` agree definitionally with the expected domain and morphism types
  -- after unfolding `over` and `twoFiberProduct`.
  exact congrArg₂ (· ≫ ·)
    (torsorPseudofunctorOverHomMapIso_hom_as_app_toNatTrans_app U φ X x.fst)
    (torsorPseudofunctorOverHom_app_map D U X x.iso.hom)

/-- **The comparison from the slice restriction of the lifting pseudofunctor to the lifting
pseudofunctor of the restricted torsor.** Over `X : Over U`, it restricts the lifting torsor along
`X.iteratedSliceForward` and transports its structure isomorphism along
`Torsor.mapRestrictCanonicalIso`. -/
-- Exposed so that `.fst` on objects and morphisms reduces definitionally to restriction along
-- `X.iteratedSliceForward`.
@[expose] def liftingPseudofunctorOverHom :
    Pseudofunctor.StrongTrans ((liftingPseudofunctor φ P).over U)
      (liftingPseudofunctor ((J.overPullback GrpCat.{w} U).map φ)
        (P.restrict (J.over U) (Over.forget U))) :=
  let a := ((Over.forget U).op.toPseudofunctor.whiskerLeft
    (TauCeti.Stack.twoFiberProduct.fst (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor)) ≫
    torsorPseudofunctorOverHom B U
  let b := ((Over.forget U).op.toPseudofunctor.whiskerLeft
    (TauCeti.Stack.twoFiberProduct.snd (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor)) ≫
    TauCeti.Stack.terminal.lift
      ((TauCeti.Stack.terminal.{max u v (w + 1), max u v w} (C := C)).over U)
  TauCeti.Stack.twoFiberProduct.lift
    (torsorPseudofunctorMap ((J.overPullback GrpCat.{w} U).map φ))
    (P.restrict (J.over U) (Over.forget U)).toTorsorPseudofunctor
    a b
    (liftingPseudofunctorOverHomIso φ P U)

/-- On objects, `liftingPseudofunctorOverHom` restricts the underlying torsor along
`X.iteratedSliceForward`. -/
@[simp]
lemma liftingPseudofunctorOverHom_app_obj_fst (X : LocallyDiscrete (Over U)ᵒᵖ)
    (x : ((liftingPseudofunctor φ P).over U).obj X) :
    (((liftingPseudofunctorOverHom φ P U).app X).toFunctor.obj x).fst =
      x.fst.restrict ((J.over U).over X.as.unop) (K := J.over X.as.unop.left)
        X.as.unop.iteratedSliceForward :=
  (rfl)

/-- On morphisms, `liftingPseudofunctorOverHom` restricts the underlying morphism of torsors along
`X.iteratedSliceForward`. -/
@[simp]
lemma liftingPseudofunctorOverHom_app_map_fst (X : LocallyDiscrete (Over U)ᵒᵖ)
    {x y : ((liftingPseudofunctor φ P).over U).obj X} (f : x ⟶ y) :
    (((liftingPseudofunctorOverHom φ P U).app X).toFunctor.map f).fst =
      Torsor.restrictMap ((J.over U).over X.as.unop) (K := J.over X.as.unop.left)
        X.as.unop.iteratedSliceForward f.fst :=
  (rfl)

/-- Each component functor of `liftingPseudofunctorOverHom` is an equivalence of categories: under
`liftingFiberEquiv`, it is `LiftingFiber.restrict` along the iterated slice equivalence. -/
instance isEquivalence_liftingPseudofunctorOverHom_app (X : LocallyDiscrete (Over U)ᵒᵖ) :
    ((liftingPseudofunctorOverHom φ P U).app X).toFunctor.IsEquivalence := by
  let φU := (J.overPullback GrpCat.{w} U).map φ
  let PU := P.restrict (J.over U) (Over.forget U)
  let eL := liftingFiberEquiv φ P X.as.unop.left
  let eR := liftingFiberEquiv φU PU X.as.unop
  let F := ((liftingPseudofunctorOverHom φ P U).app X).toFunctor
  let R := LiftingFiber.restrict ((J.over U).over X.as.unop) X.as.unop.iteratedSliceForward
    ((J.overPullback GrpCat.{w} X.as.unop.left).map φ) (P.restrict (J.over X.as.unop.left)
      (Over.forget X.as.unop.left))
  let h : R ⋙ eR.functor ≅ eL.functor ⋙ F :=
    NatIso.ofComponents (fun L ↦ CategoricalPullback.mkIso (Iso.refl _)
      (eqToIso (Subsingleton.elim _ _)) (by
        have hfst : (L.left.mapRestrictCanonicalIso X.as.unop.iteratedSliceForward
            ((J.overPullback GrpCat.{w} X.as.unop.left).map φ)).hom ≫
            Torsor.restrictMap ((J.over U).over X.as.unop) X.as.unop.iteratedSliceForward L.hom =
            (((liftingPseudofunctorOverHom φ P U).app X).toFunctor.obj
              (eL.functor.obj L)).iso.hom :=
          (liftingPseudofunctorOverHomIso_hom_as_app_toNatTrans_app φ P U X
            (eL.functor.obj L)).symm
        exact (congrArg (· ≫ _) (Functor.map_id _ _)).trans <|
          (Category.id_comp _).trans <| hfst.symm.trans (Category.comp_id _).symm))
      (fun _ ↦ CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Subsingleton.elim _ _))
  have : (R ⋙ eR.functor).IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ R eR.functor
      (LiftingFiber.isEquivalence_restrict X.as.unop.iteratedSliceEquiv _ _)
      eR.isEquivalence_functor
  have : (eL.functor ⋙ F).IsEquivalence := Functor.isEquivalence_of_iso h
  exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ eL.functor F eL.isEquivalence_functor this

/-- **The lifting gerbe commutes with restriction to a slice site.** For every object `U`, the
restriction of the stack of lifts of `P` along `φ` to the slice site over `U` is equivalent to the
stack of lifts of the restricted torsor along the restricted homomorphism. -/
def liftingPseudofunctorOverEquivalence :
    Bicategory.Equivalence ((liftingPseudofunctor φ P).over U)
      (liftingPseudofunctor ((J.overPullback GrpCat.{w} U).map φ)
        (P.restrict (J.over U) (Over.forget U))) :=
  (liftingPseudofunctorOverHom φ P U).equivalenceOfIsEquivalence

/-- The forward transformation of `liftingPseudofunctorOverEquivalence` is
`liftingPseudofunctorOverHom`. -/
@[simp]
lemma liftingPseudofunctorOverEquivalence_hom :
    (liftingPseudofunctorOverEquivalence φ P U).hom = liftingPseudofunctorOverHom φ P U :=
  (rfl)

section BandPreserving

variable {A : Sheaf J AddCommGrpCat.{w}} [∀ V, IsMulCommutative (B.obj.obj V)]
  {i : (abelianSheafToGrpSheaf J).obj A ⟶ B}
  (hi : ∀ V, Function.Injective (i.hom.app V))
  (hker : ∀ V, (i.hom.app V).hom.range = (φ.hom.app V).hom.ker)

/-- `liftingPseudofunctorOverHom` preserves the positive kernel bandings. -/
instance bandPreserving_liftingPseudofunctorOverHom_kernel :
    Pseudofunctor.BandPreserving
      ((liftingPseudofunctorKernelBanding hi hker P).over U)
      (liftingPseudofunctorKernelBanding
        (A := (J.overPullback AddCommGrpCat.{w} U).obj A)
        (i := (J.overPullback GrpCat.{w} U).map i)
        (φ := (J.overPullback GrpCat.{w} U).map φ)
        (fun X ↦ hi (op X.unop.left)) (fun X ↦ hker (op X.unop.left))
        (P.restrict (J.over U) (Over.forget U)))
      (liftingPseudofunctorOverHom φ P U) := by
  rw [Pseudofunctor.bandPreserving_iff_map_mulEquiv_hom]
  intro X x a
  apply CategoricalPullback.hom_ext
  · apply Torsor.hom_ext
    apply ObjectProperty.hom_ext
    ext T p
    simp only [liftingPseudofunctorOverHom_app_map_fst,
      Pseudofunctor.AbelianBanding.over_mulEquiv]
    exact (Torsor.restrictMap_hom_hom_app ((J.over U).over X) X.iteratedSliceForward _ T p).trans
      ((liftingPseudofunctorKernelBanding_mulEquiv_fst_hom_hom_app hi hker P
          X.left x a (X.iteratedSliceForward.op.obj T) p).trans
        (liftingPseudofunctorKernelBanding_mulEquiv_fst_hom_hom_app
          (A := (J.overPullback AddCommGrpCat.{w} U).obj A)
          (i := (J.overPullback GrpCat.{w} U).map i)
          (φ := (J.overPullback GrpCat.{w} U).map φ)
          (fun Y ↦ hi (op Y.unop.left)) (fun Y ↦ hker (op Y.unop.left))
          (P.restrict (J.over U) (Over.forget U)) X _ a T p).symm)
  · exact Subsingleton.elim _ _

/-- The forward morphism of `liftingPseudofunctorOverEquivalence` preserves the positive kernel
bandings. -/
instance bandPreserving_liftingPseudofunctorOverEquivalence_hom_kernel :
    Pseudofunctor.BandPreserving
      ((liftingPseudofunctorKernelBanding hi hker P).over U)
      (liftingPseudofunctorKernelBanding
        (A := (J.overPullback AddCommGrpCat.{w} U).obj A)
        (i := (J.overPullback GrpCat.{w} U).map i)
        (φ := (J.overPullback GrpCat.{w} U).map φ)
        (fun X ↦ hi (op X.unop.left)) (fun X ↦ hker (op X.unop.left))
        (P.restrict (J.over U) (Over.forget U)))
      (liftingPseudofunctorOverEquivalence φ P U).hom := by
  rw [liftingPseudofunctorOverEquivalence_hom]
  infer_instance

/-- The inverse morphism of `liftingPseudofunctorOverEquivalence` preserves the positive kernel
bandings. -/
instance bandPreserving_liftingPseudofunctorOverEquivalence_inv_kernel :
    Pseudofunctor.BandPreserving
      (liftingPseudofunctorKernelBanding
        (A := (J.overPullback AddCommGrpCat.{w} U).obj A)
        (i := (J.overPullback GrpCat.{w} U).map i)
        (φ := (J.overPullback GrpCat.{w} U).map φ)
        (fun X ↦ hi (op X.unop.left)) (fun X ↦ hker (op X.unop.left))
        (P.restrict (J.over U) (Over.forget U)))
      ((liftingPseudofunctorKernelBanding hi hker P).over U)
      (liftingPseudofunctorOverEquivalence φ P U).inv :=
  Pseudofunctor.GerbeBandEquivalence.inverse_preserving
    (η := liftingPseudofunctorOverHom φ P U) _ fun _ ↦ Iso.refl _

end BandPreserving

section AbelianBandPreserving

variable [HasSheafify J AddCommGrpCat.{w}] [HasSheafify (J.over U) AddCommGrpCat.{w}]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} [Mono S.f] (hS : S.Exact)
  (P : Torsor ((abelianSheafToGrpSheaf J).obj S.X₃))

local instance : Mono (S.map (J.overPullback AddCommGrpCat.{w} U)).f :=
  Functor.map_mono (J.overPullback AddCommGrpCat.{w} U) S.f

/-- The forward morphism of `liftingPseudofunctorOverEquivalence` preserves the abelian bandings
of a monic exact sequence of abelian sheaves and its restriction to the slice site over `U`. -/
instance bandPreserving_liftingPseudofunctorOverEquivalence_hom :
    Pseudofunctor.BandPreserving
      ((liftingPseudofunctorAbelianBanding hS P).over U)
      (liftingPseudofunctorAbelianBanding
        (S := S.map (J.overPullback AddCommGrpCat.{w} U))
        (hS.map_of_mono_of_preservesKernel (J.overPullback AddCommGrpCat.{w} U)
          inferInstance inferInstance)
        (P.restrict (J.over U) (Over.forget U)))
      (liftingPseudofunctorOverEquivalence ((abelianSheafToGrpSheaf J).map S.g) P U).hom where
  mapAut_mulEquiv X x a := by
    have h := (bandPreserving_liftingPseudofunctorOverEquivalence_hom_kernel
      ((abelianSheafToGrpSheaf J).map S.g) P U
      (injective_abelianSheafToGrpSheaf_map_hom_app S.f)
      hS.abelianSheafToGrpSheaf_range_eq_ker).mapAut_mulEquiv X x a
    exact (congrArg _ (congrArg (fun b ↦ (b.over U).mulEquiv X x a)
      (liftingPseudofunctorAbelianBanding_def hS P))).trans <|
      h.trans (congrArg (fun b ↦ b.mulEquiv X
          (((liftingPseudofunctorOverEquivalence ((abelianSheafToGrpSheaf J).map S.g) P U).hom.app
            (.mk (op X))).toFunctor.obj x) a)
        (liftingPseudofunctorAbelianBanding_def
          (S := S.map (J.overPullback AddCommGrpCat.{w} U))
          (hS.map_of_mono_of_preservesKernel (J.overPullback AddCommGrpCat.{w} U)
            inferInstance inferInstance)
          (P.restrict (J.over U) (Over.forget U)))).symm

/-- The inverse morphism of `liftingPseudofunctorOverEquivalence` preserves the abelian bandings
of a monic exact sequence of abelian sheaves and its restriction to the slice site over `U`. -/
instance bandPreserving_liftingPseudofunctorOverEquivalence_inv :
    Pseudofunctor.BandPreserving
      (liftingPseudofunctorAbelianBanding
        (S := S.map (J.overPullback AddCommGrpCat.{w} U))
        (hS.map_of_mono_of_preservesKernel (J.overPullback AddCommGrpCat.{w} U)
          inferInstance inferInstance)
        (P.restrict (J.over U) (Over.forget U)))
      ((liftingPseudofunctorAbelianBanding hS P).over U)
      (liftingPseudofunctorOverEquivalence ((abelianSheafToGrpSheaf J).map S.g) P U).inv where
  mapAut_mulEquiv X x a := by
    have h := (bandPreserving_liftingPseudofunctorOverEquivalence_inv_kernel
      ((abelianSheafToGrpSheaf J).map S.g) P U
      (injective_abelianSheafToGrpSheaf_map_hom_app S.f)
      hS.abelianSheafToGrpSheaf_range_eq_ker).mapAut_mulEquiv X x a
    exact (congrArg _ (congrArg (fun b ↦ b.mulEquiv X x a)
      (liftingPseudofunctorAbelianBanding_def
        (S := S.map (J.overPullback AddCommGrpCat.{w} U))
        (hS.map_of_mono_of_preservesKernel (J.overPullback AddCommGrpCat.{w} U)
          inferInstance inferInstance)
        (P.restrict (J.over U) (Over.forget U))))).trans <|
      h.trans (congrArg (fun b ↦ (b.over U).mulEquiv X
          (((liftingPseudofunctorOverEquivalence ((abelianSheafToGrpSheaf J).map S.g) P U).inv.app
            (.mk (op X))).toFunctor.obj x) a)
        (liftingPseudofunctorAbelianBanding_def hS P)).symm

end AbelianBandPreserving

end Slice

end CategoryTheory.Sheaf.Torsor
