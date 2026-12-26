/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.BandEquivalence
public import TauCeti.CategoryTheory.Sites.Descent.IsGerbe
public import TauCeti.CategoryTheory.Sites.Descent.Neutralization
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Banding
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.AbelianBand
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.Local
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.Pseudofunctor
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Slice

/-!
# The lifting gerbe of a torsor

Let `φ : B ⟶ D` be a homomorphism of sheaves of groups on a site `(C, J)` and `P` a `D`-torsor.
When `φ` is locally surjective, the stack of lifts `Torsor.liftingPseudofunctor φ P` is a gerbe
for `J` (`Torsor.isGerbe_liftingPseudofunctor`): its fibres are groupoids, lifts exist locally
because `P` is locally trivial, and any two lifts are locally isomorphic because `φ` is locally
surjective. In particular, this holds for an epimorphism of abelian sheaves
(`Torsor.isGerbe_liftingPseudofunctor_of_epi`).

If `B` is commutative and `i : A ⟶ B` identifies an abelian sheaf `A` with the kernel of `φ`,
positive translation by sections of `A` equips `liftingPseudofunctor φ P` with an `A`-banding
(`Torsor.liftingPseudofunctorKernelBanding`), specialized to monic exact sequences of abelian
sheaves as `Torsor.liftingPseudofunctorAbelianBanding`. The first projection to the stack of
`B`-torsors is compatible with the kernel inclusion (`Torsor.bandCompatible_twoFiberProduct_fst`).

Over a terminal object of `C`, `liftingPseudofunctor φ P` is neutral if and only if `P` is the
extension of structure group of a global `B`-torsor (`Torsor.isNeutral_liftingPseudofunctor_iff`);
in particular, the lifting pseudofunctor of the trivial torsor is neutral
(`Torsor.isNeutral_liftingPseudofunctor_trivial`). When `φ` is an isomorphism (for instance, for a
short exact sequence with zero kernel), it is equivalent to the terminal stack
(`Torsor.liftingPseudofunctorTerminalEquivalence`,
`Torsor.liftingPseudofunctorTerminalEquivalenceOfIsZero`). Finally, an isomorphism `P ≅ P'` induces
a band-preserving equivalence between the corresponding stacks of lifts
(`Torsor.liftingPseudofunctorMapIso`).

## References

* J. S. Milne, *Étale Cohomology*, IV §2, p. 9.
* M. Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.), Remark 31.8.
* J. Giraud, *Cohomologie non abélienne*, Chapitre IV, §2.5.
-/

public noncomputable section

universe w v u

namespace CategoryTheory.Sheaf.Torsor

open Opposite Bicategory Limits
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Gerbe

/-- **The lifting gerbe of a torsor.** For a locally surjective homomorphism `φ : B ⟶ D` of sheaves
of groups and a `D`-torsor `P`, the stack of lifts `liftingPseudofunctor φ P` is a gerbe for `J`. -/
theorem isGerbe_liftingPseudofunctor
    [∀ V : C, HasWeakSheafify (J.over V) (Type (max u v w))]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type (max u v w))]
    {B D : Sheaf J GrpCat.{max u v w}} (φ : B ⟶ D) [Sheaf.IsLocallySurjective φ]
    (P : Torsor D) : (liftingPseudofunctor φ P).IsGerbe J where
  toIsStack := isStack_liftingPseudofunctor φ P
  isGroupoid _ := inferInstance
  exists_covering_nonempty U := by
    obtain ⟨S, hS, h⟩ := LiftingFiber.exists_mem_forall_nonempty
      ((J.overPullback GrpCat.{max u v w} U).map φ) (P.restrict (J.over U) (Over.forget U))
    refine ⟨S, hS, fun V f hf ↦ ?_⟩
    exact (h f hf).map (liftingFiberEquiv φ P V).functor.obj
  exists_covering_iso {U} x y := by
    have : Sheaf.IsLocallySurjective ((J.overPullback GrpCat.{max u v w} U).map φ) :=
      inferInstance
    obtain ⟨S, hS, h⟩ := LiftingFiber.exists_mem_forall_nonempty_iso
      ((liftingFiberEquiv φ P U).inverse.obj x) ((liftingFiberEquiv φ P U).inverse.obj y)
    refine ⟨S, hS, fun V f hf ↦ ?_⟩
    obtain ⟨e⟩ := h f hf
    let p := ((liftingPseudofunctor φ P).map f.op.toLoc).toFunctor
    exact ⟨p.mapIso ((liftingFiberEquiv φ P U).counitIso.app x).symm ≪≫
      ((liftingFiberEquivRestrictIso φ P f).app _).symm ≪≫
      (liftingFiberEquiv φ P V).functor.mapIso e ≪≫
      (liftingFiberEquivRestrictIso φ P f).app _ ≪≫
      p.mapIso ((liftingFiberEquiv φ P U).counitIso.app y)⟩

/-- `isGerbe_liftingPseudofunctor` for sheaves of groups with values in `Type (max u v)`, as an
instance. -/
instance [∀ V : C, HasWeakSheafify (J.over V) (Type (max u v))]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type (max u v))]
    {B D : Sheaf J GrpCat.{max u v}} (φ : B ⟶ D) [Sheaf.IsLocallySurjective φ]
    (P : Torsor D) : (liftingPseudofunctor φ P).IsGerbe J :=
  isGerbe_liftingPseudofunctor.{0} φ P

/-- The stack of lifts along an epimorphism of abelian sheaves is a gerbe. -/
theorem isGerbe_liftingPseudofunctor_of_epi
    [∀ V : C, HasWeakSheafify (J.over V) (Type (max u v w))]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type (max u v w))]
    [Balanced (Sheaf J AddCommGrpCat.{max u v w})]
    {B D : Sheaf J AddCommGrpCat.{max u v w}} (φ : B ⟶ D) [Epi φ]
    (P : Torsor ((abelianSheafToGrpSheaf J).obj D)) :
    (liftingPseudofunctor ((abelianSheafToGrpSheaf J).map φ) P).IsGerbe J :=
  have := Sheaf.isLocallySurjective_of_epi_addCommGrp φ
  isGerbe_liftingPseudofunctor ((abelianSheafToGrpSheaf J).map φ) P

end Gerbe

section Banding

variable [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]

/-- Transport automorphisms along `liftingFiberEquiv` without changing the underlying torsor
morphism. -/
private def liftingAutMulEquiv {B D : Sheaf J GrpCat.{w}} (φ : B ⟶ D) (P : Torsor D)
    (U : C) (x : (liftingPseudofunctor φ P).obj (.mk (op U))) :
    Aut ((liftingFiberEquiv φ P U).inverse.obj x) ≃* Aut x where
  toFun α := .of (CategoricalPullback.mkIso ((CostructuredArrow.proj _ _).mapIso α.asIso)
    (Iso.refl _)
    (by
      have hw := CostructuredArrow.w α.asIso.hom
      simp only [Iso.refl_hom, Functor.map_id]
      exact hw.trans (Category.comp_id _).symm))
  invFun β := (liftingFiberEquiv φ P U).inverse.mapAut x β
  left_inv _ := Aut.ext (Iso.ext (CostructuredArrow.hom_ext _ _ rfl))
  right_inv _ := Aut.ext (Iso.ext (CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)))
  map_mul' _ _ := Aut.ext (Iso.ext (CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)))

private lemma liftingAutMulEquiv_asIso_hom_fst {B D : Sheaf J GrpCat.{w}} (φ : B ⟶ D)
    (P : Torsor D) (U : C) (x : (liftingPseudofunctor φ P).obj (.mk (op U)))
    (α : Aut ((liftingFiberEquiv φ P U).inverse.obj x)) :
    (liftingAutMulEquiv φ P U x α).asIso.hom.fst = α.asIso.hom.left :=
  (rfl)

section Kernel

variable {A : Sheaf J AddCommGrpCat.{w}} {B D : Sheaf J GrpCat.{w}}
  [∀ U, IsMulCommutative (B.obj.obj U)]
  {i : (abelianSheafToGrpSheaf J).obj A ⟶ B} {φ : B ⟶ D}
  (hi : ∀ U, Function.Injective (i.hom.app U))
  (hker : ∀ U, (i.hom.app U).hom.range = (φ.hom.app U).hom.ker)
  (P : Torsor D)

omit [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)] in
/-- The underlying torsor morphism of `LiftingFiber.kernelTranslationEquiv` is positive
translation by `a`. -/
private lemma kernelTranslationEquiv_asIso_hom_left (U : C)
    [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)]
    {A' B' D' : Sheaf (J.over U) GrpCat.{w}}
    [∀ X, IsMulCommutative (B'.obj.obj X)] {i' : A' ⟶ B'} {φ' : B' ⟶ D'}
    (hi' : ∀ X, Function.Injective (i'.hom.app X))
    (hker' : ∀ X, (i'.hom.app X).hom.range = (φ'.hom.app X).hom.ker)
    {P' : Torsor D'} (L : LiftingFiber φ' P') (a : (A'.obj ⋙ forget GrpCat.{w}).sections) :
    (LiftingFiber.kernelTranslationEquiv hi' hker' L a).asIso.hom.left =
      L.left.translationHom (GrpCat.sectionsMap i'.hom a) := by
  rw [LiftingFiber.kernelTranslationEquiv_apply, LiftingFiber.kernelTranslation_asIso_hom,
    LiftingFiber.kernelTranslationHom_left]

/-- **The positive kernel banding of the stack of lifts.** If `B` is commutative and `i : A ⟶ B`
identifies an abelian sheaf `A` with the kernel of `φ : B ⟶ D`, then `A(U)` identifies with the
automorphism group of each lift over `U` by positive translation along `i`. -/
def liftingPseudofunctorKernelBanding :
    (liftingPseudofunctor φ P).AbelianBanding J A where
  mulEquiv U x :=
    (((abelianSheafToGrpSheafObjEquiv A (op U)).trans
      (overSectionsMulEquiv ((abelianSheafToGrpSheaf J).obj A) U).symm).trans
        (LiftingFiber.kernelTranslationEquiv
          (i := (J.overPullback GrpCat.{w} U).map i)
          (φ := (J.overPullback GrpCat.{w} U).map φ)
          (fun X ↦ hi (op X.unop.left)) (fun X ↦ hker (op X.unop.left))
          ((liftingFiberEquiv φ P U).inverse.obj x))).trans
      (liftingAutMulEquiv φ P U x)
  mapAut_mulEquiv {U V} f x a := by
    apply Aut.ext
    apply Iso.ext
    apply CategoricalPullback.hom_ext
    · simp only [Functor.mapAut_apply_asIso, Functor.mapIso_hom,
        TauCeti.Stack.twoFiberProduct.map_map_fst', MulEquiv.trans_apply,
        liftingAutMulEquiv_asIso_hom_fst]
      refine (congrArg _ (kernelTranslationEquiv_asIso_hom_left U _ _ _ _)).trans ?_
      refine Eq.symm <| (kernelTranslationEquiv_asIso_hom_left V _ _ _ _).trans ?_
      refine Eq.symm ?_
      refine (Torsor.overMapPullback_map_translationHom f x.fst _).trans ?_
      refine congrArg (Torsor.translationHom _) ?_
      refine (GrpCat.sectionsMap_whiskerLeft_sectionsPrecomp _ _ _).symm.trans ?_
      rw [Sheaf.sectionsPrecomp_overSectionsMulEquiv_symm]
      rfl
    · exact Subsingleton.elim _ _
  autMulEquivOfIso_mulEquiv {U x y} e a := by
    apply Aut.ext
    apply Iso.ext
    apply CategoricalPullback.hom_ext
    · simp only [Aut.autMulEquivOfIso_apply_asIso, Iso.trans_hom, Iso.symm_hom,
        TauCeti.Stack.twoFiberProduct.comp_fst', MulEquiv.trans_apply,
        liftingAutMulEquiv_asIso_hom_fst]
      refine (congrArg (e.inv.fst ≫ ·) (congrArg (· ≫ e.hom.fst)
        (kernelTranslationEquiv_asIso_hom_left U _ _ _ _))).trans ?_
      refine Eq.symm <| (kernelTranslationEquiv_asIso_hom_left U _ _ _ _).trans ?_
      refine Eq.symm ?_
      have hih : e.inv.fst ≫ e.hom.fst = 𝟙 _ :=
        congrArg CategoricalPullback.Hom.fst e.inv_hom_id
      exact (congrArg (e.inv.fst ≫ ·)
        (x.fst.translationHom_naturality e.hom.fst _)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hih).trans (Category.id_comp _)))
    · exact Subsingleton.elim _ _

/-- The first component of the kernel band automorphism of `a` is positive translation by the
compatible family of restrictions of `a`. -/
@[simp]
lemma liftingPseudofunctorKernelBanding_mulEquiv_asIso_hom_fst (U : C)
    (x : (liftingPseudofunctor φ P).obj (.mk (op U))) (a : Multiplicative (A.obj.obj (op U))) :
    ((liftingPseudofunctorKernelBanding hi hker P).mulEquiv U x a).asIso.hom.fst =
      x.fst.translationHom
        (GrpCat.sectionsMap ((J.overPullback GrpCat.{w} U).map i).hom
          ((overSectionsMulEquiv ((abelianSheafToGrpSheaf J).obj A) U).symm
            (abelianSheafToGrpSheafObjEquiv A (op U) a))) := by
  simp only [liftingPseudofunctorKernelBanding, MulEquiv.trans_apply,
    liftingAutMulEquiv_asIso_hom_fst]
  exact kernelTranslationEquiv_asIso_hom_left U _ _ _ _

/-- On sections over `X : Over U`, the kernel band automorphism of `a ∈ A(U)` acts by positive
translation by the image under `i` of the restriction of `a` to `X.left`. -/
lemma liftingPseudofunctorKernelBanding_mulEquiv_fst_hom_hom_app (U : C)
    (x : (liftingPseudofunctor φ P).obj (.mk (op U))) (a : Multiplicative (A.obj.obj (op U)))
    (X : (Over U)ᵒᵖ) (p : (x.fst : Torsor (B.over U)).sheaf.obj.obj X) :
    ((liftingPseudofunctorKernelBanding hi hker P).mulEquiv U x a).asIso.hom.fst.hom.hom.app X p =
      letI : MulAction ((B.over U).obj.obj X) ((x.fst : Torsor (B.over U)).sheaf.obj.obj X) :=
        (x.fst : Torsor (B.over U)).mulAction X
      HSMul.hSMul (α := (B.over U).obj.obj X)
        (i.hom.app (op X.unop.left)
          (abelianSheafToGrpSheafObjEquiv A (op X.unop.left)
            (.ofAdd (A.obj.map X.unop.hom.op a.toAdd)))) p := by
  rw [liftingPseudofunctorKernelBanding_mulEquiv_asIso_hom_fst]
  refine (Torsor.translationHom_hom_app (P := (x.fst : Torsor (B.over U))) _ X p).trans ?_
  rw [GrpCat.sectionsπMonoidHom_apply, GrpCat.sectionsMap_apply,
    overSectionsMulEquiv_symm_apply_val,
    abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
  rfl

/-- The kernel band automorphism of `0 ∈ A(U)` is the identity. -/
lemma liftingPseudofunctorKernelBanding_mulEquiv_ofAdd_zero_asIso_hom (U : C)
    (x : (liftingPseudofunctor φ P).obj (.mk (op U))) :
    ((liftingPseudofunctorKernelBanding hi hker P).mulEquiv U x (.ofAdd 0)).asIso.hom = 𝟙 x := by
  rw [ofAdd_zero, map_one]
  rfl

end Kernel

section Abelian

variable [HasSheafify J AddCommGrpCat.{w}]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} [Mono S.f] (hS : S.Exact)
  (P : Torsor ((abelianSheafToGrpSheaf J).obj S.X₃))

/-- **The positive abelian banding of the lifting gerbe.** For a monic exact sequence
`0 → S.X₁ → S.X₂ → S.X₃` of abelian sheaves and an `S.X₃`-torsor `P`, the stack of lifts of `P`
is banded by `S.X₁` through positive translation along `S.f`. -/
def liftingPseudofunctorAbelianBanding :
    (liftingPseudofunctor ((abelianSheafToGrpSheaf J).map S.g) P).AbelianBanding J S.X₁ :=
  liftingPseudofunctorKernelBanding
    (injective_abelianSheafToGrpSheaf_map_hom_app S.f)
    hS.abelianSheafToGrpSheaf_range_eq_ker P

/-- The abelian banding is the kernel banding for the underlying sheaves of groups. -/
lemma liftingPseudofunctorAbelianBanding_def :
    liftingPseudofunctorAbelianBanding hS P =
      liftingPseudofunctorKernelBanding
        (injective_abelianSheafToGrpSheaf_map_hom_app S.f)
        hS.abelianSheafToGrpSheaf_range_eq_ker P :=
  (rfl)

/-- The first component of the abelian band automorphism of `a` is positive translation by the
compatible family of restrictions of `a`. -/
@[simp]
lemma liftingPseudofunctorAbelianBanding_mulEquiv_asIso_hom_fst (U : C)
    (x : (liftingPseudofunctor ((abelianSheafToGrpSheaf J).map S.g) P).obj (.mk (op U)))
    (a : Multiplicative (S.X₁.obj.obj (op U))) :
    ((liftingPseudofunctorAbelianBanding hS P).mulEquiv U x a).asIso.hom.fst =
      x.fst.translationHom
        (GrpCat.sectionsMap
          ((J.overPullback GrpCat.{w} U).map ((abelianSheafToGrpSheaf J).map S.f)).hom
          ((overSectionsMulEquiv ((abelianSheafToGrpSheaf J).obj S.X₁) U).symm
            (abelianSheafToGrpSheafObjEquiv S.X₁ (op U) a))) :=
  liftingPseudofunctorKernelBanding_mulEquiv_asIso_hom_fst _ _ P U x a

/-- On sections over `X : Over U`, the abelian band automorphism of `a ∈ S.X₁(U)` acts by positive
translation by the image under `S.f` of the restriction of `a` to `X.left`. -/
lemma liftingPseudofunctorAbelianBanding_mulEquiv_fst_hom_hom_app (U : C)
    (x : (liftingPseudofunctor ((abelianSheafToGrpSheaf J).map S.g) P).obj (.mk (op U)))
    (a : Multiplicative (S.X₁.obj.obj (op U))) (X : (Over U)ᵒᵖ)
    (p : (x.fst : Torsor (((abelianSheafToGrpSheaf J).obj S.X₂).over U)).sheaf.obj.obj X) :
    ((liftingPseudofunctorAbelianBanding hS P).mulEquiv U x a).asIso.hom.fst.hom.hom.app X p =
      letI : MulAction ((((abelianSheafToGrpSheaf J).obj S.X₂).over U).obj.obj X)
          ((x.fst : Torsor (((abelianSheafToGrpSheaf J).obj S.X₂).over U)).sheaf.obj.obj X) :=
        (x.fst : Torsor (((abelianSheafToGrpSheaf J).obj S.X₂).over U)).mulAction X
      HSMul.hSMul (α := (((abelianSheafToGrpSheaf J).obj S.X₂).over U).obj.obj X)
        (abelianSheafToGrpSheafObjEquiv S.X₂ (op X.unop.left)
          (.ofAdd (S.f.hom.app (op X.unop.left) (S.X₁.obj.map X.unop.hom.op a.toAdd)))) p :=
  liftingPseudofunctorKernelBanding_mulEquiv_fst_hom_hom_app
    (injective_abelianSheafToGrpSheaf_map_hom_app S.f)
    hS.abelianSheafToGrpSheaf_range_eq_ker P U x a X p

/-- The forgetful projection from the lifting gerbe to the stack of `S.X₂`-torsors is compatible
with the kernel inclusion `S.f`. -/
instance bandCompatible_twoFiberProduct_fst :
    Pseudofunctor.BandCompatible S.f (liftingPseudofunctorAbelianBanding hS P)
      (torsorPseudofunctorAbelianBanding S.X₂)
      (TauCeti.Stack.twoFiberProduct.fst
        (torsorPseudofunctorMap ((abelianSheafToGrpSheaf J).map S.g)) P.toTorsorPseudofunctor) := by
  rw [Pseudofunctor.bandCompatible_iff_map_mulEquiv_hom]
  intro U x a
  apply Torsor.hom_ext
  apply ObjectProperty.hom_ext
  ext X p
  refine (liftingPseudofunctorAbelianBanding_mulEquiv_fst_hom_hom_app hS P U x a X p).trans ?_
  refine Eq.trans ?_
    (torsorPseudofunctorAbelianBanding_mulEquiv_hom_hom_app U x.fst
      (.ofAdd (S.f.hom.app (op U) a.toAdd)) X p).symm
  rw [toAdd_ofAdd, NatTrans.naturality_apply S.f.hom X.unop.hom.op a.toAdd]

end Abelian

end Banding

section Neutrality

variable [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  {B D : Sheaf J GrpCat.{w}} (φ : B ⟶ D)

/-- Over every object `U`, the trivial `B.over U`-torsor gives a lift of the restriction of the
trivial `D`-torsor. -/
def liftingPseudofunctorTrivialObj (U : C) :
    (liftingPseudofunctor φ (Torsor.trivial D)).obj (.mk (op U)) :=
  (liftingFiberEquiv φ (Torsor.trivial D) U).functor.obj <|
    (CostructuredArrow.map (Torsor.restrictTrivialIso (J.over U) (Over.forget U) D).inv).obj
      (LiftingFiber.trivial ((J.overPullback GrpCat.{w} U).map φ))

/-- The torsor underlying `liftingPseudofunctorTrivialObj` is the trivial `B.over U`-torsor. -/
@[simp]
lemma liftingPseudofunctorTrivialObj_fst (U : C) :
    (liftingPseudofunctorTrivialObj φ U).fst = Torsor.trivial (B.over U) :=
  (rfl)

/-- The stack of lifts of the trivial torsor is neutral over every terminal object. -/
theorem isNeutral_liftingPseudofunctor_trivial {T : C} (hT : IsTerminal T) :
    Pseudofunctor.IsNeutral (liftingPseudofunctor φ (Torsor.trivial D)) T hT :=
  Pseudofunctor.isNeutral_iff.mpr ⟨liftingPseudofunctorTrivialObj φ T⟩

/-- **Neutrality of the lifting gerbe.** Over a terminal object `T` of `C`, the stack of lifts of
`P` along `φ` is neutral if and only if `P` is isomorphic to the extension of structure group of a
global `B`-torsor. -/
theorem isNeutral_liftingPseudofunctor_iff [HasWeakSheafify J (Type w)]
    [J.WEqualsLocallyBijective (Type w)] (P : Torsor D) {T : C} (hT : IsTerminal T) :
    Pseudofunctor.IsNeutral (liftingPseudofunctor φ P) T hT ↔
      ∃ Q : Torsor B, Nonempty (Q.map φ ≅ P) := by
  rw [Pseudofunctor.isNeutral_iff]
  constructor
  · rintro ⟨x⟩
    let e := Over.equivalenceOfIsTerminal hT
    have : e.functor.IsContinuous (J.over T) J :=
      inferInstanceAs ((Over.forget T).IsContinuous (J.over T) J)
    have : e.functor.IsCocontinuous (J.over T) J :=
      inferInstanceAs ((Over.forget T).IsCocontinuous (J.over T) J)
    have : e.functor.IsDenseSubsite (J.over T) J :=
      e.isDenseSubsite_functor_of_isContinuous_of_isCocontinuous (J.over T) J
    have : e.symm.inverse.IsDenseSubsite (J.over T) J :=
      inferInstanceAs (e.functor.IsDenseSubsite (J.over T) J)
    have : e.inverse.IsDenseSubsite J (J.over T) :=
      inferInstanceAs (e.symm.functor.IsDenseSubsite J (J.over T))
    let L' := (LiftingFiber.restrict J e.inverse
      ((J.overPullback GrpCat.{w} T).map φ) (P.restrict (J.over T) (Over.forget T))).obj
      ((liftingFiberEquiv φ P T).inverse.obj x)
    exact ⟨L'.left, ⟨@asIso _ _ _ _ L'.hom (IsGroupoid.all_isIso _)⟩⟩
  · rintro ⟨Q, ⟨α⟩⟩
    exact ⟨(liftingFiberEquiv φ P T).functor.obj
      ((LiftingFiber.restrict (J.over T) (Over.forget T) φ P).obj
        (CostructuredArrow.mk α.hom))⟩

/-- Over a terminal object `T`, the stack of lifts of `P` along `φ` is neutral if and only if the
class of `P` in `NonabelianH1` lies in the image of `NonabelianH1.map φ`. -/
theorem isNeutral_liftingPseudofunctor_iff_mem_range_map [HasWeakSheafify J (Type w)]
    [J.WEqualsLocallyBijective (Type w)] (P : Torsor D) {T : C} (hT : IsTerminal T) :
    Pseudofunctor.IsNeutral (liftingPseudofunctor φ P) T hT ↔
      NonabelianH1.mk P ∈ Set.range (NonabelianH1.map φ) := by
  rw [isNeutral_liftingPseudofunctor_iff φ P hT, ← LiftingFiber.nonempty_iff]
  constructor
  · rintro ⟨Q, ⟨α⟩⟩
    exact ⟨CostructuredArrow.mk α.hom⟩
  · rintro ⟨L⟩
    exact ⟨L.left, ⟨@asIso _ _ _ _ L.hom (IsGroupoid.all_isIso _)⟩⟩

end Neutrality

section Terminal

variable [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]

/-- When `φ` is an isomorphism, the stack of lifts of any torsor along `φ` is equivalent to the
terminal stack. -/
def liftingPseudofunctorTerminalEquivalence {B D : Sheaf J GrpCat.{w}} (φ : B ⟶ D) [IsIso φ]
    (P : Torsor D) :
    Bicategory.Equivalence (liftingPseudofunctor φ P)
      (TauCeti.Stack.terminal.{max u v (w + 1), max u v w} (C := C)) :=
  (TauCeti.Stack.twoFiberProduct.snd (torsorPseudofunctorMap φ)
    P.toTorsorPseudofunctor).equivalenceOfIsEquivalence

/-- The forward transformation of `liftingPseudofunctorTerminalEquivalence` is the second
projection to the terminal stack. -/
@[simp]
lemma liftingPseudofunctorTerminalEquivalence_hom {B D : Sheaf J GrpCat.{w}} (φ : B ⟶ D) [IsIso φ]
    (P : Torsor D) :
    (liftingPseudofunctorTerminalEquivalence φ P).hom =
      TauCeti.Stack.twoFiberProduct.snd (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor :=
  (rfl)

/-- For a short exact sequence of abelian sheaves with zero kernel, the lifting gerbe of any
torsor is equivalent to the terminal stack. -/
def liftingPseudofunctorTerminalEquivalenceOfIsZero
    [Balanced (Sheaf J AddCommGrpCat.{w})]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact) (hzero : IsZero S.X₁)
    (P : Torsor ((abelianSheafToGrpSheaf J).obj S.X₃)) :
    Bicategory.Equivalence (liftingPseudofunctor ((abelianSheafToGrpSheaf J).map S.g) P)
      (TauCeti.Stack.terminal.{max u v (w + 1), max u v w} (C := C)) :=
  have : IsIso S.g := hS.isIso_g_iff.mpr hzero
  liftingPseudofunctorTerminalEquivalence ((abelianSheafToGrpSheaf J).map S.g) P

end Terminal

section MapIso

variable [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  {B D : Sheaf J GrpCat.{w}} (φ : B ⟶ D) {P P' : Torsor D}

/-- The strong transformation between stacks of lifts induced by an isomorphism `e : P ≅ P'` of
target torsors: it keeps the lifting torsor and composes the structure isomorphism with the
restriction of `e.hom`. -/
-- Exposed so that `.fst` on objects and morphisms reduces definitionally to `x.fst` and `f.fst`.
@[expose] def liftingPseudofunctorMapIsoHom (e : P ≅ P') :
    Pseudofunctor.StrongTrans (liftingPseudofunctor φ P) (liftingPseudofunctor φ P') :=
  TauCeti.Stack.twoFiberProduct.lift (torsorPseudofunctorMap φ) P'.toTorsorPseudofunctor
    (TauCeti.Stack.twoFiberProduct.fst (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor)
    (TauCeti.Stack.twoFiberProduct.snd (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor)
    (TauCeti.Stack.twoFiberProduct.iso (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor ≪≫
      Bicategory.whiskerLeftIso
        (TauCeti.Stack.twoFiberProduct.snd (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor)
        (Torsor.toTorsorPseudofunctorMapIso e))

/-- `liftingPseudofunctorMapIsoHom` keeps the underlying lifting torsor. -/
@[simp]
lemma liftingPseudofunctorMapIsoHom_app_obj_fst (e : P ≅ P') (U : LocallyDiscrete Cᵒᵖ)
    (x : (liftingPseudofunctor φ P).obj U) :
    (((liftingPseudofunctorMapIsoHom φ e).app U).toFunctor.obj x).fst = x.fst :=
  (rfl)

/-- `liftingPseudofunctorMapIsoHom` keeps the underlying morphism of lifting torsors. -/
@[simp]
lemma liftingPseudofunctorMapIsoHom_app_map_fst (e : P ≅ P') (U : LocallyDiscrete Cᵒᵖ)
    {x y : (liftingPseudofunctor φ P).obj U} (f : x ⟶ y) :
    (((liftingPseudofunctorMapIsoHom φ e).app U).toFunctor.map f).fst = f.fst :=
  (rfl)

/-- `liftingPseudofunctorMapIsoHom` composes the structure isomorphism with the restriction of
`e.hom`. -/
@[simp]
lemma liftingPseudofunctorMapIsoHom_app_obj_iso_hom (e : P ≅ P') (U : LocallyDiscrete Cᵒᵖ)
    (x : (liftingPseudofunctor φ P).obj U) :
    (((liftingPseudofunctorMapIsoHom φ e).app U).toFunctor.obj x).iso.hom =
      x.iso.hom ≫ restrictMap (J.over U.as.unop) (Over.forget U.as.unop) e.hom :=
  congrArg (x.iso.hom ≫ ·)
    (Torsor.toTorsorPseudofunctorMapIso_hom_as_app_toNatTrans_app e U x.snd)

private def liftingPseudofunctorMapIsoUnit (e : P ≅ P') :
    𝟙 (liftingPseudofunctor φ P) ≅
      liftingPseudofunctorMapIsoHom φ e ≫ liftingPseudofunctorMapIsoHom φ e.symm :=
  let e₁ : 𝟙 (liftingPseudofunctor φ P) ≫
      TauCeti.Stack.twoFiberProduct.fst (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor ≅
    (liftingPseudofunctorMapIsoHom φ e ≫ liftingPseudofunctorMapIsoHom φ e.symm) ≫
      TauCeti.Stack.twoFiberProduct.fst (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor :=
    (λ_ _).trans <|
      (TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _).symm ≪≫
      Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _).symm ≪≫
      (α_ _ _ _).symm
  let e₂ : 𝟙 (liftingPseudofunctor φ P) ≫
      TauCeti.Stack.twoFiberProduct.snd (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor ≅
    (liftingPseudofunctorMapIsoHom φ e ≫ liftingPseudofunctorMapIsoHom φ e.symm) ≫
      TauCeti.Stack.twoFiberProduct.snd (torsorPseudofunctorMap φ) P.toTorsorPseudofunctor :=
    (λ_ _).trans <|
      (TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _).symm ≪≫
      Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _).symm ≪≫
      (α_ _ _ _).symm
  TauCeti.Stack.twoFiberProduct.isoMk _ _ e₁ e₂ (by
    ext U x
    -- Evaluate the whiskered `e₁`, `e₂` and `iso` components on `x` (mirroring
    -- `TwoFiberProduct.homMk_w`), since `e₁` and `e₂` have identity components.
    change ((torsorPseudofunctorMap φ).app U).toFunctor.map
        ((e₁.hom.as.app U).toNatTrans.app x) ≫
        𝟙 _ ≫ (((liftingPseudofunctorMapIsoHom φ e.symm).app U).toFunctor.obj
          (((liftingPseudofunctorMapIsoHom φ e).app U).toFunctor.obj x)).iso.hom ≫ 𝟙 _ =
      𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ ≫
        (P.toTorsorPseudofunctor.app U).toFunctor.map ((e₂.hom.as.app U).toNatTrans.app x)
    have hfst : (e₁.hom.as.app U).toNatTrans.app x = 𝟙 x.fst := rfl
    have hsnd : (e₂.hom.as.app U).toNatTrans.app x = 𝟙 x.snd := funext fun i ↦ i.elim
    rw [hfst, hsnd, liftingPseudofunctorMapIsoHom_app_obj_iso_hom,
      liftingPseudofunctorMapIsoHom_app_obj_iso_hom]
    refine (congrArg (· ≫ _) (Functor.map_id _ _)).trans <| (Category.id_comp _).trans ?_
    refine (Category.id_comp _).trans <| (Category.comp_id _).trans ?_
    refine Eq.symm <| (Category.id_comp _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Functor.map_id _ _))).trans ?_
    refine (Category.comp_id _).trans ?_
    exact ((Category.assoc _ _ _).trans <|
      (congrArg (x.iso.hom ≫ ·)
        ((restrictMap_comp _ _ e.hom e.inv).symm.trans
          ((congrArg (restrictMap _ _) e.hom_inv_id).trans (restrictMap_id _ _ _)))).trans
        (Category.comp_id _)).symm)

private def liftingPseudofunctorMapIsoCounit (e : P ≅ P') :
    liftingPseudofunctorMapIsoHom φ e.symm ≫ liftingPseudofunctorMapIsoHom φ e ≅
      𝟙 (liftingPseudofunctor φ P') :=
  let e₁ : (liftingPseudofunctorMapIsoHom φ e.symm ≫ liftingPseudofunctorMapIsoHom φ e) ≫
      TauCeti.Stack.twoFiberProduct.fst (torsorPseudofunctorMap φ) P'.toTorsorPseudofunctor ≅
    𝟙 (liftingPseudofunctor φ P') ≫
      TauCeti.Stack.twoFiberProduct.fst (torsorPseudofunctorMap φ) P'.toTorsorPseudofunctor :=
    (α_ _ _ _).trans <|
      Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _ ≪≫
      (λ_ _).symm
  let e₂ : (liftingPseudofunctorMapIsoHom φ e.symm ≫ liftingPseudofunctorMapIsoHom φ e) ≫
      TauCeti.Stack.twoFiberProduct.snd (torsorPseudofunctorMap φ) P'.toTorsorPseudofunctor ≅
    𝟙 (liftingPseudofunctor φ P') ≫
      TauCeti.Stack.twoFiberProduct.snd (torsorPseudofunctorMap φ) P'.toTorsorPseudofunctor :=
    (α_ _ _ _).trans <|
      Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _ ≪≫
      (λ_ _).symm
  TauCeti.Stack.twoFiberProduct.isoMk _ _ e₁ e₂ (by
    ext U x
    -- As for `unit`, evaluate the whiskered components on `x`.
    change ((torsorPseudofunctorMap φ).app U).toFunctor.map
        ((e₁.hom.as.app U).toNatTrans.app x) ≫
        𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ =
      𝟙 _ ≫ (((liftingPseudofunctorMapIsoHom φ e).app U).toFunctor.obj
          (((liftingPseudofunctorMapIsoHom φ e.symm).app U).toFunctor.obj x)).iso.hom ≫ 𝟙 _ ≫
        (P'.toTorsorPseudofunctor.app U).toFunctor.map ((e₂.hom.as.app U).toNatTrans.app x)
    have hfst : (e₁.hom.as.app U).toNatTrans.app x = 𝟙 x.fst := rfl
    have hsnd : (e₂.hom.as.app U).toNatTrans.app x = 𝟙 x.snd := funext fun i ↦ i.elim
    rw [hfst, hsnd, liftingPseudofunctorMapIsoHom_app_obj_iso_hom,
      liftingPseudofunctorMapIsoHom_app_obj_iso_hom]
    refine (congrArg (· ≫ _) (Functor.map_id _ _)).trans <| (Category.id_comp _).trans ?_
    refine (Category.id_comp _).trans <| (Category.comp_id _).trans ?_
    refine Eq.symm <| (Category.id_comp _).trans ?_
    refine (congrArg
      (((x.iso.hom ≫ restrictMap _ _ e.symm.hom) ≫ restrictMap _ _ e.hom) ≫ ·)
      ((Category.id_comp _).trans ((P'.toTorsorPseudofunctor.app U).toFunctor.map_id _))).trans ?_
    refine (Category.comp_id _).trans ?_
    exact (Category.assoc _ _ _).trans <|
      (congrArg (x.iso.hom ≫ ·)
        ((restrictMap_comp _ _ e.inv e.hom).symm.trans
          ((congrArg (restrictMap _ _) e.inv_hom_id).trans (restrictMap_id _ _ _)))).trans
        (Category.comp_id _))

/-- An isomorphism `e : P ≅ P'` of torsors induces an equivalence between their stacks of lifts. -/
def liftingPseudofunctorMapIso (e : P ≅ P') :
    Bicategory.Equivalence (liftingPseudofunctor φ P) (liftingPseudofunctor φ P') where
  hom := liftingPseudofunctorMapIsoHom φ e
  inv := liftingPseudofunctorMapIsoHom φ e.symm
  unit := liftingPseudofunctorMapIsoUnit φ e
  counit := liftingPseudofunctorMapIsoCounit φ e
  left_triangle := by
    apply Iso.ext
    apply TauCeti.Stack.twoFiberProduct.hom_ext
    · ext U x
      -- Every component in `leftZigzagIso unit counit` is an identity on the first projection.
      simp only [Bicategory.leftZigzagIso, Iso.trans_hom, Iso.symm_hom,
        Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.whiskerRight_as_app,
        Cat.Hom₂.comp_app, Cat.whiskerRight_app]
      rfl
    · ext U x
      exact funext fun i ↦ i.elim

/-- The forward transformation of `liftingPseudofunctorMapIso e`. -/
@[simp]
lemma liftingPseudofunctorMapIso_hom (e : P ≅ P') :
    (liftingPseudofunctorMapIso φ e).hom = liftingPseudofunctorMapIsoHom φ e :=
  (rfl)

/-- The inverse transformation of `liftingPseudofunctorMapIso e`. -/
@[simp]
lemma liftingPseudofunctorMapIso_inv (e : P ≅ P') :
    (liftingPseudofunctorMapIso φ e).inv = liftingPseudofunctorMapIsoHom φ e.symm :=
  (rfl)

/-- `liftingPseudofunctorMapIsoHom` preserves the kernel banding. -/
instance bandPreserving_liftingPseudofunctorMapIsoHom
    {A : Sheaf J AddCommGrpCat.{w}} [∀ U, IsMulCommutative (B.obj.obj U)]
    {i : (abelianSheafToGrpSheaf J).obj A ⟶ B}
    (hi : ∀ U, Function.Injective (i.hom.app U))
    (hker : ∀ U, (i.hom.app U).hom.range = (φ.hom.app U).hom.ker) (e : P ≅ P') :
    Pseudofunctor.BandPreserving (liftingPseudofunctorKernelBanding hi hker P)
      (liftingPseudofunctorKernelBanding hi hker P') (liftingPseudofunctorMapIsoHom φ e) := by
  rw [Pseudofunctor.bandPreserving_iff_map_mulEquiv_hom]
  intro U x a
  apply CategoricalPullback.hom_ext
  · simp
    rfl
  · exact Subsingleton.elim _ _

/-- `liftingPseudofunctorMapIsoHom` preserves the abelian banding of a monic exact sequence. -/
instance bandPreserving_liftingPseudofunctorMapIsoHom_abelian
    [HasSheafify J AddCommGrpCat.{w}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} [Mono S.f] (hS : S.Exact)
    {P P' : Torsor ((abelianSheafToGrpSheaf J).obj S.X₃)} (e : P ≅ P') :
    Pseudofunctor.BandPreserving (liftingPseudofunctorAbelianBanding hS P)
      (liftingPseudofunctorAbelianBanding hS P')
      (liftingPseudofunctorMapIsoHom ((abelianSheafToGrpSheaf J).map S.g) e) :=
  bandPreserving_liftingPseudofunctorMapIsoHom
    ((abelianSheafToGrpSheaf J).map S.g)
    (injective_abelianSheafToGrpSheaf_map_hom_app S.f)
    hS.abelianSheafToGrpSheaf_range_eq_ker e

end MapIso

end CategoryTheory.Sheaf.Torsor
