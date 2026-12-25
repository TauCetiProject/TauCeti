/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.Cohomology.Automorphism
public import TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.Cohomology.IsoClasses

/-!
# The stack `h¹/h⁰` of a two-term complex with zero differential

Let `P` and `Q` be sheaves of abelian groups on a site `(C, J)`. This file shows that the stack
`h¹/h⁰ = [Q/P]` of the complex `0 : P ⟶ Q` is, fibre by fibre, the product of the sheaf `Q` and the
stack `[0/P]` of the complex `P ⟶ 0` (`TauCeti.TwoTermComplex.inDegreeZero`).

In this file `[0/P]` is the model of the classifying stack of `P`. It is not the definition
`TauCeti.Stack.classifying` of the classifying stack, and no equivalence between the two is proved
here. The stack `[0/P]` is a gerbe (`TauCeti.Stack.quotientGroupoidStack.isGerbe_inDegreeZero`) with
the zero object as a global section, and it is banded by `P`
(`TauCeti.Stack.quotientGroupoidStack.banding`,
`TauCeti.TwoTermComplex.cohomologySheafZeroInDegreeZeroIso`). The two projections of `[Q/P]` are the
section of `Q` attached to an object (`TauCeti.Stack.quotientGroupoidStack.zeroFst`) and the
transformation induced by the morphism of complexes from `P ⟶ Q` to `P ⟶ 0`
(`TauCeti.Stack.quotientGroupoidStack.zeroSnd`). Together they are an equivalence onto the product
of the fibres over every object
(`TauCeti.Stack.quotientGroupoidStack.isEquivalence_zeroFst_prod_zeroSnd`).

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §2.
-/

public section

noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor MonoidalCategory TauCeti.TwoTermComplex

namespace TauCeti.TwoTermComplex

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The two-term complex `P ⟶ 0` with an abelian presheaf `P` in degree zero. Its stack `h¹/h⁰` is
the model `[0/P]` of the classifying stack of `P` used in this file. -/
abbrev inDegreeZero (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w} :=
  ofHom (0 : P ⟶ (Functor.const _).obj (.of PUnit))

/-- The complex `P ⟶ 0` has only the zero section in degree one. -/
instance subsingleton_inDegreeZero_obj_right (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (U : Cᵒᵖ) :
    Subsingleton ((inDegreeZero P).obj U).right :=
  inferInstanceAs (Subsingleton PUnit)

/-- The quotient groupoids of `P ⟶ 0` form a prestack when `P` is a sheaf. -/
instance isPrestack_quotientGroupoid_inDegreeZero (P : Sheaf J AddCommGrpCat.{w}) :
    (quotientGroupoid (inDegreeZero P.obj)).IsPrestack J :=
  isPrestack_quotientGroupoid _ J (P.isSheaf_obj_comp (forget AddCommGrpCat))
    fun U _ _ _ _ _ _ _ ↦ (subsingleton_inDegreeZero_obj_right P.obj (op U)).elim _ _

/-- The cohomology sheaf `H⁰` of the complex `P ⟶ 0` is `P`. -/
def cohomologySheafZeroInDegreeZeroIso (P : Sheaf J AddCommGrpCat.{w}) :
    cohomologySheafZero J (inDegreeZero P.obj) ≅ P :=
  (fullyFaithfulSheafToPresheaf J _).preimageIso (NatIso.ofComponents
    (fun _ ↦ AddEquiv.toAddCommGrpIso
      { toFun a := a.val
        invFun a := ⟨a, Subsingleton.elim _ _⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl }) fun _ ↦ rfl)

/-- The isomorphism `cohomologySheafZeroInDegreeZeroIso` sends a section of the kernel to
itself. -/
@[simp]
lemma cohomologySheafZeroInDegreeZeroIso_hom_hom_app_hom_apply (P : Sheaf J AddCommGrpCat.{w})
    (U : Cᵒᵖ) (a : ((inDegreeZero P.obj).obj U).hom.hom.ker) :
    ((cohomologySheafZeroInDegreeZeroIso P).hom.hom.app U).hom a = a.val :=
  (rfl)

/-- The inverse of `cohomologySheafZeroInDegreeZeroIso` sends a section of `P` to itself, as a
section of the kernel. -/
@[simp]
lemma coe_cohomologySheafZeroInDegreeZeroIso_inv_hom_app_hom_apply (P : Sheaf J AddCommGrpCat.{w})
    (U : Cᵒᵖ) (a : P.obj.obj U) :
    (show ((inDegreeZero P.obj).obj U).hom.hom.ker from
      ((cohomologySheafZeroInDegreeZeroIso P).inv.hom.app U).hom a).val = a :=
  (rfl)

/-- The differential of the complex given by the zero morphism `P ⟶ Q` vanishes on sections. -/
lemma ofHom_zero_obj_hom_apply (P Q : Sheaf J AddCommGrpCat.{w}) (U : Cᵒᵖ)
    (a : ((ofHom (0 : P ⟶ Q).hom).obj U).left) :
    ((ofHom (0 : P ⟶ Q).hom).obj U).hom.hom a = 0 :=
  have h : (0 : P ⟶ Q).hom = 0 := (sheafToPresheaf J AddCommGrpCat.{w}).map_zero P Q
  congr((($h).app U).hom a)

/-- For the zero morphism `P ⟶ Q`, the identification `ofHomRight` of degree one with `Q` vanishes
on the range of the differential. -/
lemma ofHomRight_zero_app_hom_apply_d (P Q : Sheaf J AddCommGrpCat.{w}) (U : Cᵒᵖ)
    (a : ((ofHom (0 : P ⟶ Q).hom).obj U).left) :
    ((ofHomRight (0 : P ⟶ Q).hom).app U).hom (((ofHom (0 : P ⟶ Q).hom).obj U).hom.hom a) = 0 := by
  rw [ofHom_zero_obj_hom_apply, map_zero]

end TauCeti.TwoTermComplex

namespace TauCeti.Stack.quotientGroupoidStack

open Stackification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [HasPullbacks C]

/-- The stack `[0/P]`, for a sheaf of abelian groups `P`, is a gerbe. -/
instance isGerbe_inDegreeZero [J.HasCofinalSmallCovers.{v}] (P : Sheaf J AddCommGrpCat.{w}) :
    (quotientGroupoidStack (inDegreeZero P.obj) J).IsGerbe J :=
  isGerbe_of_locallySurjective fun T _ ↦
    ⟨⊤, J.top_mem T, fun _ _ _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

variable (P Q : Sheaf J AddCommGrpCat.{w})

/-- The section of `Q` attached to an object of the stack `[Q/P]` of the zero morphism `P ⟶ Q`,
glued from its local sections. -/
abbrev attachedSection {U : C} (A : Obj.{v} J (quotientGroupoid (ofHom (0 : P ⟶ Q).hom)) U) :
    Q.obj.obj (op U) :=
  glueSection (ofHomRight (0 : P ⟶ Q).hom) (ofHomRight_zero_app_hom_apply_d P Q) A

open scoped StrongTrans in
/-- The first projection of the stack `[Q/P]` of the zero morphism `P ⟶ Q`: it sends an object to
the section of `Q` glued from its local sections. -/
def zeroFst : quotientGroupoidStack (ofHom (0 : P ⟶ Q).hom) J ⟶
    ofPresheaf.{max (v + 1) u} (Sheaf.sectionSheaf.{w} Q).obj :=
  glueTrans (ofHomRight (0 : P ⟶ Q).hom) (ofHomRight_zero_app_hom_apply_d P Q)

/-- The first projection sends an object to its attached section of `Q`. -/
lemma objEquiv_zeroFst_app_obj {U : C}
    (A : Obj.{v} J (quotientGroupoid (ofHom (0 : P ⟶ Q).hom)) U) :
    ofPresheaf.objEquiv (op U) (((zeroFst P Q).app (.mk (op U))).toFunctor.obj A) =
      ULift.up (attachedSection P Q A) :=
  objEquiv_glueTrans_app_obj _ _ A

/-- The morphism of complexes from `0 : P ⟶ Q` to `P ⟶ 0` which is the identity in degree zero. -/
@[expose, simps]
def zeroToInDegreeZero : ofHom (0 : P ⟶ Q).hom ⟶ inDegreeZero P.obj where
  app U := Arrow.homMk (𝟙 _) 0 (by ext; exact Subsingleton.elim _ _)
  naturality _ _ _ := Arrow.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
    (by ext; exact Subsingleton.elim _ _)

open scoped StrongTrans in
/-- The second projection of the stack `[Q/P]` of the zero morphism `P ⟶ Q`, to the stack
`[0/P]`. -/
abbrev zeroSnd : quotientGroupoidStack (ofHom (0 : P ⟶ Q).hom) J ⟶
    quotientGroupoidStack (inDegreeZero P.obj) J :=
  quotientGroupoidStackMap (zeroToInDegreeZero P Q) J

omit [HasPullbacks C] in
variable {P Q} in
/-- The section of `Q` attached to an object `A` of `[Q/P]` restricts to the local sections of
`A`. -/
lemma map_comp_attachedSection {U : C}
    (A : Obj.{v} J (quotientGroupoid (ofHom (0 : P ⟶ Q).hom)) U) ⦃T : C⦄ ⦃i : A.ι⦄
    (a : T ⟶ A.X i) :
    (Q.obj.map (a ≫ A.f i).op).hom (attachedSection P Q A) =
      (Q.obj.map a.op).hom (sec A i) :=
  (map_comp_glueSection _ (ofHomRight_zero_app_hom_apply_d P Q) A a).trans
    (ofHomRight_app_hom_apply _ _ _)

omit [HasPullbacks C] in
variable {P Q} in
/-- Two objects of `[Q/P]` with the same attached section of `Q` have the same local sections. -/
private lemma map_sec_eq_of_attachedSection_eq {U : C}
    {A B : Obj.{v} J (quotientGroupoid (ofHom (0 : P ⟶ Q).hom)) U}
    (e : attachedSection P Q A = attachedSection P Q B) ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄
    (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j) :
    (Q.obj.map a.op).hom (sec A i) = (Q.obj.map b.op).hom (sec B j) := by
  rw [← map_comp_attachedSection, ← map_comp_attachedSection, e, h]

variable {P Q} in
/-- The second projection of `[Q/P]` does not change the labels of a morphism. -/
private lemma localLabel_zeroSnd_map {U : C}
    {A B : Obj.{v} J (quotientGroupoid (ofHom (0 : P ⟶ Q).hom)) U} (φ : A ⟶ B) ⦃T : C⦄ ⦃i : A.ι⦄
    ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j) :
    localLabel (A := Obj.mapObj (quotientGroupoidMap (zeroToInDegreeZero P Q)) A)
      (B := Obj.mapObj (quotientGroupoidMap (zeroToInDegreeZero P Q)) B)
      ((Obj.mapFunctor J (quotientGroupoidMap (zeroToInDegreeZero P Q)) U).map φ) a b h =
        localLabel φ a b h :=
  localLabel_mapFunctor_map (zeroToInDegreeZero P Q) φ a b h

variable {P Q} in
/-- A morphism of `[Q/P]` with given image in the stack `[0/P]`, between objects with the same
attached section of `Q`. Its labels are those of the image. -/
private lemma exists_mapFunctor_map_eq {U : C}
    {A B : Obj.{v} J (quotientGroupoid (ofHom (0 : P ⟶ Q).hom)) U}
    (e : attachedSection P Q A = attachedSection P Q B)
    (ψ : Obj.mapObj (quotientGroupoidMap (zeroToInDegreeZero P Q)) A ⟶
      Obj.mapObj (quotientGroupoidMap (zeroToInDegreeZero P Q)) B) :
    ∃ φ : A ⟶ B, (Obj.mapFunctor J (quotientGroupoidMap (zeroToInDegreeZero P Q)) U).map φ = ψ := by
  refine ⟨homOfLabel (fun T i j a b h ↦ localLabel ψ a b h)
    (fun T i j a b h ↦
      ((congrArg (· + _) (ofHom_zero_obj_hom_apply P Q _ (localLabel ψ a b h))).trans
        (zero_add _)).trans (map_sec_eq_of_attachedSection_eq e a b h))
    (fun T i j a b h T' g ↦ map_localLabel ψ a b h g)
    (fun T i i' j j' a a' b b' h h' ha hb ↦ ?_), hom_ext fun T i j a b h ↦ ?_⟩
  · have h₁ := transition_add_localLabel ψ a a' b' ha h'
    have h₂ := localLabel_add_transition ψ a b b' h hb
    rw [transition_mapObj] at h₁ h₂
    exact h₁.trans h₂.symm
  · rw [localLabel_zeroSnd_map]
    exact localLabel_homOfLabel (A := A) (B := B) _ _ _ _ a b h

variable {P Q} in
/-- Every section of `Q` and object of the stack `[0/P]` come from an object of `[Q/P]`: its local
sections are the restrictions of the section of `Q` and its transition sections are those of the
object of `[0/P]`. -/
private lemma exists_attachedSection_eq {U : C} (s : Q.obj.obj (op U))
    (B : Obj.{v} J (quotientGroupoid (inDegreeZero P.obj)) U) :
    ∃ A : Obj.{v} J (quotientGroupoid (ofHom (0 : P ⟶ Q).hom)) U, attachedSection P Q A = s ∧
      Nonempty (Obj.mapObj (quotientGroupoidMap (zeroToInDegreeZero P Q)) A ⟶ B) := by
  let A : Obj.{v} J (quotientGroupoid (ofHom (0 : P ⟶ Q).hom)) U :=
    ofCocycle B.f B.mem (fun i ↦ (Q.obj.map (B.f i).op).hom s)
      (fun _ _ _ a b h ↦ transition B a b h)
      (fun T i j a b h ↦ ((congrArg (· + _)
          (ofHom_zero_obj_hom_apply P Q _ (transition B a b h))).trans (zero_add _)).trans (by
        have e (k : B.ι) (c : T ⟶ B.X k) : (Q.obj.map c.op).hom ((Q.obj.map (B.f k).op).hom s) =
            (Q.obj.map (c ≫ B.f k).op).hom s := by simp
        exact (e i a).trans ((congrArg (fun q : T ⟶ U ↦ (Q.obj.map q.op).hom s) h).trans
          (e j b).symm)))
      (fun _ _ _ a b h _ g ↦ map_transition B a b h g) (fun _ _ a ↦ transition_self B a _)
      (fun _ _ _ _ a b d h h' ↦ transition_add_transition B a b d h h')
  have hs (i : B.ι) : sec A i = (Q.obj.map (B.f i).op).hom s :=
    sec_ofCocycle (K := ofHom (0 : P ⟶ Q).hom) _ _ _ _ _ _ _ _ i
  refine ⟨A, (eq_glueSection (A := A) _ _ fun i ↦
      ((ofHomRight_app_hom_apply _ _ _).trans (hs i)).symm).symm,
    ⟨homOfLabel (fun _ _ _ a b h ↦ transition B a b h)
      (fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ a b h _ g ↦ map_transition B a b h g)
      (fun T i i' j j' a a' b b' h h' ha hb ↦ ?_)⟩⟩
  refine (congrArg (· + _) ((transition_mapObj (zeroToInDegreeZero P Q) A a a' ha).trans
    (transition_ofCocycle (K := ofHom (0 : P ⟶ Q).hom) _ _ _ _ _ _ _ _ a a' ha))).trans ?_
  exact (transition_add_transition B a a' b' ha h').trans
    (transition_add_transition B a b b' h hb).symm

/-- **The stack `h¹/h⁰` of a complex with zero differential is a product.** Over every object, the
two projections identify the fibre of `[Q/P]`, for the zero morphism `P ⟶ Q`, with the product of
the discrete category of sections of `Q` and the fibre of the stack `[0/P]`. -/
theorem isEquivalence_zeroFst_prod_zeroSnd (X : LocallyDiscrete Cᵒᵖ) :
    (((zeroFst P Q).app X).toFunctor.prod' ((zeroSnd P Q).app X).toFunctor).IsEquivalence where
  faithful := ⟨fun {A B φ ψ} h ↦ hom_ext (U := X.as.unop) (A := A) (B := B) fun T i j a b hab ↦ by
    have h₂ : (Obj.mapFunctor J (quotientGroupoidMap (zeroToInDegreeZero P Q)) X.as.unop).map φ =
      (Obj.mapFunctor J (quotientGroupoidMap (zeroToInDegreeZero P Q)) X.as.unop).map ψ :=
        congrArg Prod.snd h
    rw [← localLabel_zeroSnd_map φ, ← localLabel_zeroSnd_map ψ, h₂]⟩
  full := ⟨fun {A B} f ↦ by
    have e : attachedSection P Q (U := X.as.unop) A = attachedSection P Q (U := X.as.unop) B :=
      congrArg ULift.down ((objEquiv_zeroFst_app_obj P Q (U := X.as.unop) A).symm.trans
        ((ofPresheaf.eq_of_hom (X := X.as) f.1).trans
          (objEquiv_zeroFst_app_obj P Q (U := X.as.unop) B)))
    obtain ⟨φ, hφ⟩ := exists_mapFunctor_map_eq (U := X.as.unop) e f.2
    exact ⟨φ, Prod.ext (Subsingleton.elim _ _) hφ⟩⟩
  essSurj := ⟨fun ⟨y, B⟩ ↦ by
    obtain ⟨A, hA, ⟨e⟩⟩ :=
      exists_attachedSection_eq (U := X.as.unop) (ofPresheaf.objEquiv X.as y).down B
    let e' : Obj.mapObj (quotientGroupoidMap (zeroToInDegreeZero P Q)) A ≅
      (show Obj.{v} J (quotientGroupoid (inDegreeZero P.obj)) X.as.unop from B) := asIso e
    exact ⟨A, ⟨Iso.prod (ofPresheaf.isoMk (X := X.as)
      ((objEquiv_zeroFst_app_obj P Q (U := X.as.unop) A).trans (congrArg ULift.up hA)))
        e'⟩⟩⟩

end TauCeti.Stack.quotientGroupoidStack
