/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp
public import TauCeti.CategoryTheory.Sites.Descent.ChangeBand.Functoriality

/-!
# Coherence comparisons for change of band

Successive changes of band are compared with the change of band along their composite.
The associativity and unit comparisons between these morphisms are determined by their
restrictions along the morphism from the original gerbe.
-/

public noncomputable section

universe t v u

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.AbelianBanding

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [Limits.HasPullbacks C]
  [∀ U : C, HasWeakSheafify (J.over U) (Type t)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type t)]
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{t, max (t + 1) u v}}
  {A B D E : Sheaf J AddCommGrpCat.{t}} (b : F.AbelianBanding J A) [F.IsGerbe J]
  (φ : A ⟶ B) (ψ : B ⟶ D)

section OfEq

variable [(b.changeBand φ).IsStack J] {γ : A ⟶ D} (h : φ ≫ ψ = γ)

/-- The comparison with the iterated change of band for a specified factorization of the
homomorphism `γ`. -/
def changeBandCompHomOfEq : b.changeBand γ ⟶ (b.changeBandBanding φ).changeBand ψ := by
  subst γ
  exact b.changeBandCompHom φ ψ

@[simp]
lemma changeBandCompHomOfEq_rfl :
    b.changeBandCompHomOfEq φ ψ rfl = b.changeBandCompHom φ ψ := (rfl)

instance bandPreserving_changeBandCompHomOfEq :
    BandPreserving (b.changeBandBanding γ) ((b.changeBandBanding φ).changeBandBanding ψ)
      (b.changeBandCompHomOfEq φ ψ h) := by
  subst γ
  rw [changeBandCompHomOfEq_rfl]
  infer_instance

/-- The restriction of the comparison for a specified factorization is the composite of the
two morphisms to the respective changes of band. -/
def toChangeBandCompChangeBandCompHomOfEqIso :
    b.toChangeBand γ ≫ b.changeBandCompHomOfEq φ ψ h ≅
      b.toChangeBand φ ≫ (b.changeBandBanding φ).toChangeBand ψ := by
  subst γ
  exact eqToIso (by rw [changeBandCompHomOfEq_rfl]) ≪≫
    b.toChangeBandCompChangeBandCompHomIso φ ψ

end OfEq

section Unit

/-- Comparing the change of band along the left identity factorization with the
change of band of the unit transformation. -/
def changeBandCompLeftUnitIso :
    b.changeBandCompHomOfEq (𝟙 A) φ (Category.id_comp φ) ≅
      b.changeBandMap φ (b.changeBandBanding (𝟙 A)) (b.toChangeBand (𝟙 A)) :=
  b.changeBandIsoMk φ ((b.changeBandBanding (𝟙 A)).changeBandBanding φ)
    (b.toChangeBandCompChangeBandCompHomOfEqIso (𝟙 A) φ (Category.id_comp φ) ≪≫
      (b.toChangeBandCompChangeBandMapIso φ (b.changeBandBanding (𝟙 A))
        (b.toChangeBand (𝟙 A))).symm)

@[simp]
lemma toChangeBand_whiskerLeft_changeBandCompLeftUnitIso_hom :
    b.toChangeBand φ ◁ (b.changeBandCompLeftUnitIso φ).hom =
      (b.toChangeBandCompChangeBandCompHomOfEqIso (𝟙 A) φ (Category.id_comp φ)).hom ≫
        (b.toChangeBandCompChangeBandMapIso φ (b.changeBandBanding (𝟙 A))
          (b.toChangeBand (𝟙 A))).inv := by
  simp [changeBandCompLeftUnitIso]

@[simp]
lemma toChangeBand_whiskerLeft_changeBandCompLeftUnitIso_inv :
    b.toChangeBand φ ◁ (b.changeBandCompLeftUnitIso φ).inv =
      (b.toChangeBandCompChangeBandMapIso φ (b.changeBandBanding (𝟙 A))
        (b.toChangeBand (𝟙 A))).hom ≫
      (b.toChangeBandCompChangeBandCompHomOfEqIso (𝟙 A) φ (Category.id_comp φ)).inv := by
  simp [changeBandCompLeftUnitIso]

variable [(b.changeBand φ).IsStack J]

/-- Comparing the change of band along the right identity factorization with the
unit transformation of the changed gerbe. -/
def changeBandCompRightUnitIso :
    b.changeBandCompHomOfEq φ (𝟙 B) (Category.comp_id φ) ≅
      (b.changeBandBanding φ).toChangeBand (𝟙 B) :=
  b.changeBandIsoMk φ ((b.changeBandBanding φ).changeBandBanding (𝟙 B))
    (b.toChangeBandCompChangeBandCompHomOfEqIso φ (𝟙 B) (Category.comp_id φ))

@[simp]
lemma toChangeBand_whiskerLeft_changeBandCompRightUnitIso_hom :
    b.toChangeBand φ ◁ (b.changeBandCompRightUnitIso φ).hom =
      (b.toChangeBandCompChangeBandCompHomOfEqIso φ (𝟙 B) (Category.comp_id φ)).hom := by
  simp [changeBandCompRightUnitIso]

@[simp]
lemma toChangeBand_whiskerLeft_changeBandCompRightUnitIso_inv :
    b.toChangeBand φ ◁ (b.changeBandCompRightUnitIso φ).inv =
      (b.toChangeBandCompChangeBandCompHomOfEqIso φ (𝟙 B) (Category.comp_id φ)).inv := by
  simp [changeBandCompRightUnitIso]

end Unit

section Associativity

variable (χ : D ⟶ E) [(b.changeBand φ).IsStack J] [(b.changeBand (φ ≫ ψ)).IsStack J]

/-- The comparison through the change of band along `φ ≫ ψ` restricts to the composite
of the three successive morphisms to the changes of band. -/
def changeBandCompAssocLeftRestrictionIso :
    b.toChangeBand ((φ ≫ ψ) ≫ χ) ≫
        (b.changeBandCompHom (φ ≫ ψ) χ ≫
          (b.changeBandBanding (φ ≫ ψ)).changeBandMap χ
            ((b.changeBandBanding φ).changeBandBanding ψ) (b.changeBandCompHom φ ψ)) ≅
      (b.toChangeBand φ ≫ (b.changeBandBanding φ).toChangeBand ψ) ≫
        ((b.changeBandBanding φ).changeBandBanding ψ).toChangeBand χ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (b.toChangeBandCompChangeBandCompHomIso (φ ≫ ψ) χ) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ ((b.changeBandBanding (φ ≫ ψ)).toChangeBandCompChangeBandMapIso χ
      ((b.changeBandBanding φ).changeBandBanding ψ) (b.changeBandCompHom φ ψ)) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (b.toChangeBandCompChangeBandCompHomIso φ ψ) _

/-- The comparison through the change of band along `ψ ≫ χ` restricts to the composite
of the three successive morphisms to the changes of band. -/
def changeBandCompAssocRightRestrictionIso :
    b.toChangeBand ((φ ≫ ψ) ≫ χ) ≫
      (b.changeBandCompHomOfEq φ (ψ ≫ χ) (Category.assoc φ ψ χ).symm ≫
        (b.changeBandBanding φ).changeBandCompHom ψ χ) ≅
      (b.toChangeBand φ ≫ (b.changeBandBanding φ).toChangeBand ψ) ≫
        ((b.changeBandBanding φ).changeBandBanding ψ).toChangeBand χ :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (b.toChangeBandCompChangeBandCompHomOfEqIso φ (ψ ≫ χ)
      (Category.assoc φ ψ χ).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((b.changeBandBanding φ).toChangeBandCompChangeBandCompHomIso ψ χ) ≪≫
    (α_ _ _ _).symm

/-- The associativity modification comparing the two ways of passing from a change of band
along a triple composite to the three successive changes of band. -/
def changeBandCompAssocIso :
    b.changeBandCompHom (φ ≫ ψ) χ ≫
        (b.changeBandBanding (φ ≫ ψ)).changeBandMap χ
          ((b.changeBandBanding φ).changeBandBanding ψ) (b.changeBandCompHom φ ψ) ≅
      b.changeBandCompHomOfEq φ (ψ ≫ χ) (Category.assoc φ ψ χ).symm ≫
        (b.changeBandBanding φ).changeBandCompHom ψ χ :=
  haveI := BandPreserving.comp (bF := b.changeBandBanding ((φ ≫ ψ) ≫ χ))
    (bH := ((b.changeBandBanding φ).changeBandBanding ψ).changeBandBanding χ)
    ((b.changeBandBanding (φ ≫ ψ)).changeBandBanding χ) (b.changeBandCompHom (φ ≫ ψ) χ)
    ((b.changeBandBanding (φ ≫ ψ)).changeBandMap χ
      ((b.changeBandBanding φ).changeBandBanding ψ) (b.changeBandCompHom φ ψ))
  haveI := BandPreserving.comp (bF := b.changeBandBanding ((φ ≫ ψ) ≫ χ))
    (bH := ((b.changeBandBanding φ).changeBandBanding ψ).changeBandBanding χ)
    ((b.changeBandBanding φ).changeBandBanding (ψ ≫ χ))
    (b.changeBandCompHomOfEq φ (ψ ≫ χ) (Category.assoc φ ψ χ).symm)
    ((b.changeBandBanding φ).changeBandCompHom ψ χ)
  b.changeBandIsoMk ((φ ≫ ψ) ≫ χ)
    (((b.changeBandBanding φ).changeBandBanding ψ).changeBandBanding χ)
    (b.changeBandCompAssocLeftRestrictionIso φ ψ χ ≪≫
      (b.changeBandCompAssocRightRestrictionIso φ ψ χ).symm)

@[simp]
lemma toChangeBand_whiskerLeft_changeBandCompAssocIso_hom :
    b.toChangeBand ((φ ≫ ψ) ≫ χ) ◁ (b.changeBandCompAssocIso φ ψ χ).hom =
      (b.changeBandCompAssocLeftRestrictionIso φ ψ χ).hom ≫
        (b.changeBandCompAssocRightRestrictionIso φ ψ χ).inv := by
  simp [changeBandCompAssocIso]

@[simp]
lemma toChangeBand_whiskerLeft_changeBandCompAssocIso_inv :
    b.toChangeBand ((φ ≫ ψ) ≫ χ) ◁ (b.changeBandCompAssocIso φ ψ χ).inv =
      (b.changeBandCompAssocRightRestrictionIso φ ψ χ).hom ≫
        (b.changeBandCompAssocLeftRestrictionIso φ ψ χ).inv := by
  simp [changeBandCompAssocIso]

end Associativity

/-- The slice comparison identifies the morphism of the unit equivalence on the slice with
the restriction of the morphism of the unit equivalence on the base. The cast uses preservation
of the identity homomorphism by restriction of sheaves. -/
def changeBandOverIdIso (U : C) :
    cast (congrArg (fun γ : (J.overPullback AddCommGrpCat U).obj A ⟶
      (J.overPullback AddCommGrpCat U).obj A ↦ F.over U ⟶ (b.over U).changeBand γ)
      ((J.overPullback AddCommGrpCat U).map_id A).symm) (b.over U).changeBandIdEquivalence.hom ≫
      (b.changeBandOverEquivalence (𝟙 A) U).hom ≅
        (Over.forget U).op.toPseudofunctor.whiskerLeft (b.changeBandIdEquivalence.hom) := by
  have h (γ : (J.overPullback AddCommGrpCat U).obj A ⟶ (J.overPullback AddCommGrpCat U).obj A)
      (e : 𝟙 _ = γ) :
      cast (congrArg (fun f ↦ F.over U ⟶ (b.over U).changeBand f) e)
        ((b.over U).toChangeBand (𝟙 _)) = (b.over U).toChangeBand γ := by
    subst γ
    rfl
  exact eqToIso (by
    rw [changeBandIdEquivalence_hom, h _ ((J.overPullback AddCommGrpCat U).map_id A).symm]) ≪≫
    b.toChangeBandCompChangeBandOverEquivalenceHomIso (𝟙 A) U ≪≫
      eqToIso (by rw [changeBandIdEquivalence_hom])

section Over

variable (U : C) [(b.changeBand φ).IsStack J] [(b.changeBand (φ ≫ ψ)).IsStack J]

variable [((b.over U).changeBand ((J.overPullback AddCommGrpCat U).map φ)).IsStack (J.over U)]
  [((b.over U).changeBand ((J.overPullback AddCommGrpCat U).map (φ ≫ ψ))).IsStack (J.over U)]
  [(((b.changeBandBanding φ).over U).changeBand
    ((J.overPullback AddCommGrpCat U).map ψ)).IsStack (J.over U)]

/-- Restricting a composite change of band to the slice in two successive steps agrees,
on the original gerbe restricted to the slice, with restricting the two unit morphisms. -/
def changeBandOverCompLeftRestrictionIso :
    (b.over U).toChangeBand ((J.overPullback AddCommGrpCat U).map (φ ≫ ψ)) ≫
      ((b.over U).changeBandCompHomOfEq ((J.overPullback AddCommGrpCat U).map φ)
        ((J.overPullback AddCommGrpCat U).map ψ)
          ((J.overPullback AddCommGrpCat U).map_comp φ ψ).symm ≫
        ((b.over U).changeBandBanding ((J.overPullback AddCommGrpCat U).map φ)).changeBandMap
          ((J.overPullback AddCommGrpCat U).map ψ) ((b.changeBandBanding φ).over U)
        (b.changeBandOverEquivalence φ U).hom ≫
        ((b.changeBandBanding φ).changeBandOverEquivalence ψ U).hom) ≅
      (Over.forget U).op.toPseudofunctor.whiskerLeft (b.toChangeBand φ) ≫
        (Over.forget U).op.toPseudofunctor.whiskerLeft ((b.changeBandBanding φ).toChangeBand ψ) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso ((b.over U).toChangeBandCompChangeBandCompHomOfEqIso
      ((J.overPullback AddCommGrpCat U).map φ) ((J.overPullback AddCommGrpCat U).map ψ)
      ((J.overPullback AddCommGrpCat U).map_comp φ ψ).symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫
    whiskerLeftIso _ (whiskerRightIso
      (((b.over U).changeBandBanding
        ((J.overPullback AddCommGrpCat U).map φ)).toChangeBandCompChangeBandMapIso
        ((J.overPullback AddCommGrpCat U).map ψ) ((b.changeBandBanding φ).over U)
        (b.changeBandOverEquivalence φ U).hom)
      _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _
      ((b.changeBandBanding φ).toChangeBandCompChangeBandOverEquivalenceHomIso ψ U)) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (b.toChangeBandCompChangeBandOverEquivalenceHomIso φ U) _

/-- Restricting the comparison for a composite change of band to a slice agrees on the
original gerbe restricted to the slice with restricting the two unit morphisms. -/
def changeBandOverCompRightRestrictionIso :
    (b.over U).toChangeBand ((J.overPullback AddCommGrpCat U).map (φ ≫ ψ)) ≫
      ((b.changeBandOverEquivalence (φ ≫ ψ) U).hom ≫
        (Over.forget U).op.toPseudofunctor.whiskerLeft (b.changeBandCompHom φ ψ)) ≅
      (Over.forget U).op.toPseudofunctor.whiskerLeft (b.toChangeBand φ) ≫
        (Over.forget U).op.toPseudofunctor.whiskerLeft ((b.changeBandBanding φ).toChangeBand ψ) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (b.toChangeBandCompChangeBandOverEquivalenceHomIso (φ ≫ ψ) U) _ ≪≫
    ((Pseudofunctor.precomp Cat.{t, max (t + 1) u v}
      (Over.forget U).op.toPseudofunctor).mapComp _ _).symm ≪≫
    (Pseudofunctor.precomp Cat.{t, max (t + 1) u v}
      (Over.forget U).op.toPseudofunctor).map₂Iso (b.toChangeBandCompChangeBandCompHomIso φ ψ) ≪≫
    (Pseudofunctor.precomp Cat.{t, max (t + 1) u v} (Over.forget U).op.toPseudofunctor).mapComp _ _

/-- The slice comparison respects successive changes of band. The two paths from extension
along the restricted composite to the restriction of the iterated change of band are
canonically isomorphic. -/
def changeBandOverCompIso :
    (b.over U).changeBandCompHomOfEq ((J.overPullback AddCommGrpCat U).map φ)
        ((J.overPullback AddCommGrpCat U).map ψ)
        ((J.overPullback AddCommGrpCat U).map_comp φ ψ).symm ≫
      ((b.over U).changeBandBanding ((J.overPullback AddCommGrpCat U).map φ)).changeBandMap
        ((J.overPullback AddCommGrpCat U).map ψ) ((b.changeBandBanding φ).over U)
        (b.changeBandOverEquivalence φ U).hom ≫
      ((b.changeBandBanding φ).changeBandOverEquivalence ψ U).hom ≅
    (b.changeBandOverEquivalence (φ ≫ ψ) U).hom ≫
      (Over.forget U).op.toPseudofunctor.whiskerLeft (b.changeBandCompHom φ ψ) :=
  haveI := BandPreserving.comp (bF := ((b.over U).changeBandBanding
      ((J.overPullback AddCommGrpCat U).map φ)).changeBandBanding
      ((J.overPullback AddCommGrpCat U).map ψ))
    (bH := ((b.changeBandBanding φ).changeBandBanding ψ).over U)
    (((b.changeBandBanding φ).over U).changeBandBanding ((J.overPullback AddCommGrpCat U).map ψ))
    (((b.over U).changeBandBanding ((J.overPullback AddCommGrpCat U).map φ)).changeBandMap
      ((J.overPullback AddCommGrpCat U).map ψ) ((b.changeBandBanding φ).over U)
        (b.changeBandOverEquivalence φ U).hom)
    ((b.changeBandBanding φ).changeBandOverEquivalence ψ U).hom
  haveI := BandPreserving.comp (bF := (b.over U).changeBandBanding
      ((J.overPullback AddCommGrpCat U).map (φ ≫ ψ)))
    (bH := ((b.changeBandBanding φ).changeBandBanding ψ).over U)
    (((b.over U).changeBandBanding ((J.overPullback AddCommGrpCat U).map φ)).changeBandBanding
      ((J.overPullback AddCommGrpCat U).map ψ))
    ((b.over U).changeBandCompHomOfEq ((J.overPullback AddCommGrpCat U).map φ)
        ((J.overPullback AddCommGrpCat U).map ψ)
      ((J.overPullback AddCommGrpCat U).map_comp φ ψ).symm)
    (((b.over U).changeBandBanding ((J.overPullback AddCommGrpCat U).map φ)).changeBandMap
      ((J.overPullback AddCommGrpCat U).map ψ) ((b.changeBandBanding φ).over U)
      (b.changeBandOverEquivalence φ U).hom ≫
      ((b.changeBandBanding φ).changeBandOverEquivalence ψ U).hom)
  haveI := BandPreserving.comp (bF := (b.over U).changeBandBanding
      ((J.overPullback AddCommGrpCat U).map (φ ≫ ψ)))
    (bH := ((b.changeBandBanding φ).changeBandBanding ψ).over U)
    ((b.changeBandBanding (φ ≫ ψ)).over U)
    (b.changeBandOverEquivalence (φ ≫ ψ) U).hom
    ((Over.forget U).op.toPseudofunctor.whiskerLeft (b.changeBandCompHom φ ψ))
  (b.over U).changeBandIsoMk ((J.overPullback AddCommGrpCat U).map (φ ≫ ψ))
    (((b.changeBandBanding φ).changeBandBanding ψ).over U)
    (b.changeBandOverCompLeftRestrictionIso φ ψ U ≪≫
      (b.changeBandOverCompRightRestrictionIso φ ψ U).symm)

@[simp]
lemma toChangeBand_whiskerLeft_changeBandOverCompIso_hom :
    (b.over U).toChangeBand ((J.overPullback AddCommGrpCat U).map (φ ≫ ψ)) ◁
        (b.changeBandOverCompIso φ ψ U).hom =
      (b.changeBandOverCompLeftRestrictionIso φ ψ U).hom ≫
        (b.changeBandOverCompRightRestrictionIso φ ψ U).inv := by
  simp [changeBandOverCompIso]

@[simp]
lemma toChangeBand_whiskerLeft_changeBandOverCompIso_inv :
    (b.over U).toChangeBand ((J.overPullback AddCommGrpCat U).map (φ ≫ ψ)) ◁
        (b.changeBandOverCompIso φ ψ U).inv =
      (b.changeBandOverCompRightRestrictionIso φ ψ U).hom ≫
        (b.changeBandOverCompLeftRestrictionIso φ ψ U).inv := by
  simp [changeBandOverCompIso]

end Over

end CategoryTheory.Pseudofunctor.AbelianBanding
