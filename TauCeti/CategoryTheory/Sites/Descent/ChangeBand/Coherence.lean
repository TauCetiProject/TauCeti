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

The equivalence `changeBandOverEquivalence` between the change of band of a restriction to a slice
and the restriction of the change of band is also compared with successive changes of band: the two
ways of passing from `((φ ≫ ψ)|U)_* (F|U)` to `(ψ_* (φ_* F))|U` are canonically isomorphic. For the
unit, `changeBandIdEquivalence_hom` identifies the unit equivalence with `toChangeBand (𝟙 A)`, so
the restriction isomorphism `toChangeBandCompChangeBandOverEquivalenceHomIso (𝟙 A) U` is the
compatibility of the slice comparison with the unit equivalences.

## Main declarations

In the namespace `CategoryTheory.Pseudofunctor.AbelianBanding`:

* `changeBandCompHomOfEq`: the comparison with the iterated change of band for a specified
  factorization of a homomorphism, with its restriction `toChangeBandCompChangeBandCompHomOfEqIso`.
* `changeBandCompLeftUnitIso`, `changeBandCompRightUnitIso`: the unit comparisons.
* `changeBandCompAssocIso`: the associativity comparison.
* `changeBandOverCompIso`: the compatibility of the slice comparison with successive changes of
  band.

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Lemma 31.3 and Theorem 31.7.
* J. Giraud, *Cohomologie non abélienne*, Chapitre IV, §2.3.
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

@[simp]
lemma toChangeBandCompChangeBandCompHomOfEqIso_rfl :
    b.toChangeBandCompChangeBandCompHomOfEqIso φ ψ rfl =
      eqToIso (by rw [changeBandCompHomOfEq_rfl]) ≪≫ b.toChangeBandCompChangeBandCompHomIso φ ψ :=
  (rfl)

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

@[simp]
lemma changeBandCompAssocLeftRestrictionIso_hom :
    (b.changeBandCompAssocLeftRestrictionIso φ ψ χ).hom =
      (α_ _ _ _).inv ≫ (b.toChangeBandCompChangeBandCompHomIso (φ ≫ ψ) χ).hom ▷ _ ≫
        (α_ _ _ _).hom ≫ _ ◁ ((b.changeBandBanding (φ ≫ ψ)).toChangeBandCompChangeBandMapIso χ
          ((b.changeBandBanding φ).changeBandBanding ψ) (b.changeBandCompHom φ ψ)).hom ≫
        (α_ _ _ _).inv ≫ (b.toChangeBandCompChangeBandCompHomIso φ ψ).hom ▷ _ := by
  simp [changeBandCompAssocLeftRestrictionIso]

@[simp]
lemma changeBandCompAssocLeftRestrictionIso_inv :
    (b.changeBandCompAssocLeftRestrictionIso φ ψ χ).inv =
      (b.toChangeBandCompChangeBandCompHomIso φ ψ).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((b.changeBandBanding (φ ≫ ψ)).toChangeBandCompChangeBandMapIso χ
          ((b.changeBandBanding φ).changeBandBanding ψ) (b.changeBandCompHom φ ψ)).inv ≫
        (α_ _ _ _).inv ≫ (b.toChangeBandCompChangeBandCompHomIso (φ ≫ ψ) χ).inv ▷ _ ≫
        (α_ _ _ _).hom := by
  simp [changeBandCompAssocLeftRestrictionIso]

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

@[simp]
lemma changeBandCompAssocRightRestrictionIso_hom :
    (b.changeBandCompAssocRightRestrictionIso φ ψ χ).hom =
      (α_ _ _ _).inv ≫ (b.toChangeBandCompChangeBandCompHomOfEqIso φ (ψ ≫ χ)
          (Category.assoc φ ψ χ).symm).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((b.changeBandBanding φ).toChangeBandCompChangeBandCompHomIso ψ χ).hom ≫
        (α_ _ _ _).inv := by
  simp [changeBandCompAssocRightRestrictionIso]

@[simp]
lemma changeBandCompAssocRightRestrictionIso_inv :
    (b.changeBandCompAssocRightRestrictionIso φ ψ χ).inv =
      (α_ _ _ _).hom ≫
        _ ◁ ((b.changeBandBanding φ).toChangeBandCompChangeBandCompHomIso ψ χ).inv ≫
        (α_ _ _ _).inv ≫ (b.toChangeBandCompChangeBandCompHomOfEqIso φ (ψ ≫ χ)
          (Category.assoc φ ψ χ).symm).inv ▷ _ ≫ (α_ _ _ _).hom := by
  simp [changeBandCompAssocRightRestrictionIso]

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

section Over

variable (U : C) [(b.changeBand φ).IsStack J]
  [((b.changeBand (φ ≫ ψ)).over U).IsStack (J.over U)]

/-- The iterated comparison on the slice, through the changes of band along `φ|U` and `ψ|U`,
restricts along `toChangeBand` to the composite of the restrictions to the slice of
`toChangeBand φ` and `toChangeBand ψ`. -/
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

@[simp]
lemma changeBandOverCompLeftRestrictionIso_hom :
    (b.changeBandOverCompLeftRestrictionIso φ ψ U).hom =
      (α_ _ _ _).inv ≫
        ((b.over U).toChangeBandCompChangeBandCompHomOfEqIso
          ((J.overPullback AddCommGrpCat U).map φ) ((J.overPullback AddCommGrpCat U).map ψ)
          ((J.overPullback AddCommGrpCat U).map_comp φ ψ).symm).hom ▷ _ ≫
        (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv ≫
        _ ◁ ((((b.over U).changeBandBanding
          ((J.overPullback AddCommGrpCat U).map φ)).toChangeBandCompChangeBandMapIso
          ((J.overPullback AddCommGrpCat U).map ψ) ((b.changeBandBanding φ).over U)
          (b.changeBandOverEquivalence φ U).hom).hom ▷ _) ≫
        _ ◁ (α_ _ _ _).hom ≫
        _ ◁ (_ ◁ ((b.changeBandBanding φ).toChangeBandCompChangeBandOverEquivalenceHomIso
          ψ U).hom) ≫
        (α_ _ _ _).inv ≫ (b.toChangeBandCompChangeBandOverEquivalenceHomIso φ U).hom ▷ _ :=
  (rfl)

@[simp]
lemma changeBandOverCompLeftRestrictionIso_inv :
    (b.changeBandOverCompLeftRestrictionIso φ ψ U).inv =
      (b.toChangeBandCompChangeBandOverEquivalenceHomIso φ U).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (_ ◁ ((b.changeBandBanding φ).toChangeBandCompChangeBandOverEquivalenceHomIso
          ψ U).inv) ≫
        _ ◁ (α_ _ _ _).inv ≫
        _ ◁ ((((b.over U).changeBandBanding
          ((J.overPullback AddCommGrpCat U).map φ)).toChangeBandCompChangeBandMapIso
          ((J.overPullback AddCommGrpCat U).map ψ) ((b.changeBandBanding φ).over U)
          (b.changeBandOverEquivalence φ U).hom).inv ▷ _) ≫
        _ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        ((b.over U).toChangeBandCompChangeBandCompHomOfEqIso
          ((J.overPullback AddCommGrpCat U).map φ) ((J.overPullback AddCommGrpCat U).map ψ)
          ((J.overPullback AddCommGrpCat U).map_comp φ ψ).symm).inv ▷ _ ≫
        (α_ _ _ _).hom := by
  simp [changeBandOverCompLeftRestrictionIso]

/-- The slice comparison for `φ ≫ ψ` followed by the restriction to the slice of the comparison
`changeBandCompHom φ ψ` on the base restricts along `toChangeBand` to the composite of the
restrictions to the slice of `toChangeBand φ` and `toChangeBand ψ`. -/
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

@[simp]
lemma changeBandOverCompRightRestrictionIso_hom :
    (b.changeBandOverCompRightRestrictionIso φ ψ U).hom =
      (α_ _ _ _).inv ≫ (b.toChangeBandCompChangeBandOverEquivalenceHomIso (φ ≫ ψ) U).hom ▷ _ ≫
        ((Pseudofunctor.precomp Cat.{t, max (t + 1) u v}
          (Over.forget U).op.toPseudofunctor).mapComp _ _).inv ≫
        (Pseudofunctor.precomp Cat.{t, max (t + 1) u v} (Over.forget U).op.toPseudofunctor).map₂
          (b.toChangeBandCompChangeBandCompHomIso φ ψ).hom ≫
        ((Pseudofunctor.precomp Cat.{t, max (t + 1) u v}
          (Over.forget U).op.toPseudofunctor).mapComp _ _).hom :=
  (rfl)

@[simp]
lemma changeBandOverCompRightRestrictionIso_inv :
    (b.changeBandOverCompRightRestrictionIso φ ψ U).inv =
      ((Pseudofunctor.precomp Cat.{t, max (t + 1) u v}
          (Over.forget U).op.toPseudofunctor).mapComp _ _).inv ≫
        (Pseudofunctor.precomp Cat.{t, max (t + 1) u v} (Over.forget U).op.toPseudofunctor).map₂
          (b.toChangeBandCompChangeBandCompHomIso φ ψ).inv ≫
        ((Pseudofunctor.precomp Cat.{t, max (t + 1) u v}
          (Over.forget U).op.toPseudofunctor).mapComp _ _).hom ≫
        (b.toChangeBandCompChangeBandOverEquivalenceHomIso (φ ≫ ψ) U).inv ▷ _ ≫
        (α_ _ _ _).hom := by
  simp [changeBandOverCompRightRestrictionIso]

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
