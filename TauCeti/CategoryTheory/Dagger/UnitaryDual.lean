/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Standard
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Unitary dual functors

Let `C` be a dagger monoidal category with chosen right duals, that is, with a chosen evaluation
`Xᘁ ⊗ X ⟶ 𝟙_ C` and coevaluation `𝟙_ C ⟶ X ⊗ Xᘁ` for every object `X`. The right dual functor
of these choices is a *unitary dual functor* when it commutes with the dagger, `(fᘁ)† = (f†)ᘁ`,
and its canonical tensor comparisons `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` are unitary. This is a property of the
chosen right duals, `TauCeti.IsUnitaryDualFunctor`, and not further data. The canonical comparison
`(𝟙_ C)ᘁ ≅ 𝟙_ C` is then unitary as well.

The dagger of the pairing of `X` with `Xᘁ` is a pairing of `Xᘁ` with `X`, so `X` and `Xᘁᘁ` are two
right duals of `Xᘁ`. The comparison between them is a canonical isomorphism `φ_X : X ≅ Xᘁᘁ`. For
a unitary dual functor it is natural, monoidal and unitary. It is therefore a pivotal structure,
whose pivotal pairing of `Xᘁ` with `X` is the dagger of the chosen pairing of `X` with `Xᘁ`. In
terms of the chosen evaluations and coevaluations, its traces are
```text
leftTrace f = (ε_ X Xᘁ)† ≫ Xᘁ ◁ f ≫ ε_ X Xᘁ,
rightTrace f = η_ X Xᘁ ≫ f ▷ Xᘁ ≫ (η_ X Xᘁ)†.
```

Naturality of `φ` is the compatibility of mates with the dagger, and monoidality is the unitarity
of the comparisons. Unitarity needs no positivity: the Freyd–Yetter identity `φ_{Xᘁ} = (φ_X⁻¹)ᘁ`
computes the dagger of the coevaluation of `(Xᘁ, Xᘁᘁ)` as `Xᘁ ◁ φ_X⁻¹ ≫ ε_ X Xᘁ`, while the
definition of `φ_X` computes it as `Xᘁ ◁ φ_X† ≫ ε_ X Xᘁ`.

## Main declarations

* `TauCeti.IsDaggerDualFunctor`: taking mates commutes with the dagger;
* `TauCeti.IsUnitaryDualFunctor`: the tensor comparisons are moreover unitary, so that the chosen
  right duals form a unitary dual functor;
* `TauCeti.isUnitary_rightDualUnitIso_hom`: its unit comparison is unitary;
* `TauCeti.daggerPivotalIsoApp`: the canonical isomorphism `X ≅ Xᘁᘁ`, with the explicit formulas
  `TauCeti.daggerPivotalIsoApp_hom_eq_comp` and `TauCeti.daggerPivotalIsoApp_inv_eq_comp`;
* `TauCeti.rigidCategoryOfIsoDoubleRightDual_daggerPivotalIsoApp_evaluation` and
  `TauCeti.rigidCategoryOfIsoDoubleRightDual_daggerPivotalIsoApp_coevaluation`: the rigid structure
  it determines pairs `Xᘁ` with `X` through the daggers of the chosen evaluation and coevaluation;
* `TauCeti.daggerPivotalIso`: it is a natural isomorphism if taking mates commutes with the dagger;
* `TauCeti.daggerPivotalIso_hom_isMonoidal`: it is monoidal for a unitary dual functor, from
  `TauCeti.daggerPivotalIsoApp_unit_hom_of_isUnitary` and
  `TauCeti.daggerPivotalIsoApp_tensor_hom_of_isUnitary`, each of which needs only the unitarity of
  the comparison concerned;
* `TauCeti.isUnitary_daggerPivotalIsoApp_hom`: it is unitary for a unitary dual functor, with
  `TauCeti.dagger_daggerPivotalIsoApp_hom` identifying its dagger with its inverse;
* `TauCeti.pivotalCategoryOfUnitaryDual`: the induced pivotal structure, for any rigid structure
  with the chosen right duals, with `TauCeti.pivotalExactPairing_pivotalCategoryOfUnitaryDual`,
  `TauCeti.leftTrace_pivotalCategoryOfUnitaryDual` and
  `TauCeti.rightTrace_pivotalCategoryOfUnitaryDual`;
* `TauCeti.isStandard_iff_leftTrace_eq_rightTrace_pivotalCategoryOfUnitaryDual`: the chosen pairing
  of `X` is standard exactly when the two traces agree on the endomorphisms of `X`;
* `TauCeti.sphericalCategory_pivotalCategoryOfUnitaryDual_iff`: hence the induced pivotal structure
  is spherical exactly when every chosen pairing is standard.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*,
  Higher Structures 4 (2020), 22–56.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

variable (C) in
/-- Taking mates with respect to the chosen right duals commutes with the dagger: the right dual
functor `X ↦ Xᘁ`, `f ↦ fᘁ` preserves daggers. This is the first of the two conditions of
`TauCeti.IsUnitaryDualFunctor`, and does not imply the second. -/
class IsDaggerDualFunctor [RightRigidCategory C] : Prop where
  /-- Taking mates commutes with the dagger. -/
  dagger_rightAdjointMate : ∀ {X Y : C} (f : X ⟶ Y), dagger (fᘁ) = (dagger f)ᘁ

export IsDaggerDualFunctor (dagger_rightAdjointMate)

variable (C) in
/-- The chosen right duals of a dagger monoidal category form a *unitary dual functor*: taking
mates commutes with the dagger, and the canonical comparisons `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` determined by
the chosen evaluations and coevaluations are unitary. The unit comparison is then unitary too, by
`TauCeti.isUnitary_rightDualUnitIso_hom`. -/
class IsUnitaryDualFunctor [RightRigidCategory C] : Prop extends IsDaggerDualFunctor C where
  /-- The canonical tensor comparisons are unitary. -/
  isUnitary_rightDualTensorIso_hom : ∀ X Y : C, IsUnitary (rightDualTensorIso X Y).hom

export IsUnitaryDualFunctor (isUnitary_rightDualTensorIso_hom)

attribute [simp] dagger_rightAdjointMate isUnitary_rightDualTensorIso_hom

section Comparison

variable [RightRigidCategory C]

/-- If taking mates commutes with the dagger, then the mate of a unitary arrow is unitary. -/
theorem IsUnitary.rightAdjointMate [IsDaggerDualFunctor C] {X Y : C} {f : X ⟶ Y}
    (hf : IsUnitary f) : IsUnitary (fᘁ) := by
  rw [isUnitary_iff, dagger_rightAdjointMate, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
    hf.dagger_hom_id, hf.hom_dagger_id, rightAdjointMate_id, rightAdjointMate_id]
  exact ⟨rfl, rfl⟩

variable [DaggerMonoidalCategory C] [IsUnitaryDualFunctor C]

variable (C) in
/-- The unit comparison `(𝟙_ C)ᘁ ≅ 𝟙_ C` of a unitary dual functor is unitary. -/
@[simp]
theorem isUnitary_rightDualUnitIso_hom : IsUnitary (rightDualUnitIso C).hom := by
  -- `D` is the chosen right dual of the unit, which need not be Mathlib's `hasRightDualUnit`.
  let D : C := (RightRigidCategory.rightDual (𝟙_ C)).rightDual
  let e : D ≅ 𝟙_ C := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  rw [rightDualUnitIso_hom]
  -- Left unitality of the tensor comparison shows that `D ◁ e` is unitary.
  have hD : IsUnitary (D ◁ e.hom) := by
    have h := @rightDualTensorIso_leftUnitality C _ _ (𝟙_ C) (RightRigidCategory.rightDual _)
      (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual _)
    have ha := (isUnitary_leftUnitor (𝟙_ C)).rightAdjointMate.comp
      (isUnitary_rightDualTensorIso_hom (𝟙_ C) (𝟙_ C))
    have h' := (congrArg (dagger _ ≫ ·) (h.trans (Category.assoc _ _ _).symm)).trans
      (ha.dagger_hom_id_assoc _)
    exact h' ▸ ha.dagger.comp (isUnitary_rightUnitor_inv D)
  -- Tensoring with `D ≅ 𝟙_ C` is faithful, so it detects unitary arrows.
  have : (tensorLeft D).Faithful :=
    Functor.Faithful.of_iso ((tensoringLeft C).mapIso e ≪≫ leftUnitorNatIso C).symm
  exact ((tensorLeft D).isUnitary_map_iff e.hom).mp hD

variable (C) in
/-- The dagger of the unit comparison of a unitary dual functor is its inverse. -/
@[simp]
theorem dagger_rightDualUnitIso_hom : dagger (rightDualUnitIso C).hom = (rightDualUnitIso C).inv :=
  (rightDualUnitIso C).dagger_hom_eq_inv_of_isUnitary (isUnitary_rightDualUnitIso_hom C)

variable (C) in
/-- The dagger of the inverse unit comparison of a unitary dual functor is the comparison. -/
@[simp]
theorem dagger_rightDualUnitIso_inv :
    dagger (rightDualUnitIso C).inv = (rightDualUnitIso C).hom := by
  rw [← dagger_rightDualUnitIso_hom, dagger_dagger]

omit [DaggerMonoidalCategory C] in
/-- The dagger of a tensor comparison of a unitary dual functor is its inverse. -/
@[simp]
theorem dagger_rightDualTensorIso_hom (X Y : C) :
    dagger (rightDualTensorIso X Y).hom = (rightDualTensorIso X Y).inv :=
  (rightDualTensorIso X Y).dagger_hom_eq_inv_of_isUnitary (isUnitary_rightDualTensorIso_hom X Y)

omit [DaggerMonoidalCategory C] in
/-- The dagger of an inverse tensor comparison of a unitary dual functor is the comparison. -/
@[simp]
theorem dagger_rightDualTensorIso_inv (X Y : C) :
    dagger (rightDualTensorIso X Y).inv = (rightDualTensorIso X Y).hom := by
  rw [← dagger_rightDualTensorIso_hom, dagger_dagger]

end Comparison

section Component

variable [DaggerMonoidalCategory C] (X : C) [HasRightDual X] [HasRightDual (Xᘁ : C)]

/-- The canonical isomorphism `X ≅ Xᘁᘁ` in a dagger monoidal category, for an object `X` with
chosen right duals of `X` and of `Xᘁ`: the comparison between the right duals `X` and `Xᘁᘁ` of
`Xᘁ`, where `Xᘁ` is paired with `X` through the dagger of the chosen pairing of `X` with `Xᘁ`. -/
noncomputable def daggerPivotalIsoApp : X ≅ ((Xᘁ : C)ᘁ : C) :=
  rightDualIso (HasRightDual.exact (X := X)).dagger (HasRightDual.exact (X := (Xᘁ : C)))

/-- The canonical isomorphism `X ≅ Xᘁᘁ` is the comparison between two right duals of `Xᘁ`. -/
theorem daggerPivotalIsoApp_def :
    daggerPivotalIsoApp X =
      rightDualIso (HasRightDual.exact (X := X)).dagger (HasRightDual.exact (X := (Xᘁ : C))) :=
  (rfl)

/-- The canonical isomorphism `X ≅ Xᘁᘁ` is a mate of the identity of `Xᘁ`. -/
theorem daggerPivotalIsoApp_hom :
    (daggerPivotalIsoApp X).hom =
      rightMate HasRightDual.exact (HasRightDual.exact (X := X)).dagger (𝟙 (Xᘁ : C)) :=
  rightDualIso_hom _ _

/-- The inverse `Xᘁᘁ ⟶ X` of the canonical isomorphism is the mate of the identity of `Xᘁ` taken in
the other direction. -/
theorem daggerPivotalIsoApp_inv :
    (daggerPivotalIsoApp X).inv =
      rightMate (HasRightDual.exact (X := X)).dagger HasRightDual.exact (𝟙 (Xᘁ : C)) :=
  rightDualIso_inv _ _

/-- The canonical isomorphism `X ≅ Xᘁᘁ`, written out: create `Xᘁ` and `Xᘁᘁ` with the coevaluation,
then contract `X` with `Xᘁ` through the dagger of the coevaluation of `X`. -/
theorem daggerPivotalIsoApp_hom_eq_comp :
    (daggerPivotalIsoApp X).hom =
      (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (α_ X Xᘁ ((Xᘁ : C)ᘁ : C)).inv ≫
        dagger (η_ X Xᘁ) ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ _).hom := by
  simp [daggerPivotalIsoApp, rightDualIso, rightAdjointMate]

/-- The inverse `Xᘁᘁ ⟶ X` of the canonical isomorphism, written out: create `Xᘁ` and `X` with the
dagger of the evaluation of `X`, then contract `Xᘁᘁ` with `Xᘁ` through the evaluation. -/
theorem daggerPivotalIsoApp_inv_eq_comp :
    (daggerPivotalIsoApp X).inv =
      (ρ_ _).inv ≫ ((Xᘁ : C)ᘁ : C) ◁ dagger (ε_ X Xᘁ) ≫ (α_ ((Xᘁ : C)ᘁ : C) Xᘁ X).inv ≫
        ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom := by
  simp [daggerPivotalIsoApp, rightDualIso, rightAdjointMate]

/-- Through the canonical isomorphism `X ≅ Xᘁᘁ`, the evaluation of `(Xᘁ, Xᘁᘁ)` is the dagger of the
coevaluation of `(X, Xᘁ)`. -/
@[reassoc (attr := simp)]
theorem daggerPivotalIsoApp_hom_whiskerRight_evaluation :
    (daggerPivotalIsoApp X).hom ▷ Xᘁ ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) = dagger (η_ X Xᘁ) := by
  rw [daggerPivotalIsoApp, rightDualIso_hom_whiskerRight_evaluation, dagger_evaluation]

/-- Through the canonical isomorphism `X ≅ Xᘁᘁ`, the coevaluation of `(Xᘁ, Xᘁᘁ)` is the dagger of
the evaluation of `(X, Xᘁ)`. -/
@[reassoc (attr := simp)]
theorem dagger_evaluation_comp_whiskerLeft_daggerPivotalIsoApp_hom :
    dagger (ε_ X Xᘁ) ≫ Xᘁ ◁ (daggerPivotalIsoApp X).hom = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  rw [daggerPivotalIsoApp, ← dagger_coevaluation, coevaluation_comp_whiskerLeft_rightDualIso_hom]

/-- Through the inverse of the canonical isomorphism `X ≅ Xᘁᘁ`, the dagger of the coevaluation of
`(X, Xᘁ)` is the evaluation of `(Xᘁ, Xᘁᘁ)`. -/
@[reassoc (attr := simp)]
theorem daggerPivotalIsoApp_inv_whiskerRight_dagger_coevaluation :
    (daggerPivotalIsoApp X).inv ▷ Xᘁ ≫ dagger (η_ X Xᘁ) = ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  rw [← daggerPivotalIsoApp_hom_whiskerRight_evaluation, inv_hom_whiskerRight_assoc]

/-- Through the inverse of the canonical isomorphism `X ≅ Xᘁᘁ`, the coevaluation of `(Xᘁ, Xᘁᘁ)` is
the dagger of the evaluation of `(X, Xᘁ)`. -/
@[reassoc (attr := simp)]
theorem coevaluation_comp_whiskerLeft_daggerPivotalIsoApp_inv :
    η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ Xᘁ ◁ (daggerPivotalIsoApp X).inv = dagger (ε_ X Xᘁ) := by
  rw [← dagger_evaluation_comp_whiskerLeft_daggerPivotalIsoApp_hom, Category.assoc,
    whiskerLeft_hom_inv, Category.comp_id]

end Component

section Pivotal

variable [DaggerMonoidalCategory C] [RightRigidCategory C]

/-- In the rigid structure that the canonical isomorphisms `X ≅ Xᘁᘁ` put on a right rigid dagger
monoidal category, the evaluation of the left dual `Xᘁ` of `X` is the dagger of the coevaluation of
`(X, Xᘁ)`. -/
theorem rigidCategoryOfIsoDoubleRightDual_daggerPivotalIsoApp_evaluation (X : C) :
    letI := rigidCategoryOfIsoDoubleRightDual (C := C) fun Y => daggerPivotalIsoApp Y
    ε_ (ᘁX) X = dagger (η_ X Xᘁ) :=
  (rigidCategoryOfIsoDoubleRightDual_evaluation _ X).trans
    (daggerPivotalIsoApp_hom_whiskerRight_evaluation X)

/-- In the rigid structure that the canonical isomorphisms `X ≅ Xᘁᘁ` put on a right rigid dagger
monoidal category, the coevaluation of the left dual `Xᘁ` of `X` is the dagger of the evaluation of
`(X, Xᘁ)`. -/
theorem rigidCategoryOfIsoDoubleRightDual_daggerPivotalIsoApp_coevaluation (X : C) :
    letI := rigidCategoryOfIsoDoubleRightDual (C := C) fun Y => daggerPivotalIsoApp Y
    η_ (ᘁX) X = dagger (ε_ X Xᘁ) :=
  (rigidCategoryOfIsoDoubleRightDual_coevaluation _ X).trans
    (coevaluation_comp_whiskerLeft_daggerPivotalIsoApp_inv X)

/-- If taking mates commutes with the dagger, then the canonical isomorphism `X ≅ Xᘁᘁ` is
natural. -/
@[reassoc]
theorem daggerPivotalIsoApp_hom_naturality [IsDaggerDualFunctor C] {X Y : C} (f : X ⟶ Y) :
    f ≫ (daggerPivotalIsoApp Y).hom = (daggerPivotalIsoApp X).hom ≫ fᘁᘁ := by
  let pX : ExactPairing X Xᘁ := HasRightDual.exact
  let pY : ExactPairing Y Yᘁ := HasRightDual.exact
  have h : rightMate pY.dagger pX.dagger (fᘁ) = f := by
    have := rightMate_dagger_rightMate pX pY (dagger f)
    rwa [← rightAdjointMate_eq_rightMate, dagger_rightAdjointMate, dagger_dagger] at this
  have key := rightDualIso_hom_comp_rightMate pY.dagger HasRightDual.exact pX.dagger
    HasRightDual.exact (fᘁ)
  rw [h] at key
  rw [rightAdjointMate_eq_rightMate (fᘁ)]
  exact key.symm

/-- If taking mates commutes with the dagger, then the inverse of the canonical isomorphism
`X ≅ Xᘁᘁ` is natural. -/
@[reassoc]
theorem daggerPivotalIsoApp_inv_naturality [IsDaggerDualFunctor C] {X Y : C} (f : X ⟶ Y) :
    fᘁᘁ ≫ (daggerPivotalIsoApp Y).inv = (daggerPivotalIsoApp X).inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, daggerPivotalIsoApp_hom_naturality, Iso.inv_hom_id_assoc]

/-- If the unit comparison `(𝟙_ C)ᘁ ≅ 𝟙_ C` is unitary, then the canonical isomorphism
`𝟙_ C ≅ (𝟙_ C)ᘁᘁ` is the unit comparison of the double right dual functor. The duals are those
chosen by the rigid structure; they are explicit because instance search would pick
`hasRightDualUnit` for `𝟙_ C`. -/
theorem daggerPivotalIsoApp_unit_hom_of_isUnitary (he : IsUnitary (rightDualUnitIso C).hom) :
    (@daggerPivotalIsoApp C _ _ _ _ (𝟙_ C) (RightRigidCategory.rightDual _)
      (RightRigidCategory.rightDual _)).hom = ε (doubleRightDualFunctor C) := by
  -- `P` is the chosen pairing of the unit, and `e` its comparison with the self-pairing.
  let P := (RightRigidCategory.rightDual (𝟙_ C)).exact
  let e := rightDualIso P exactPairingUnit
  have h : rightMate P.dagger exactPairingUnit e.hom = 𝟙 (𝟙_ C) := by
    have := rightMate_rightDualIso_hom_eq_id_of_isUnitary P exactPairingUnit
      (rightDualUnitIso_hom C ▸ he)
    rwa [dagger_exactPairingUnit] at this
  have key := rightDualIso_hom_comp_rightMate P.dagger HasRightDual.exact exactPairingUnit P e.hom
  rw [h, Category.id_comp] at key
  rw [doubleRightDualFunctor_ε, rightDualIso_inv, ← rightDualIso_hom]
  exact key.symm

/-- If the tensor comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` is unitary, then the canonical isomorphism
`X ⊗ Y ≅ (X ⊗ Y)ᘁᘁ` is the tensor product of those of `X` and `Y`, followed by the tensor
comparison of the double right dual functor. -/
theorem daggerPivotalIsoApp_tensor_hom_of_isUnitary (X Y : C)
    (ht : IsUnitary (rightDualTensorIso X Y).hom) :
    (daggerPivotalIsoApp (X ⊗ Y)).hom =
      ((daggerPivotalIsoApp X).hom ⊗ₘ (daggerPivotalIsoApp Y).hom) ≫
        μ (doubleRightDualFunctor C) X Y := by
  let pX : ExactPairing X Xᘁ := HasRightDual.exact
  let pY : ExactPairing Y Yᘁ := HasRightDual.exact
  let pXY : ExactPairing (X ⊗ Y) (X ⊗ Y)ᘁ := HasRightDual.exact
  -- `q` pairs `Yᘁ ⊗ Xᘁ` with `X ⊗ Y` through the daggers, `r` with `Xᘁᘁ ⊗ Yᘁᘁ` through the
  -- chosen pairings, and `p` with the chosen dual of `Yᘁ ⊗ Xᘁ`.
  let q := @tensor C _ _ Yᘁ Xᘁ Y X pY.dagger pX.dagger
  let r : ExactPairing (Yᘁ ⊗ Xᘁ : C) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) := tensor
  let p : ExactPairing (Yᘁ ⊗ Xᘁ : C) ((Yᘁ ⊗ Xᘁ : C)ᘁ) := HasRightDual.exact
  have h : rightMate pXY.dagger q (rightDualTensorIso X Y).hom = 𝟙 (X ⊗ Y) := by
    have := rightMate_rightDualIso_hom_eq_id_of_isUnitary pXY
      (tensor : ExactPairing (X ⊗ Y) (Yᘁ ⊗ Xᘁ)) ht
    rwa [dagger_tensor pX pY] at this
  have key := rightDualIso_hom_comp_rightMate pXY.dagger HasRightDual.exact q p
    (rightDualTensorIso X Y).hom
  rw [h, Category.id_comp, ← rightDualIso_trans q r p, rightDualIso_tensor, Iso.trans_hom,
    tensorIso_hom, Category.assoc] at key
  refine key.symm.trans (_ ≫= ?_)
  have hr : (rightDualTensorIso Yᘁ Xᘁ).inv = (rightDualIso r p).hom :=
    (rightDualIso_inv p r).trans (rightDualIso_hom r p).symm
  rw [doubleRightDualFunctor_μ, rightAdjointMate_eq_rightMate, hr]

variable (C) in
/-- The canonical natural isomorphism from the identity functor to the double right dual functor,
when taking mates commutes with the dagger. -/
noncomputable def daggerPivotalIso [IsDaggerDualFunctor C] : 𝟭 C ≅ doubleRightDualFunctor C :=
  NatIso.ofComponents (fun X => daggerPivotalIsoApp X) daggerPivotalIsoApp_hom_naturality

/-- The components of `TauCeti.daggerPivotalIso`. -/
@[simp]
theorem daggerPivotalIso_app [IsDaggerDualFunctor C] (X : C) :
    (daggerPivotalIso C).app X = daggerPivotalIsoApp X :=
  (rfl)

/-- The components of the forward transformation of `TauCeti.daggerPivotalIso`. -/
@[simp]
theorem daggerPivotalIso_hom_app [IsDaggerDualFunctor C] (X : C) :
    (daggerPivotalIso C).hom.app X = (daggerPivotalIsoApp X).hom :=
  (rfl)

/-- The components of the inverse transformation of `TauCeti.daggerPivotalIso`. -/
@[simp]
theorem daggerPivotalIso_inv_app [IsDaggerDualFunctor C] (X : C) :
    (daggerPivotalIso C).inv.app X = (daggerPivotalIsoApp X).inv :=
  (rfl)

/-- For a unitary dual functor, the canonical isomorphism from the identity functor to the double
right dual functor is monoidal. -/
instance daggerPivotalIso_hom_isMonoidal [IsUnitaryDualFunctor C] :
    NatTrans.IsMonoidal (daggerPivotalIso C).hom where
  -- The unit and tensor comparisons of `𝟭 C` are identities by definition.
  unit := (Category.id_comp _).trans
    (daggerPivotalIsoApp_unit_hom_of_isUnitary (isUnitary_rightDualUnitIso_hom C))
  tensor X Y := (Category.id_comp _).trans
    (daggerPivotalIsoApp_tensor_hom_of_isUnitary X Y (isUnitary_rightDualTensorIso_hom X Y))

end Pivotal

section Induced

variable [DaggerMonoidalCategory C] [RigidCategory C] [IsUnitaryDualFunctor C]

variable (C) in
/-- The pivotal structure induced by a unitary dual functor. It depends only on the right duals of
the rigid structure. The left duals given by the daggers of the chosen evaluations and coevaluations
are those of `TauCeti.rigidCategoryOfIsoDoubleRightDual` for `TauCeti.daggerPivotalIsoApp`. Not an
instance: it would compete with any other pivotal structure on `C`. -/
@[instance_reducible]
noncomputable def pivotalCategoryOfUnitaryDual : PivotalCategory C where
  pivotalIso := daggerPivotalIso C

attribute [local instance] pivotalCategoryOfUnitaryDual

/-- The components of the pivotal structure induced by a unitary dual functor are the canonical
isomorphisms `X ≅ Xᘁᘁ`. -/
@[simp]
theorem pivotalIsoApp_pivotalCategoryOfUnitaryDual (X : C) :
    pivotalIsoApp X = daggerPivotalIsoApp X := by
  ext
  rw [← pivotalIso_hom_app]
  exact daggerPivotalIso_hom_app X

/-- The pivotal pairing of `Xᘁ` with `X` induced by a unitary dual functor is the dagger of the
chosen pairing of `X` with `Xᘁ`. -/
@[simp]
theorem pivotalExactPairing_pivotalCategoryOfUnitaryDual (X : C) :
    pivotalExactPairing X = (HasRightDual.exact (X := X)).dagger := by
  refine ext_of_evaluation_eq _ _ ?_
  rw [pivotalExactPairing_evaluation, pivotalIsoApp_pivotalCategoryOfUnitaryDual, dagger_evaluation,
    daggerPivotalIsoApp_hom_whiskerRight_evaluation]

/-- The left trace of a unitary dual functor closes an endomorphism of `X` with the evaluation of
`(X, Xᘁ)` and its dagger. -/
theorem leftTrace_pivotalCategoryOfUnitaryDual {X : C} (f : X ⟶ X) :
    leftTrace f = dagger (ε_ X Xᘁ) ≫ Xᘁ ◁ f ≫ ε_ X Xᘁ := by
  rw [leftTrace_def, pivotalExactPairing_pivotalCategoryOfUnitaryDual, dagger_coevaluation]

/-- The right trace of a unitary dual functor closes an endomorphism of `X` with the coevaluation
of `(X, Xᘁ)` and its dagger. -/
theorem rightTrace_pivotalCategoryOfUnitaryDual {X : C} (f : X ⟶ X) :
    rightTrace f = η_ X Xᘁ ≫ f ▷ Xᘁ ≫ dagger (η_ X Xᘁ) := by
  rw [rightTrace_def, pivotalExactPairing_pivotalCategoryOfUnitaryDual, dagger_evaluation]

/-- The left dimension of a unitary dual functor is the closed loop of the evaluation. -/
theorem leftDim_pivotalCategoryOfUnitaryDual (X : C) :
    leftDim X = dagger (ε_ X Xᘁ) ≫ ε_ X Xᘁ := by
  rw [← leftTrace_id, leftTrace_pivotalCategoryOfUnitaryDual, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The right dimension of a unitary dual functor is the closed loop of the coevaluation. -/
theorem rightDim_pivotalCategoryOfUnitaryDual (X : C) :
    rightDim X = η_ X Xᘁ ≫ dagger (η_ X Xᘁ) := by
  rw [← rightTrace_id, rightTrace_pivotalCategoryOfUnitaryDual, id_whiskerRight, Category.id_comp]

/-- The left trace of a unitary dual functor commutes with the dagger. -/
@[simp, grind =]
theorem dagger_leftTrace_pivotalCategoryOfUnitaryDual {X : C} (f : X ⟶ X) :
    dagger (leftTrace f) = leftTrace (dagger f) := by
  simp [leftTrace_pivotalCategoryOfUnitaryDual]

/-- The right trace of a unitary dual functor commutes with the dagger. -/
@[simp, grind =]
theorem dagger_rightTrace_pivotalCategoryOfUnitaryDual {X : C} (f : X ⟶ X) :
    dagger (rightTrace f) = rightTrace (dagger f) := by
  simp [rightTrace_pivotalCategoryOfUnitaryDual]

/-- The left dimensions of a unitary dual functor are self-adjoint. -/
@[simp, grind =]
theorem dagger_leftDim_pivotalCategoryOfUnitaryDual (X : C) :
    dagger (leftDim X) = leftDim X := by
  rw [← leftTrace_id, dagger_leftTrace_pivotalCategoryOfUnitaryDual, dagger_id]

/-- The right dimensions of a unitary dual functor are self-adjoint. -/
@[simp, grind =]
theorem dagger_rightDim_pivotalCategoryOfUnitaryDual (X : C) :
    dagger (rightDim X) = rightDim X := by
  rw [← rightTrace_id, dagger_rightTrace_pivotalCategoryOfUnitaryDual, dagger_id]

/-- The chosen pairing of `X` with `Xᘁ` is a standard solution of the conjugate equations exactly
when the left and right traces of the unitary dual functor agree on the endomorphisms of `X`. -/
theorem isStandard_iff_leftTrace_eq_rightTrace_pivotalCategoryOfUnitaryDual (X : C) :
    (HasRightDual.exact (X := X)).IsStandard ↔ ∀ f : X ⟶ X, leftTrace f = rightTrace f := by
  simp only [isStandard_iff, leftTrace_pivotalCategoryOfUnitaryDual,
    rightTrace_pivotalCategoryOfUnitaryDual, eq_comm]

/-- The pivotal structure induced by a unitary dual functor is spherical exactly when every chosen
pairing of `X` with `Xᘁ` is a standard solution of the conjugate equations. -/
theorem sphericalCategory_pivotalCategoryOfUnitaryDual_iff :
    SphericalCategory C ↔ ∀ X : C, (HasRightDual.exact (X := X)).IsStandard := by
  simp only [isStandard_iff_leftTrace_eq_rightTrace_pivotalCategoryOfUnitaryDual]
  exact ⟨fun h _ f ↦ h.leftTrace_eq_rightTrace f, fun h ↦ ⟨fun f ↦ h _ f⟩⟩

end Induced

section Unitary

variable [DaggerMonoidalCategory C] [RightRigidCategory C] [IsUnitaryDualFunctor C]

/-- For a unitary dual functor, the canonical isomorphism `X ≅ Xᘁᘁ` is unitary. -/
@[simp]
theorem isUnitary_daggerPivotalIsoApp_hom (X : C) : IsUnitary (daggerPivotalIsoApp X).hom := by
  rw [Iso.isUnitary_hom_iff]
  -- Both sides, evaluated against `Xᘁ`, are the dagger of the coevaluation of `(Xᘁ, Xᘁᘁ)`.
  refine leftDualHom_ext (Y := (Xᘁ : C)) ?_
  have h₁ : (Xᘁ : C) ◁ dagger (daggerPivotalIsoApp X).hom ≫ ε_ X Xᘁ =
      dagger (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) := by
    rw [← dagger_evaluation_comp_whiskerLeft_daggerPivotalIsoApp_hom, dagger_comp, dagger_dagger,
      dagger_whiskerLeft]
  -- The Freyd–Yetter identity for the canonical isomorphisms. The final `exact` only identifies
  -- the objects `(doubleRightDualFunctor C).obj Y` and `Yᘁᘁ`, as `doubleRightDualFunctor_obj` does.
  have h₂ : (daggerPivotalIsoApp (Xᘁ : C)).hom = ((daggerPivotalIsoApp X).inv)ᘁ := by
    have h := (daggerPivotalIso C).hom_app_rightDual_of_doubleRightDual X
    rw [daggerPivotalIso_hom_app, daggerPivotalIso_inv_app] at h
    exact h
  rw [h₁, ← daggerPivotalIsoApp_hom_whiskerRight_evaluation, h₂, rightAdjointMate_comp_evaluation]

/-- For a unitary dual functor, the dagger of the canonical isomorphism `X ≅ Xᘁᘁ` is its inverse. -/
@[simp]
theorem dagger_daggerPivotalIsoApp_hom (X : C) :
    dagger (daggerPivotalIsoApp X).hom = (daggerPivotalIsoApp X).inv :=
  (daggerPivotalIsoApp X).dagger_hom_eq_inv_of_isUnitary (isUnitary_daggerPivotalIsoApp_hom X)

/-- For a unitary dual functor, the dagger of the inverse of the canonical isomorphism `X ≅ Xᘁᘁ` is
the isomorphism. -/
@[simp]
theorem dagger_daggerPivotalIsoApp_inv (X : C) :
    dagger (daggerPivotalIsoApp X).inv = (daggerPivotalIsoApp X).hom := by
  rw [← dagger_daggerPivotalIsoApp_hom, dagger_dagger]

end Unitary

end TauCeti
