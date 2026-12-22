/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Standard
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace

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

* `CategoryTheory.ExactPairing.rightMate_dagger`: with respect to the dagger pairings, the mate of
  `(hᘁ)†` is `h†`;
* `TauCeti.IsUnitaryDualFunctor`: the chosen right duals form a unitary dual functor;
* `TauCeti.isUnitary_rightDualUnitIso_hom`: its unit comparison is unitary;
* `TauCeti.daggerPivotalIsoApp`: the canonical isomorphism `X ≅ Xᘁᘁ`, with the explicit formula
  `TauCeti.daggerPivotalIsoApp_hom_eq_comp`;
* `TauCeti.daggerPivotalIso` and `TauCeti.daggerPivotalIso_hom_isMonoidal`: it is a monoidal
  natural isomorphism;
* `TauCeti.isUnitary_daggerPivotalIsoApp_hom`: it is unitary;
* `TauCeti.rigidCategoryOfDagger`: the rigid structure whose left duals are the right duals, paired
  through the daggers of the chosen evaluations and coevaluations;
* `TauCeti.pivotalCategoryOfUnitaryDual`: the induced pivotal structure, with
  `TauCeti.pivotalExactPairing_eq_dagger`, `TauCeti.leftTrace_eq_dagger_evaluation` and
  `TauCeti.rightTrace_eq_dagger_coevaluation`;
* `TauCeti.isStandard_iff_leftTrace_eq_rightTrace`: the chosen pairing of `X` is standard exactly
  when the two traces agree on the endomorphisms of `X`.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*,
  Higher Structures 4 (2020), 22–56.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

namespace CategoryTheory.ExactPairing

open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C]

/-- With respect to the dagger pairings, the mate of the dagger of the mate of `h` is the dagger
of `h`. -/
theorem rightMate_dagger {X X' Y Y' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (h : Y ⟶ X) :
    rightMate pY.dagger pX.dagger (dagger (rightMate pY pX h)) = dagger h := by
  refine @rightHom_ext C _ _ Y' Y X pY.dagger _ _ ?_
  rw [rightMate_comp_evaluation, dagger_evaluation, dagger_evaluation, ← dagger_whiskerLeft,
    ← TauCeti.dagger_comp, coevaluation_comp_rightMate, TauCeti.dagger_comp, dagger_whiskerRight]

/-- If the comparison between two right duals of `X` is unitary, then its mate with respect to the
dagger pairings is the identity. -/
theorem rightMate_dagger_rightDualIso_hom {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) (h : IsUnitary (rightDualIso p₁ p₂).hom) :
    rightMate p₁.dagger p₂.dagger (rightDualIso p₁ p₂).hom = 𝟙 X := by
  have h' : (rightDualIso p₁ p₂).hom = dagger (rightMate p₁ p₂ (𝟙 X)) := by
    rw [← rightDualIso_inv, ← (rightDualIso p₁ p₂).dagger_hom_eq_inv_of_isUnitary h,
      dagger_dagger]
  rw [h', rightMate_dagger, dagger_id]

omit [DaggerCategory C] [DaggerMonoidalCategory C] in
/-- Two exact pairings of `X` with `Y` with the same evaluation are equal. -/
theorem ext_evaluation {X Y : C} {P Q : ExactPairing X Y}
    (h : @evaluation C _ _ X Y P = @evaluation C _ _ X Y Q) : P = Q := by
  have hid : (rightDualIso P Q).hom = 𝟙 Y := @rightHom_ext C _ _ X Y Y Q _ _ (by
    rw [rightDualIso_hom_whiskerRight_evaluation, h, id_whiskerRight, Category.id_comp])
  have hη : @coevaluation C _ _ X Y P = @coevaluation C _ _ X Y Q := by
    rw [← coevaluation_comp_whiskerLeft_rightDualIso_hom P Q, hid, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  cases P
  cases Q
  congr

/-- The dagger of the self-pairing of the unit is the self-pairing of the unit. -/
@[simp]
theorem dagger_exactPairingUnit :
    (exactPairingUnit : ExactPairing (𝟙_ C) (𝟙_ C)).dagger = exactPairingUnit := by
  refine ext_evaluation ?_
  rw [dagger_evaluation, TauCeti.ExactPairing.unit_coevaluation,
    TauCeti.ExactPairing.unit_evaluation, dagger_rightUnitor_inv]

/-- The dagger of a tensor product pairing is the tensor product, in the reverse order, of the
dagger pairings. -/
theorem dagger_tensor {X X' Y Y' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y') :
    (tensor : ExactPairing (X ⊗ Y) (Y' ⊗ X')).dagger =
      @tensor C _ _ Y' X' Y X pY.dagger pX.dagger := by
  refine ext_evaluation ?_
  rw [dagger_evaluation, tensor_coevaluation_eq_comp,
    @tensor_evaluation_eq_comp C _ _ Y' X' Y X pY.dagger pX.dagger, dagger_evaluation,
    dagger_evaluation]
  simp only [TauCeti.dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_associator_hom,
    dagger_associator_inv, dagger_rightUnitor_inv]
  monoidal

end CategoryTheory.ExactPairing

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

variable (C) in
/-- The chosen right duals of a dagger monoidal category form a *unitary dual functor*: taking
mates commutes with the dagger, and the canonical comparisons `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` determined by
the chosen evaluations and coevaluations are unitary. The unit comparison is then unitary too, by
`TauCeti.isUnitary_rightDualUnitIso_hom`. -/
class IsUnitaryDualFunctor [RightRigidCategory C] : Prop where
  /-- Taking mates commutes with the dagger. -/
  dagger_rightAdjointMate : ∀ {X Y : C} (f : X ⟶ Y), dagger (fᘁ) = (dagger f)ᘁ
  /-- The canonical tensor comparisons are unitary. -/
  isUnitary_rightDualTensorIso_hom : ∀ X Y : C, IsUnitary (rightDualTensorIso X Y).hom

export IsUnitaryDualFunctor (dagger_rightAdjointMate isUnitary_rightDualTensorIso_hom)

attribute [simp] dagger_rightAdjointMate isUnitary_rightDualTensorIso_hom

section Comparison

variable [RightRigidCategory C] [IsUnitaryDualFunctor C]

/-- For a unitary dual functor, the mate of a unitary arrow is unitary. -/
theorem IsUnitary.rightAdjointMate {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) :
    IsUnitary (fᘁ) := by
  rw [isUnitary_iff, dagger_rightAdjointMate, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
    hf.dagger_hom_id, hf.hom_dagger_id, rightAdjointMate_id, rightAdjointMate_id]
  exact ⟨rfl, rfl⟩

variable [DaggerMonoidalCategory C]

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
  -- Cancel the invertible object `D` against `e`.
  have he : e.hom ≫ dagger e.hom = 𝟙 D := by
    have h₁ : D ◁ (e.hom ≫ dagger e.hom) = 𝟙 (D ⊗ D) := by
      rw [MonoidalCategory.whiskerLeft_comp, ← dagger_whiskerLeft, hD.hom_dagger_id]
    have h₂ := whisker_exchange e.hom (e.hom ≫ dagger e.hom)
    rw [h₁, Category.id_comp, eq_comm, ← cancel_epi (e.inv ▷ D), ← comp_whiskerRight_assoc,
      e.inv_hom_id, id_whiskerRight, Category.id_comp, ← comp_whiskerRight, e.inv_hom_id,
      id_whiskerRight] at h₂
    rw [← cancel_epi (λ_ D).hom, ← cancel_mono (λ_ D).inv]
    simpa using h₂
  exact e.isUnitary_hom_iff.mpr ((cancel_epi e.hom).mp (he.trans e.hom_inv_id.symm))

end Comparison

section Pivotal

variable [DaggerMonoidalCategory C] [RightRigidCategory C]

/-- The canonical isomorphism `X ≅ Xᘁᘁ` of a dagger monoidal category with chosen right duals: the
comparison between the right duals `X` and `Xᘁᘁ` of `Xᘁ`, where `Xᘁ` is paired with `X` through the
dagger of the chosen pairing of `X` with `Xᘁ`. -/
noncomputable def daggerPivotalIsoApp (X : C) : X ≅ ((Xᘁ : C)ᘁ : C) :=
  rightDualIso (HasRightDual.exact (X := X)).dagger (HasRightDual.exact (X := (Xᘁ : C)))

/-- The canonical isomorphism `X ≅ Xᘁᘁ` is a mate of the identity of `Xᘁ`. -/
theorem daggerPivotalIsoApp_hom (X : C) :
    (daggerPivotalIsoApp X).hom =
      rightMate HasRightDual.exact (HasRightDual.exact (X := X)).dagger (𝟙 (Xᘁ : C)) :=
  rightDualIso_hom _ _

/-- The canonical isomorphism `X ≅ Xᘁᘁ`, written out: create `Xᘁ` and `Xᘁᘁ` with the coevaluation,
then contract `X` with `Xᘁ` through the dagger of the coevaluation of `X`. -/
theorem daggerPivotalIsoApp_hom_eq_comp (X : C) :
    (daggerPivotalIsoApp X).hom =
      (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (α_ X Xᘁ ((Xᘁ : C)ᘁ : C)).inv ≫
        dagger (η_ X Xᘁ) ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ _).hom := by
  simp [daggerPivotalIsoApp, rightDualIso, rightAdjointMate]

/-- Through the canonical isomorphism `X ≅ Xᘁᘁ`, the evaluation of `(Xᘁ, Xᘁᘁ)` is the dagger of the
coevaluation of `(X, Xᘁ)`. -/
@[reassoc]
theorem daggerPivotalIsoApp_hom_whiskerRight_evaluation (X : C) :
    (daggerPivotalIsoApp X).hom ▷ Xᘁ ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) = dagger (η_ X Xᘁ) := by
  rw [daggerPivotalIsoApp, rightDualIso_hom_whiskerRight_evaluation, dagger_evaluation]

/-- Through the canonical isomorphism `X ≅ Xᘁᘁ`, the coevaluation of `(Xᘁ, Xᘁᘁ)` is the dagger of
the evaluation of `(X, Xᘁ)`. -/
@[reassoc]
theorem dagger_evaluation_comp_whiskerLeft_daggerPivotalIsoApp_hom (X : C) :
    dagger (ε_ X Xᘁ) ≫ Xᘁ ◁ (daggerPivotalIsoApp X).hom = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  rw [daggerPivotalIsoApp, ← dagger_coevaluation, coevaluation_comp_whiskerLeft_rightDualIso_hom]

variable (C) in
/-- The rigid structure on a dagger monoidal category with chosen right duals in which the left
dual of `X` is `Xᘁ`, paired with `X` through the daggers of the chosen evaluation and
coevaluation. Not an instance: it would compete with any given left duals. -/
@[expose, instance_reducible]
def rigidCategoryOfDagger : RigidCategory C where
  toRightRigidCategory := ‹_›
  leftDual X :=
    { leftDual := Xᘁ
      exact := (HasRightDual.exact (X := X)).dagger }

/-- The evaluation of the left dual of `X` in `TauCeti.rigidCategoryOfDagger` is the dagger of the
coevaluation of `(X, Xᘁ)`. -/
theorem rigidCategoryOfDagger_evaluation (X : C) :
    letI := rigidCategoryOfDagger C
    ε_ (ᘁX) X = dagger (η_ X Xᘁ) :=
  dagger_evaluation _

/-- The coevaluation of the left dual of `X` in `TauCeti.rigidCategoryOfDagger` is the dagger of
the evaluation of `(X, Xᘁ)`. -/
theorem rigidCategoryOfDagger_coevaluation (X : C) :
    letI := rigidCategoryOfDagger C
    η_ (ᘁX) X = dagger (ε_ X Xᘁ) :=
  dagger_coevaluation _

variable [IsUnitaryDualFunctor C]

/-- For a unitary dual functor, the canonical isomorphism `X ≅ Xᘁᘁ` is natural. -/
@[reassoc]
theorem daggerPivotalIsoApp_hom_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (daggerPivotalIsoApp Y).hom = (daggerPivotalIsoApp X).hom ≫ fᘁᘁ := by
  have h : rightMate (HasRightDual.exact (X := Y)).dagger (HasRightDual.exact (X := X)).dagger
      (fᘁ) = f := by
    have := rightMate_dagger (HasRightDual.exact (X := X)) (HasRightDual.exact (X := Y))
      (dagger f)
    rwa [← rightAdjointMate_eq_rightMate, dagger_rightAdjointMate, dagger_dagger] at this
  rw [daggerPivotalIsoApp_hom, daggerPivotalIsoApp_hom, rightAdjointMate_eq_rightMate (fᘁ),
    ← comp_rightMate, Category.comp_id]
  nth_rw 1 [← h]
  rw [← comp_rightMate, Category.id_comp]

/-- For a unitary dual functor, the canonical isomorphism `𝟙_ C ≅ (𝟙_ C)ᘁᘁ` is the unit comparison
of the double right dual functor. -/
theorem daggerPivotalIsoApp_unit_hom :
    (daggerPivotalIsoApp (𝟙_ C)).hom = ε (doubleRightDualFunctor C) := by
  -- `P` is the chosen pairing of the unit, and `e` its comparison with the self-pairing.
  let P := (RightRigidCategory.rightDual (𝟙_ C)).exact
  let e := rightDualIso P exactPairingUnit
  have h : rightMate P.dagger exactPairingUnit e.hom = 𝟙 (𝟙_ C) := by
    have := rightMate_dagger_rightDualIso_hom P exactPairingUnit
      (rightDualUnitIso_hom C ▸ isUnitary_rightDualUnitIso_hom C)
    rwa [dagger_exactPairingUnit] at this
  rw [doubleRightDualFunctor_ε, rightDualIso_inv, ← comp_rightMate, Category.comp_id]
  refine (daggerPivotalIsoApp_hom (𝟙_ C)).trans ?_
  refine (Category.id_comp _).symm.trans ((congrArg (· ≫ _) h.symm).trans ?_)
  exact (comp_rightMate _ P.dagger exactPairingUnit (𝟙 _) e.hom).symm.trans
    (congrArg (rightMate _ _) (Category.id_comp _))

/-- For a unitary dual functor, the canonical isomorphism `X ≅ Xᘁᘁ` is compatible with tensor
products. -/
theorem daggerPivotalIsoApp_tensor_hom (X Y : C) :
    (daggerPivotalIsoApp (X ⊗ Y)).hom =
      ((daggerPivotalIsoApp X).hom ⊗ₘ (daggerPivotalIsoApp Y).hom) ≫
        μ (doubleRightDualFunctor C) X Y := by
  let pX : ExactPairing X Xᘁ := HasRightDual.exact
  let pY : ExactPairing Y Yᘁ := HasRightDual.exact
  let pXY : ExactPairing (X ⊗ Y) (X ⊗ Y)ᘁ := HasRightDual.exact
  let t : (X ⊗ Y)ᘁ ≅ (Yᘁ ⊗ Xᘁ : C) := rightDualTensorIso X Y
  have h : rightMate pXY.dagger (@tensor C _ _ Yᘁ Xᘁ Y X pY.dagger pX.dagger) t.hom =
      𝟙 (X ⊗ Y) := by
    have := rightMate_dagger_rightDualIso_hom pXY (tensor : ExactPairing (X ⊗ Y) (Yᘁ ⊗ Xᘁ))
      (isUnitary_rightDualTensorIso_hom X Y)
    rwa [dagger_tensor pX pY] at this
  -- The right side is a composite of mates, namely the mate of `t`.
  have key : ((daggerPivotalIsoApp X).hom ⊗ₘ (daggerPivotalIsoApp Y).hom) ≫
      (rightDualTensorIso Yᘁ Xᘁ).inv ≫ (t.hom)ᘁ =
        rightMate HasRightDual.exact (@tensor C _ _ Yᘁ Xᘁ Y X pY.dagger pX.dagger) t.hom := by
    rw [daggerPivotalIsoApp_hom, daggerPivotalIsoApp_hom, ← rightMate_tensorHom,
      rightDualTensorIso, rightDualIso_inv, rightAdjointMate_eq_rightMate, ← comp_rightMate,
      ← comp_rightMate, id_tensorHom_id, Category.comp_id, Category.comp_id]
  refine Eq.trans ?_ (key.symm.trans (_ ≫= (doubleRightDualFunctor_μ C X Y).symm))
  rw [daggerPivotalIsoApp_hom, ← Category.id_comp t.hom,
    comp_rightMate _ pXY.dagger _ (𝟙 _) t.hom, h, Category.id_comp]

variable (C) in
/-- The canonical natural isomorphism from the identity functor to the double right dual functor
of a unitary dual functor. -/
noncomputable def daggerPivotalIso : 𝟭 C ≅ doubleRightDualFunctor C :=
  NatIso.ofComponents daggerPivotalIsoApp daggerPivotalIsoApp_hom_naturality

/-- The components of `TauCeti.daggerPivotalIso`. -/
@[simp]
theorem daggerPivotalIso_app (X : C) : (daggerPivotalIso C).app X = daggerPivotalIsoApp X :=
  (rfl)

/-- The canonical isomorphism from the identity functor to the double right dual functor is
monoidal. -/
instance daggerPivotalIso_hom_isMonoidal : NatTrans.IsMonoidal (daggerPivotalIso C).hom where
  unit := (Category.id_comp _).trans daggerPivotalIsoApp_unit_hom
  tensor X Y := (Category.id_comp _).trans (daggerPivotalIsoApp_tensor_hom X Y)

end Pivotal

section Induced

variable [DaggerMonoidalCategory C] [RigidCategory C] [IsUnitaryDualFunctor C]

variable (C) in
/-- The pivotal structure induced by a unitary dual functor. It depends only on the right duals of
the rigid structure; the left duals given by the daggers of the chosen evaluations and
coevaluations are those of `TauCeti.rigidCategoryOfDagger`. Not an instance: it would compete with
any other pivotal structure on `C`. -/
@[instance_reducible]
noncomputable def pivotalCategoryOfUnitaryDual : PivotalCategory C where
  pivotalIso := daggerPivotalIso C

attribute [local instance] pivotalCategoryOfUnitaryDual

/-- The components of the pivotal structure induced by a unitary dual functor are the canonical
isomorphisms `X ≅ Xᘁᘁ`. -/
theorem pivotalIsoApp_eq_daggerPivotalIsoApp (X : C) : pivotalIsoApp X = daggerPivotalIsoApp X :=
  Iso.ext (pivotalIso_hom_app X).symm

/-- The pivotal pairing of `Xᘁ` with `X` induced by a unitary dual functor is the dagger of the
chosen pairing of `X` with `Xᘁ`. -/
theorem pivotalExactPairing_eq_dagger (X : C) :
    pivotalExactPairing X = (HasRightDual.exact (X := X)).dagger := by
  refine ext_evaluation ?_
  rw [pivotalExactPairing_evaluation, pivotalIsoApp_eq_daggerPivotalIsoApp, dagger_evaluation,
    daggerPivotalIsoApp_hom_whiskerRight_evaluation]

/-- The left trace of a unitary dual functor closes an endomorphism of `X` with the evaluation of
`(X, Xᘁ)` and its dagger. -/
theorem leftTrace_eq_dagger_evaluation {X : C} (f : X ⟶ X) :
    leftTrace f = dagger (ε_ X Xᘁ) ≫ Xᘁ ◁ f ≫ ε_ X Xᘁ := by
  rw [leftTrace_def, pivotalExactPairing_eq_dagger, dagger_coevaluation]

/-- The right trace of a unitary dual functor closes an endomorphism of `X` with the coevaluation
of `(X, Xᘁ)` and its dagger. -/
theorem rightTrace_eq_dagger_coevaluation {X : C} (f : X ⟶ X) :
    rightTrace f = η_ X Xᘁ ≫ f ▷ Xᘁ ≫ dagger (η_ X Xᘁ) := by
  rw [rightTrace_def, pivotalExactPairing_eq_dagger, dagger_evaluation]

/-- The left dimension of a unitary dual functor is the closed loop of the evaluation. -/
theorem leftDim_eq_dagger_evaluation (X : C) : leftDim X = dagger (ε_ X Xᘁ) ≫ ε_ X Xᘁ := by
  rw [← leftTrace_id, leftTrace_eq_dagger_evaluation, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The right dimension of a unitary dual functor is the closed loop of the coevaluation. -/
theorem rightDim_eq_dagger_coevaluation (X : C) : rightDim X = η_ X Xᘁ ≫ dagger (η_ X Xᘁ) := by
  rw [← rightTrace_id, rightTrace_eq_dagger_coevaluation, id_whiskerRight, Category.id_comp]

/-- The left trace of a unitary dual functor commutes with the dagger. -/
theorem dagger_leftTrace {X : C} (f : X ⟶ X) : dagger (leftTrace f) = leftTrace (dagger f) := by
  simp [leftTrace_eq_dagger_evaluation]

/-- The right trace of a unitary dual functor commutes with the dagger. -/
theorem dagger_rightTrace {X : C} (f : X ⟶ X) :
    dagger (rightTrace f) = rightTrace (dagger f) := by
  simp [rightTrace_eq_dagger_coevaluation]

/-- The chosen pairing of `X` with `Xᘁ` is a standard solution of the conjugate equations exactly
when the left and right traces of the unitary dual functor agree on the endomorphisms of `X`. -/
theorem isStandard_iff_leftTrace_eq_rightTrace (X : C) :
    (HasRightDual.exact (X := X)).IsStandard ↔ ∀ f : X ⟶ X, leftTrace f = rightTrace f := by
  simp only [isStandard_iff, leftTrace_eq_dagger_evaluation, rightTrace_eq_dagger_coevaluation,
    eq_comm]

end Induced

section Unitary

variable [DaggerMonoidalCategory C] [RightRigidCategory C] [IsUnitaryDualFunctor C]

/-- For a unitary dual functor, the canonical isomorphism `X ≅ Xᘁᘁ` is unitary. -/
@[simp]
theorem isUnitary_daggerPivotalIsoApp_hom (X : C) : IsUnitary (daggerPivotalIsoApp X).hom := by
  let := rigidCategoryOfDagger C
  let := pivotalCategoryOfUnitaryDual C
  rw [Iso.isUnitary_hom_iff]
  -- Both sides, evaluated against `Xᘁ`, are the dagger of the coevaluation of `(Xᘁ, Xᘁᘁ)`.
  refine leftDualHom_ext (Y := (Xᘁ : C)) ?_
  have h₁ : (Xᘁ : C) ◁ dagger (daggerPivotalIsoApp X).hom ≫ ε_ X Xᘁ =
      dagger (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) := by
    rw [← dagger_evaluation_comp_whiskerLeft_daggerPivotalIsoApp_hom, dagger_comp, dagger_dagger,
      dagger_whiskerLeft]
  have h₂ : (daggerPivotalIsoApp (Xᘁ : C)).hom = ((daggerPivotalIsoApp X).inv)ᘁ :=
    by simpa only [pivotalIsoApp_eq_daggerPivotalIsoApp] using pivotalIsoApp_rightDual X
  rw [h₁, ← daggerPivotalIsoApp_hom_whiskerRight_evaluation, h₂, rightAdjointMate_comp_evaluation]

end Unitary

end TauCeti
