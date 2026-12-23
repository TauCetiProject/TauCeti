/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
public import TauCeti.CategoryTheory.Monoidal.Rigid.Rescale
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Standard solutions of the conjugate equations in dagger categories

For an exact pairing of objects `X` and `Y`, the two conjugate cups are its coevaluation
and the dagger of its evaluation. The pairing is standard if closing any endomorphism
of `X` with these two cups gives the same endomorphism of the tensor unit.

When `X` has scalar endomorphisms, it suffices to compare the two closures of its identity.

In a dagger monoidal category, the daggers of the coevaluation and evaluation of an exact pairing
of `X` with `Y` are the evaluation and coevaluation of an exact pairing of `Y` with `X`
(`CategoryTheory.ExactPairing.dagger`).

Standardness is invariant under unitary transport: if the
comparison `rightDualIso P Q` between the right duals of two exact pairings `P` and `Q` of `X`
is unitary and `P` is standard, then so is `Q`.

Mates and tensor products are compatible with the dagger of exact pairings: the mate of `(hᘁ)†`
with respect to the dagger pairings is `h†` (`CategoryTheory.ExactPairing.rightMate_dagger`), and
the dagger of a tensor product pairing is the reversed tensor product of the daggers
(`CategoryTheory.ExactPairing.dagger_tensor`). In a dagger monoidal category with chosen right
duals, the dagger pairings make each `Xᘁ` a left dual of `X`, which gives a rigid structure
(`TauCeti.rigidCategoryOfDagger`).

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, §3.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*, §2.2.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C] {X Y : C}

/-- Standardness of a solution of the conjugate equations, expressed by equality of its
two induced forms on endomorphisms of the left object. -/
def IsStandard (_P : ExactPairing X Y) : Prop :=
  ∀ f : X ⟶ X, η_ X Y ≫ f ▷ Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ Y ◁ f ≫ ε_ X Y

/-- The endomorphism test for standardness, with both traces valued in the endomorphisms
of the unit. -/
theorem isStandard_iff (P : ExactPairing X Y) :
    P.IsStandard ↔ ∀ f : X ⟶ X,
      η_ X Y ≫ f ▷ Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ Y ◁ f ≫ ε_ X Y := Iff.rfl

/-- The two closed loops of a standard solution agree. -/
theorem IsStandard.coevaluation_comp_dagger {P : ExactPairing X Y} (h : P.IsStandard) :
    η_ X Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ ε_ X Y := by
  simpa using h (𝟙 X)

section DaggerPairing

variable [DaggerMonoidalCategory C]

/-- The dagger of an exact pairing of `X` with `Y` is the exact pairing of `Y` with `X` whose
coevaluation is the dagger of the evaluation and whose evaluation is the dagger of the
coevaluation; its zigzag identities are the daggers of those of the original pairing. For a
solution `(R, S)` of the conjugate equations for `X` it is the solution `(S, R)` for the
conjugate object.

Not an instance: it would compete with any given pairing of `Y` with `X`. -/
@[instance_reducible]
protected def dagger (P : ExactPairing X Y) : ExactPairing Y X where
  coevaluation' := dagger (ε_ X Y)
  evaluation' := dagger (η_ X Y)
  coevaluation_evaluation' := by
    simpa only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_associator_hom,
      dagger_leftUnitor_hom, dagger_rightUnitor_inv, Category.assoc] using
      congrArg dagger (ExactPairing.evaluation_coevaluation X Y)
  evaluation_coevaluation' := by
    simpa only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_associator_inv,
      dagger_leftUnitor_inv, dagger_rightUnitor_hom, Category.assoc] using
      congrArg dagger (ExactPairing.coevaluation_evaluation X Y)

/-- The coevaluation of the dagger pairing is the dagger of the evaluation. -/
@[simp] theorem dagger_coevaluation (P : ExactPairing X Y) :
    @coevaluation C _ _ Y X P.dagger = dagger (ε_ X Y) := (rfl)

/-- The evaluation of the dagger pairing is the dagger of the coevaluation. -/
@[simp] theorem dagger_evaluation (P : ExactPairing X Y) :
    @evaluation C _ _ Y X P.dagger = dagger (η_ X Y) := (rfl)

end DaggerPairing

section Transport

variable [DaggerMonoidalCategory C] {Y' : C}

/-- Standardness transports along a unitary comparison of right duals: if `P` is standard and
the canonical isomorphism `rightDualIso P Q` from the right dual of `P` to that of `Q` is
unitary, then `Q` is standard. -/
theorem IsStandard.of_isUnitary_rightDualIso_hom {P : ExactPairing X Y} (hP : P.IsStandard)
    (Q : ExactPairing X Y') (hT : IsUnitary (rightDualIso P Q).hom) : Q.IsStandard := by
  -- The evaluation of `Q` is that of `P` after the dagger of the comparison.
  have hε : dagger (rightDualIso P Q).hom ▷ X ≫ ε_ X Y = ε_ X Y' := by
    rw [(rightDualIso P Q).dagger_hom_eq_inv_of_isUnitary hT,
      rightDualIso_inv_whiskerRight_evaluation P Q]
  intro f
  rw [← coevaluation_comp_whiskerLeft_rightDualIso_hom P Q, ← hε]
  generalize (rightDualIso P Q).hom = T at hT ⊢
  calc
    _ = η_ X Y ≫ f ▷ Y ≫ X ◁ (T ≫ dagger T) ≫ dagger (η_ X Y) := by
      simp only [dagger_comp, dagger_whiskerLeft, Category.assoc,
        MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
    _ = dagger (ε_ X Y) ≫ Y ◁ f ≫ (T ≫ dagger T) ▷ X ≫ ε_ X Y := by
      rw [hT.hom_dagger_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
        Category.id_comp, hP f]
    _ = _ := by
      simp only [dagger_comp, dagger_whiskerRight, dagger_dagger, Category.assoc,
        comp_whiskerRight, whisker_exchange_assoc]

end Transport

section DaggerMate

variable [DaggerMonoidalCategory C]

/-- With respect to the dagger pairings, the mate of the dagger of the mate of `h` is the dagger
of `h`. -/
@[simp]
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

/-- The dagger of the self-pairing of the unit is the self-pairing of the unit. -/
@[simp]
theorem dagger_exactPairingUnit :
    (exactPairingUnit : ExactPairing (𝟙_ C) (𝟙_ C)).dagger = exactPairingUnit := by
  refine ext_of_evaluation_eq _ _ ?_
  rw [dagger_evaluation, TauCeti.ExactPairing.unit_coevaluation,
    TauCeti.ExactPairing.unit_evaluation, dagger_rightUnitor_inv]

/-- The dagger of a tensor product pairing is the tensor product, in the reverse order, of the
dagger pairings. -/
@[simp]
theorem dagger_tensor {X X' Y Y' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y') :
    (tensor : ExactPairing (X ⊗ Y) (Y' ⊗ X')).dagger =
      @tensor C _ _ Y' X' Y X pY.dagger pX.dagger := by
  refine ext_of_evaluation_eq _ _ ?_
  rw [dagger_evaluation, tensor_coevaluation_eq_comp,
    @tensor_evaluation_eq_comp C _ _ Y' X' Y X pY.dagger pX.dagger, dagger_evaluation,
    dagger_evaluation]
  simp only [TauCeti.dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_associator_hom,
    dagger_associator_inv, dagger_rightUnitor_inv]
  monoidal

end DaggerMate

variable [Preadditive C] [MonoidalPreadditive C]

/-- For an object with scalar endomorphisms it suffices to compare the two closed loops. -/
theorem isStandard_iff_of_surjective (P : ExactPairing X Y) {R : Type*} [CommSemiring R]
    [Linear R C] [MonoidalLinear R C] (hX : Function.Surjective (algebraMap R (End X))) :
    P.IsStandard ↔ η_ X Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ ε_ X Y := by
  refine ⟨fun h ↦ h.coevaluation_comp_dagger, fun h f ↦ ?_⟩
  obtain ⟨c, rfl⟩ := End.exists_smul_id_eq_of_surjective hX f
  simp [h]

end CategoryTheory.ExactPairing

namespace TauCeti

open CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C] [RightRigidCategory C]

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

end TauCeti
