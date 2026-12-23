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

Moving an endomorphism `f` around the closure of a standard solution replaces it by another
endomorphism `t`, the same for both directions of travel
(`CategoryTheory.ExactPairing.IsStandard.exists_forall_coevaluation_comp_whiskerRight_eq`).

In a dagger monoidal category, the daggers of the coevaluation and evaluation of an exact pairing
of `X` with `Y` are the evaluation and coevaluation of an exact pairing of `Y` with `X`
(`CategoryTheory.ExactPairing.dagger`).

Standardness is invariant under unitary transport: if the
comparison `rightDualIso P Q` between the right duals of two exact pairings `P` and `Q` of `X`
is unitary and `P` is standard, then so is `Q`.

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

/-- Closing `f` with the coevaluation of `Q` is closing it with the coevaluation of `P`, weighted by
`T ≫ dagger T` for the comparison `T = rightDualIso P Q` of right duals. -/
theorem coevaluation_comp_whiskerRight_comp_dagger_eq_rightDualIso (P : ExactPairing X Y)
    (Q : ExactPairing X Y') (f : X ⟶ X) :
    η_ X Y' ≫ f ▷ Y' ≫ dagger (η_ X Y') = η_ X Y ≫ f ▷ Y ≫
      X ◁ ((rightDualIso P Q).hom ≫ dagger (rightDualIso P Q).hom) ≫ dagger (η_ X Y) := by
  rw [← coevaluation_comp_whiskerLeft_rightDualIso_hom P Q]
  simp only [dagger_comp, dagger_whiskerLeft, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]

/-- Closing `f` with the evaluation of `Q` is closing it with the evaluation of `P`, weighted by
`dagger T⁻¹ ≫ T⁻¹` for the comparison `T = rightDualIso P Q` of right duals. -/
theorem dagger_evaluation_comp_whiskerLeft_comp_evaluation_eq_rightDualIso (P : ExactPairing X Y)
    (Q : ExactPairing X Y') (f : X ⟶ X) :
    dagger (ε_ X Y') ≫ Y' ◁ f ≫ ε_ X Y' = dagger (ε_ X Y) ≫ Y ◁ f ≫
      (dagger (rightDualIso P Q).inv ≫ (rightDualIso P Q).inv) ▷ X ≫ ε_ X Y := by
  rw [← rightDualIso_inv_whiskerRight_evaluation P Q]
  simp only [dagger_comp, dagger_whiskerRight, Category.assoc, comp_whiskerRight,
    whisker_exchange_assoc]

/-- Moving an endomorphism `f` around the closure of a standard solution, first through the
coevaluation and then through its dagger, turns it into some endomorphism `t` on the other side.
Moving `f` around the closure formed with the evaluation, in the opposite direction, gives the
same `t`. -/
theorem IsStandard.exists_forall_coevaluation_comp_whiskerRight_eq {P : ExactPairing X Y}
    (hP : P.IsStandard) (f : X ⟶ X) : ∃ t : X ⟶ X,
      (∀ g : X ⟶ X, η_ X Y ≫ (f ≫ g) ▷ Y ≫ dagger (η_ X Y) =
        η_ X Y ≫ (g ≫ t) ▷ Y ≫ dagger (η_ X Y)) ∧
      ∀ g : X ⟶ X, η_ X Y ≫ (g ≫ f) ▷ Y ≫ dagger (η_ X Y) =
        η_ X Y ≫ (t ≫ g) ▷ Y ≫ dagger (η_ X Y) := by
  -- `h` is the endomorphism of `X` whose mate is the dagger of the mate of `f`; `t` is its dagger.
  obtain ⟨h, hh⟩ : ∃ h : X ⟶ X, rightMate P P h = dagger (rightMate P P f) :=
    ⟨leftMate P P (dagger (rightMate P P f)), rightMate_leftMate P P _⟩
  have hη : X ◁ rightMate P P f ≫ dagger (η_ X Y) = dagger h ▷ Y ≫ dagger (η_ X Y) := by
    simpa [hh] using congrArg dagger (coevaluation_comp_rightMate P P h)
  have hε : dagger (ε_ X Y) ≫ rightMate P P f ▷ X = dagger (ε_ X Y) ≫ Y ◁ dagger h := by
    simpa [hh] using congrArg dagger (rightMate_comp_evaluation P P h)
  refine ⟨dagger h, fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [comp_whiskerRight, Category.assoc, ← coevaluation_comp_rightMate_assoc P P f,
      whisker_exchange_assoc, hη, comp_whiskerRight, Category.assoc]
  · rw [P.isStandard_iff.1 hP, P.isStandard_iff.1 hP, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, ← rightMate_comp_evaluation P P f, whisker_exchange_assoc, reassoc_of% hε,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Standardness transports along a unitary comparison of right duals: if `P` is standard and
the canonical isomorphism `rightDualIso P Q` from the right dual of `P` to that of `Q` is
unitary, then `Q` is standard. -/
theorem IsStandard.of_isUnitary_rightDualIso_hom {P : ExactPairing X Y} (hP : P.IsStandard)
    (Q : ExactPairing X Y') (hT : IsUnitary (rightDualIso P Q).hom) : Q.IsStandard := by
  intro f
  rw [coevaluation_comp_whiskerRight_comp_dagger_eq_rightDualIso P Q,
    dagger_evaluation_comp_whiskerLeft_comp_evaluation_eq_rightDualIso P Q, hT.hom_dagger_id,
    ← (rightDualIso P Q).dagger_hom_eq_inv_of_isUnitary hT, dagger_dagger, hT.hom_dagger_id,
    MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.id_comp, hP f]

end Transport

variable [Preadditive C] [MonoidalPreadditive C]

/-- For an object with scalar endomorphisms it suffices to compare the two closed loops. -/
theorem isStandard_iff_of_surjective (P : ExactPairing X Y) {R : Type*} [CommSemiring R]
    [Linear R C] [MonoidalLinear R C] (hX : Function.Surjective (algebraMap R (End X))) :
    P.IsStandard ↔ η_ X Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ ε_ X Y := by
  refine ⟨fun h ↦ h.coevaluation_comp_dagger, fun h f ↦ ?_⟩
  obtain ⟨c, rfl⟩ := End.exists_smul_id_eq_of_surjective hX f
  simp [h]

end CategoryTheory.ExactPairing
