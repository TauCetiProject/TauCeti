/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Basic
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

In a dagger monoidal category, standardness is invariant under unitary transport: if the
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

section Transport

variable [DaggerMonoidalCategory C] {Y' : C}

/-- Standardness transports along a unitary comparison of right duals: if `P` is standard and
the canonical isomorphism `rightDualIso P Q` from the right dual of `P` to that of `Q` is
unitary, then `Q` is standard. -/
theorem IsStandard.of_isUnitary_rightDualIso_hom {P : ExactPairing X Y} (hP : P.IsStandard)
    (Q : ExactPairing X Y') (hT : IsUnitary (rightDualIso P Q).hom) : Q.IsStandard := by
  -- The evaluation of `Q` is that of `P` after the dagger of the comparison.
  have hε : dagger (rightDualIso P Q).hom ▷ X ≫ ε_ X Y = ε_ X Y' := by
    rw [← rightDualIso_hom_whiskerRight_evaluation P Q, ← comp_whiskerRight_assoc,
      hT.dagger_hom_id, id_whiskerRight, Category.id_comp]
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

variable [Preadditive C] [MonoidalPreadditive C]

/-- For an object with scalar endomorphisms it suffices to compare the two closed loops. -/
theorem isStandard_iff_of_surjective (P : ExactPairing X Y) {R : Type*} [CommSemiring R]
    [Linear R C] [MonoidalLinear R C] (hX : Function.Surjective (algebraMap R (End X))) :
    P.IsStandard ↔ η_ X Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ ε_ X Y := by
  refine ⟨fun h ↦ h.coevaluation_comp_dagger, fun h f ↦ ?_⟩
  obtain ⟨c, rfl⟩ := End.exists_smul_id_eq_of_surjective hX f
  simp [h]

end CategoryTheory.ExactPairing
