/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.RetractArgument
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Recognition of cofibrantly generated model categories

The small object argument and the retract argument give a recognition theorem for model
categories. If two classes `I` and `J` admit the small object argument, then their lifting
closures form the two weak factorization systems of a model category provided their compatibility
with a class `W` satisfying two out of three meets the hypotheses of Hovey's recognition theorem.

The two directions of the retract argument are stated separately as
`CategoryTheory.MorphismProperty.inf_rlp_le_rlp_of_inf_llp_le_llp` and
`CategoryTheory.MorphismProperty.inf_llp_le_llp_of_inf_rlp_le_rlp`. The main result is
`HomotopicalAlgebra.exists_modelCategory_of_generators`.

## References

* M. Hovey, *Model categories*, Mathematical Surveys and Monographs 63, American Mathematical
  Society, 1999, Theorem 2.1.19.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

universe w v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- The first retract argument in the recognition theorem for cofibrantly generated model
categories: the left-lifting formulation of the key hypothesis implies the right-lifting one. -/
lemma inf_rlp_le_rlp_of_inf_llp_le_llp
    (W I J : MorphismProperty C) [W.HasTwoOutOfThreeProperty]
    [HasSmallObjectArgument.{w} I]
    (hI : I.rlp ≤ W ⊓ J.rlp) (h : W ⊓ I.rlp.llp ≤ J.rlp.llp) :
    W ⊓ J.rlp ≤ I.rlp := by
  intro X Y p hp
  let h' := factorizationData I.rlp.llp I.rlp p
  have hpW : W h'.p := (hI _ h'.hp).1
  have hipW : W (h'.i ≫ h'.p) := by rw [h'.fac]; exact hp.1
  have hiW : W h'.i := W.of_postcomp _ _ hpW hipW
  have hiJ : J.rlp.llp h'.i := h _ ⟨hiW, h'.hi⟩
  have := hiJ _ hp.2
  simpa using of_retract (RetractArrow.ofRightLiftingProperty h'.fac) h'.hp

/-- The second retract argument in the recognition theorem for cofibrantly generated model
categories: the right-lifting formulation of the key hypothesis implies the left-lifting one. -/
lemma inf_llp_le_llp_of_inf_rlp_le_rlp
    (W I J : MorphismProperty C) [W.HasTwoOutOfThreeProperty]
    [HasSmallObjectArgument.{w} J]
    (hJ : J.rlp.llp ≤ W ⊓ I.rlp.llp) (h : W ⊓ J.rlp ≤ I.rlp) :
    W ⊓ I.rlp.llp ≤ J.rlp.llp := by
  intro A B i hi
  let h' := factorizationData J.rlp.llp J.rlp i
  have hjW : W h'.i := (hJ _ h'.hi).1
  have hipW : W (h'.i ≫ h'.p) := by rw [h'.fac]; exact hi.1
  have hpW : W h'.p := W.of_precomp _ _ hjW hipW
  have hpI : I.rlp h'.p := h _ ⟨hpW, h'.hp⟩
  have := hi.2 _ hpI
  simpa using of_retract (RetractArrow.ofLeftLiftingProperty h'.fac) h'.hi

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- Hovey's recognition theorem for cofibrantly generated model categories. -/
theorem exists_modelCategory_of_generators [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C) [W.HasTwoOutOfThreeProperty]
    [HasSmallObjectArgument.{w} I] [HasSmallObjectArgument.{w} J]
    (hJ : J.rlp.llp ≤ W ⊓ I.rlp.llp) (hI : I.rlp ≤ W ⊓ J.rlp)
    (h : W ⊓ I.rlp.llp ≤ J.rlp.llp ∨ W ⊓ J.rlp ≤ I.rlp) :
    ∃ M : ModelCategory C,
      @weakEquivalences _ _ M.categoryWithWeakEquivalences = W ∧
        @cofibrations _ _ M.categoryWithCofibrations = I.rlp.llp ∧
        @fibrations _ _ M.categoryWithFibrations = J.rlp ∧
        @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences =
          J.rlp.llp := by
  have h₁ : W ⊓ I.rlp.llp ≤ J.rlp.llp :=
    h.elim id (inf_llp_le_llp_of_inf_rlp_le_rlp W I J hJ)
  have h₂ : W ⊓ J.rlp ≤ I.rlp :=
    h.elim (inf_rlp_le_rlp_of_inf_llp_le_llp W I J hI) id
  have hWI : W ⊓ I.rlp.llp = J.rlp.llp := le_antisymm h₁ hJ
  have hWJ : W ⊓ J.rlp = I.rlp := le_antisymm h₂ hI
  let _ : IsWeakFactorizationSystem I.rlp.llp I.rlp :=
    .mk' _ _ fun _ _ hi hp ↦ hi _ hp
  let _ : IsWeakFactorizationSystem J.rlp.llp J.rlp :=
    .mk' _ _ fun _ _ hi hp ↦ hi _ hp
  let _ : CategoryWithWeakEquivalences C := ⟨W⟩
  let _ : CategoryWithCofibrations C := ⟨I.rlp.llp⟩
  let _ : CategoryWithFibrations C := ⟨J.rlp⟩
  let _ : (weakEquivalences C).HasTwoOutOfThreeProperty :=
    inferInstanceAs W.HasTwoOutOfThreeProperty
  let _ : IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := by
    change IsWeakFactorizationSystem I.rlp.llp (J.rlp ⊓ W)
    rw [inf_comm, hWJ]
    infer_instance
  let _ : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) := by
    change IsWeakFactorizationSystem (I.rlp.llp ⊓ W) J.rlp
    rw [inf_comm, hWI]
    infer_instance
  let M : ModelCategory C := ModelCategory.mk' C
  refine ⟨M, rfl, rfl, rfl, ?_⟩
  change I.rlp.llp ⊓ W = J.rlp.llp
  exact (inf_comm _ _).trans hWI

end HomotopicalAlgebra
