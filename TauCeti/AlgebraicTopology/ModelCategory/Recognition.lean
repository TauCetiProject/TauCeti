/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.RetractArgument
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Recognition of cofibrantly generated model categories

Let `W` be a class of morphisms with the two out of three property, and let `I` and `J` be classes
of morphisms such that every morphism factors as a morphism in `I.rlp.llp` followed by one in
`I.rlp`, and similarly for `J`. This holds when `I` and `J` admit the small object argument. Under
the compatibility conditions of Hovey's recognition theorem, there is a model structure with weak
equivalences `W`, cofibrations `I.rlp.llp` and trivial cofibrations `J.rlp.llp`. Conversely, these
conditions hold in every such model structure.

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

universe v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- The first retract argument in the recognition theorem for cofibrantly generated model
categories: if the morphisms of `W` in `I.rlp.llp` belong to `J.rlp.llp`, then the morphisms of `W`
in `J.rlp` belong to `I.rlp`. -/
lemma inf_rlp_le_rlp_of_inf_llp_le_llp
    (W I J : MorphismProperty C) [W.HasOfPostcompProperty W] [HasFactorization I.rlp.llp I.rlp]
    (hI : I.rlp ≤ W) (h : W ⊓ I.rlp.llp ≤ J.rlp.llp) :
    W ⊓ J.rlp ≤ I.rlp := by
  intro X Y p hp
  let h' := factorizationData I.rlp.llp I.rlp p
  have hpW : W h'.p := hI _ h'.hp
  have hipW : W (h'.i ≫ h'.p) := by rw [h'.fac]; exact hp.1
  have hiW : W h'.i := W.of_postcomp _ _ hpW hipW
  have hiJ : J.rlp.llp h'.i := h _ ⟨hiW, h'.hi⟩
  have := hiJ _ hp.2
  simpa using of_retract (RetractArrow.ofRightLiftingProperty h'.fac) h'.hp

/-- The second retract argument in the recognition theorem for cofibrantly generated model
categories: if the morphisms of `W` in `J.rlp` belong to `I.rlp`, then the morphisms of `W` in
`I.rlp.llp` belong to `J.rlp.llp`. -/
lemma inf_llp_le_llp_of_inf_rlp_le_rlp
    (W I J : MorphismProperty C) [W.HasOfPrecompProperty W] [HasFactorization J.rlp.llp J.rlp]
    (hJ : J.rlp.llp ≤ W) (h : W ⊓ J.rlp ≤ I.rlp) :
    W ⊓ I.rlp.llp ≤ J.rlp.llp := by
  intro A B i hi
  let h' := factorizationData J.rlp.llp J.rlp i
  have hjW : W h'.i := hJ _ h'.hi
  have hipW : W (h'.i ≫ h'.p) := by rw [h'.fac]; exact hi.1
  have hpW : W h'.p := W.of_precomp _ _ hjW hipW
  have hpI : I.rlp h'.p := h _ ⟨hpW, h'.hp⟩
  have := hi.2 _ hpI
  simpa using of_retract (RetractArrow.ofLeftLiftingProperty h'.fac) h'.hi

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- Hovey's recognition theorem for cofibrantly generated model categories: a model structure with
weak equivalences `W`, cofibrations `I.rlp.llp`, fibrations `J.rlp` and trivial cofibrations
`J.rlp.llp`. The factorizations exist in particular when `I` and `J` admit the small object
argument. -/
theorem exists_modelCategory_of_generators [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C) [W.HasTwoOutOfThreeProperty]
    [HasFactorization I.rlp.llp I.rlp] [HasFactorization J.rlp.llp J.rlp]
    (hJ : J.rlp.llp ≤ W ⊓ I.rlp.llp) (hI : I.rlp ≤ W)
    (h : W ⊓ I.rlp.llp ≤ J.rlp.llp ∨ W ⊓ J.rlp ≤ I.rlp) :
    ∃ M : ModelCategory C,
      @weakEquivalences _ _ M.categoryWithWeakEquivalences = W ∧
        @cofibrations _ _ M.categoryWithCofibrations = I.rlp.llp ∧
        @fibrations _ _ M.categoryWithFibrations = J.rlp ∧
        @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences =
          J.rlp.llp := by
  have h₁ : W ⊓ I.rlp.llp ≤ J.rlp.llp :=
    h.elim id (inf_llp_le_llp_of_inf_rlp_le_rlp W I J fun _ _ _ hf ↦ (hJ _ hf).1)
  have h₂ : W ⊓ J.rlp ≤ I.rlp :=
    h.elim (inf_rlp_le_rlp_of_inf_llp_le_llp W I J hI) id
  have hIJ : I.rlp ≤ J.rlp := by
    rw [← rlp_llp_rlp I, ← rlp_llp_rlp J]
    exact antitone_rlp fun _ _ _ hf ↦ (hJ _ hf).2
  have hWI : W ⊓ I.rlp.llp = J.rlp.llp := le_antisymm h₁ hJ
  have hWJ : W ⊓ J.rlp = I.rlp := le_antisymm h₂ (le_inf hI hIJ)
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
