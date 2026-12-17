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

Let `C` be a category with finite limits and colimits and with classes of weak equivalences,
cofibrations and fibrations, where the weak equivalences have the two out of three property. Let `I`
and `J` be classes of morphisms such that the cofibrations are `I.rlp.llp` and the fibrations are
`J.rlp`, and such that every morphism factors as a morphism in `I.rlp.llp` followed by one in
`I.rlp`, and similarly for `J`. Such factorizations exist when `I` and `J` admit the small object
argument. Under the compatibility conditions of Hovey's recognition theorem, these classes form a
model structure, whose trivial cofibrations are `J.rlp.llp` and whose trivial fibrations are
`I.rlp`.

## Main definitions and results

* `HomotopicalAlgebra.ModelCategory.ofGenerators`: the model structure with the given classes.
* `HomotopicalAlgebra.trivialCofibrations_eq_llp_rlp` and
  `HomotopicalAlgebra.trivialFibrations_eq_rlp`: in a model category with fibrations
  `J.rlp`, the trivial cofibrations are `J.rlp.llp`; in a model category with cofibrations
  `I.rlp.llp`, the trivial fibrations are `I.rlp`.
* `HomotopicalAlgebra.exists_modelCategory_of_generators`: the recognition theorem for a category
  without given classes, as an existence statement.
* `CategoryTheory.MorphismProperty.inf_rlp_le_rlp_of_inf_llp_rlp_le_llp_rlp` and
  `CategoryTheory.MorphismProperty.inf_llp_rlp_le_llp_rlp_of_inf_rlp_le_rlp`: the two directions of
  the retract argument.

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
categories. Suppose that `I.rlp ≤ W`, that `W` contains `i` whenever it contains `p` and `i ≫ p`,
and that every morphism factors as a morphism in `I.rlp.llp` followed by one in `I.rlp`. If the
morphisms of `W` in `I.rlp.llp` belong to `J.rlp.llp`, then the morphisms of `W` in `J.rlp` belong
to `I.rlp`. -/
lemma inf_rlp_le_rlp_of_inf_llp_rlp_le_llp_rlp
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
categories. Suppose that `J.rlp.llp ≤ W`, that `W` contains `p` whenever it contains `i` and
`i ≫ p`, and that every morphism factors as a morphism in `J.rlp.llp` followed by one in `J.rlp`. If
the morphisms of `W` in `J.rlp` belong to `I.rlp`, then the morphisms of `W` in `I.rlp.llp` belong
to `J.rlp.llp`. -/
lemma inf_llp_rlp_le_llp_rlp_of_inf_rlp_le_rlp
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

/-- If the trivial cofibrations and the fibrations form a weak factorization system, as they do in
a model category, and the fibrations are `J.rlp`, then the trivial cofibrations are `J.rlp.llp`. -/
lemma trivialCofibrations_eq_llp_rlp [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C]
    [CategoryWithFibrations C] [IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C)]
    (J : MorphismProperty C) (hfib : fibrations C = J.rlp) :
    trivialCofibrations C = J.rlp.llp := by
  rw [← hfib, fibrations_llp]

/-- If the cofibrations and the trivial fibrations form a weak factorization system, as they do in
a model category, and the cofibrations are `I.rlp.llp`, then the trivial fibrations are `I.rlp`. -/
lemma trivialFibrations_eq_rlp [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C]
    [CategoryWithFibrations C] [IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
    (I : MorphismProperty C) (hcof : cofibrations C = I.rlp.llp) :
    trivialFibrations C = I.rlp := by
  rw [← cofibrations_rlp, hcof, rlp_llp_rlp]

/-- Hovey's recognition theorem for cofibrantly generated model categories. Let `C` have finite
limits and colimits, and classes of weak equivalences with two out of three, of cofibrations
`I.rlp.llp` and of fibrations `J.rlp`. Suppose that the factorizations into `I.rlp.llp` and `I.rlp`
and into `J.rlp.llp` and `J.rlp` exist, that the morphisms of `J.rlp.llp` are weak equivalences and
belong to `I.rlp.llp`, and that those of `I.rlp` are weak equivalences. Suppose moreover that the
weak equivalences in `I.rlp.llp` belong to `J.rlp.llp`, or that the weak equivalences in `J.rlp`
belong to `I.rlp`. Then these classes form a model structure.

The factorizations exist in particular when `I` and `J` admit the small object argument. The body is
exposed so that the classes of the model structure are the given instances by definition. -/
@[expose, instance_reducible]
def ModelCategory.ofGenerators [HasFiniteLimits C] [HasFiniteColimits C]
    [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C] [CategoryWithFibrations C]
    (I J : MorphismProperty C)
    [(weakEquivalences C).HasTwoOutOfThreeProperty]
    [HasFactorization I.rlp.llp I.rlp] [HasFactorization J.rlp.llp J.rlp]
    (hcof : cofibrations C = I.rlp.llp) (hfib : fibrations C = J.rlp)
    (hJ : J.rlp.llp ≤ weakEquivalences C ⊓ I.rlp.llp) (hI : I.rlp ≤ weakEquivalences C)
    (h : weakEquivalences C ⊓ I.rlp.llp ≤ J.rlp.llp ∨ weakEquivalences C ⊓ J.rlp ≤ I.rlp) :
    ModelCategory C :=
  have : IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := by
    have hIJ : I.rlp ≤ J.rlp := by
      rw [← rlp_llp_rlp I, ← rlp_llp_rlp J]
      exact antitone_rlp (hJ.trans inf_le_right)
    have hW : weakEquivalences C ⊓ J.rlp = I.rlp := le_antisymm
      (h.elim (inf_rlp_le_rlp_of_inf_llp_rlp_le_llp_rlp _ I J hI) id) (le_inf hI hIJ)
    rw [trivialFibrations, hcof, hfib, inf_comm, hW]
    exact .mk' _ _ fun _ _ hi hp ↦ hi _ hp
  have : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) := by
    have hW : weakEquivalences C ⊓ I.rlp.llp = J.rlp.llp := le_antisymm
      (h.elim id (inf_llp_rlp_le_llp_rlp_of_inf_rlp_le_rlp _ I J (hJ.trans inf_le_left))) hJ
    rw [trivialCofibrations, hcof, hfib, inf_comm, hW]
    exact .mk' _ _ fun _ _ hi hp ↦ hi _ hp
  .mk' C

/-- Hovey's recognition theorem for cofibrantly generated model categories, as an existence
statement for a class `W` with two out of three: under the hypotheses of
`ModelCategory.ofGenerators`, there is a model structure with weak equivalences `W`, cofibrations
`I.rlp.llp`, fibrations `J.rlp` and trivial cofibrations `J.rlp.llp`. -/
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
          J.rlp.llp :=
  let _ : CategoryWithWeakEquivalences C := ⟨W⟩
  let _ : CategoryWithCofibrations C := ⟨I.rlp.llp⟩
  let _ : CategoryWithFibrations C := ⟨J.rlp⟩
  have : (weakEquivalences C).HasTwoOutOfThreeProperty := ‹W.HasTwoOutOfThreeProperty›
  let M : ModelCategory C := .ofGenerators I J rfl rfl hJ hI h
  ⟨M, rfl, rfl, rfl, trivialCofibrations_eq_llp_rlp J rfl⟩

end HomotopicalAlgebra
