/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.Opposite
public import TauCeti.Algebra.Homology.CochainComplex.Opposite

import Mathlib.CategoryTheory.Localization.LocalizerMorphism

/-!
# The derived category of the opposite abelian category

Reversing the direction of morphisms and the degrees of cochain complexes descends to an
equivalence from the opposite derived category to the derived category of the opposite category.
A single complex supported in degree `n` goes to a single complex supported in degree `-n`, and the
homology in degree `n` of the image of a complex is the opposite of its homology in degree `-n`.
-/

public section

open CategoryTheory Opposite HomologicalComplex

namespace DerivedCategory

universe u v w₁ w₂

variable (C : Type u) [Category.{v} C] [Abelian C]

private noncomputable def opLocalizerMorphism :
    LocalizerMorphism (quasiIso C (ComplexShape.up ℤ)).op (quasiIso Cᵒᵖ (ComplexShape.up ℤ)) :=
  LocalizerMorphism.ofEq (CochainComplex.op_quasiIso_eq_inverseImage C)

private instance : (opLocalizerMorphism C).functor.IsEquivalence :=
  inferInstanceAs (CochainComplex.opEquivalence C).functor.IsEquivalence

private instance : (opLocalizerMorphism C).IsLocalizedEquivalence := by
  apply LocalizerMorphism.IsLocalizedEquivalence.of_equivalence
  simp only [opLocalizerMorphism, LocalizerMorphism.ofEq_functor]
  rw [CochainComplex.op_quasiIso_eq_inverseImage C]
  exact (MorphismProperty.map_inverseImage_eq_of_isEquivalence _ _).ge

variable [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} Cᵒᵖ]

/-- The derived equivalence induced by reversing arrows and degrees of cochain complexes. -/
noncomputable def opEquivalence : (DerivedCategory C)ᵒᵖ ≌ DerivedCategory Cᵒᵖ :=
  ((opLocalizerMorphism C).localizedFunctor Q.op Q).asEquivalence

/-- The opposite derived equivalence agrees with reversal of cochain complexes before
localization. -/
noncomputable def opEquivalenceCompQIso :
    (Q (C := C)).op ⋙ (opEquivalence C).functor ≅
      (CochainComplex.opEquivalence C).functor ⋙ Q :=
  (opLocalizerMorphism C).catCommSq _ _ |>.iso.symm

/-- The opposite derived equivalence sends a single complex in degree `n` to a single complex
in degree `-n`. -/
noncomputable def opEquivalenceSingleIso (n : ℤ) (X : C) :
    (opEquivalence C).functor.obj (op ((singleFunctor C n).obj X)) ≅
      (singleFunctor Cᵒᵖ (-n)).obj (op X) :=
  (opEquivalenceCompQIso C).app _ ≪≫ Q.mapIso (CochainComplex.opEquivalenceSingleIso n X)

/-- The homology in degree `n` of the image of a complex in the derived category of the opposite
category is the opposite of its homology in degree `-n`. -/
noncomputable def opEquivalenceCompHomologyFunctorIso (n : ℤ) :
    (opEquivalence C).functor ⋙ homologyFunctor Cᵒᵖ n ≅ (homologyFunctor C (-n)).op :=
  Localization.liftNatIso (Q (C := C)).op (quasiIso C (ComplexShape.up ℤ)).op
    (Q.op ⋙ (opEquivalence C).functor ⋙ homologyFunctor Cᵒᵖ n)
    (Q.op ⋙ (homologyFunctor C (-n)).op) _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (opEquivalenceCompQIso C) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (homologyFunctorFactors Cᵒᵖ n) ≪≫
      CochainComplex.opEquivalenceCompHomologyFunctorIso C n ≪≫
      -- `(Q ⋙ H).op` and `Q.op ⋙ H.op` are equal by definition, so `Functor.opComp` is omitted.
      NatIso.op (homologyFunctorFactors C (-n)))

variable {C} in
/-- On a complex, `opEquivalenceCompHomologyFunctorIso` is the comparison of homology of complexes
`CochainComplex.opEquivalenceCompHomologyFunctorIso`, up to the identifications of homology in the
derived category with homology of complexes. -/
@[simp]
lemma opEquivalenceCompHomologyFunctorIso_hom_app_op_Q_obj (n : ℤ) (K : CochainComplex C ℤ) :
    (opEquivalenceCompHomologyFunctorIso C n).hom.app (op (Q.obj K)) =
      (homologyFunctor Cᵒᵖ n).map ((opEquivalenceCompQIso C).hom.app (op K)) ≫
        (homologyFunctorFactors Cᵒᵖ n).hom.app _ ≫
          (CochainComplex.opEquivalenceCompHomologyFunctorIso C n).hom.app (op K) ≫
            ((homologyFunctorFactors C (-n)).hom.app K).op := by
  rw [opEquivalenceCompHomologyFunctorIso, Localization.liftNatIso_hom]
  -- `op (Q.obj K)` is `Q.op.obj (op K)`, the form in which the lifting lemma applies.
  refine (Localization.liftNatTrans_app (Q (C := C)).op _ _ _ _ _ _ (op K)).trans ?_
  simp

end DerivedCategory
