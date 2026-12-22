/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.CompositionModel
public import TauCeti.CategoryTheory.DG.CochainComplex.Composition

/-!
# Composition on the dg-nerve mapping spaces of complexes

The native mapping spaces of the dg nerve of cochain complexes are modeled by the connective
Dold–Kan constructions of the linear Hom complexes. Strict postcomposition and precomposition
with a cochain map correspond to the actions on these Hom complexes under the comparisons.
Together with the homotopies to geometric composition, these identities allow the maps in the
mapping-space universal property of a cone or cocone to be computed using linear Hom complexes.
-/

public section

open CategoryTheory CochainComplex HomComplex Opposite Simplicial TauCeti TauCeti.dgNerve

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
variable {F G K : CochainComplex C ℤ}

namespace CochainComplex

/-- Strict postcomposition corresponds under the Dold–Kan mapping-space comparison to the
Dold–Kan map of the cochain map on linear Hom complexes. -/
@[reassoc]
theorem rightPostcomp_comp_rightMappingSpaceIsoCochainToSSet_hom_cochainComplex
    (F : CochainComplex C ℤ) (f : G ⟶ K) :
    rightPostcomp F (cochainHomLinearEquivDGCycles R G K f) ≫
        (rightMappingSpaceIsoCochainToSSet F K).hom =
      (rightMappingSpaceIsoCochainToSSet F G).hom ≫ SSet.uliftFunctor.map
        ((cochainToSSet R).map (linearHomComplexPostcomp R F f)) := by
  rw [rightPostcomp_comp_rightMappingSpaceIsoCochainToSSet_hom,
    dgHomComplexPostcomp_cochainHomLinearEquivDGCycles]

end CochainComplex

namespace TauCeti.dgNerve

/-- Strict precomposition corresponds under the Dold–Kan mapping-space comparison to the
Dold–Kan map of the cochain map on linear Hom complexes. -/
@[reassoc]
theorem leftPrecomp_comp_leftMappingSpaceIsoCochainToSSet_hom_cochainComplex
    (f : F ⟶ G) (K : CochainComplex C ℤ) :
    leftPrecomp F G K (cochainHomLinearEquivDGCycles R F G f) ≫
        (leftMappingSpaceIsoCochainToSSet F K).hom =
      (leftMappingSpaceIsoCochainToSSet G K).hom ≫ SSet.uliftFunctor.map
        ((cochainToSSet R).map (linearHomComplexPrecomp R f K)) := by
  rw [leftPrecomp_comp_leftMappingSpaceIsoCochainToSSet_hom,
    dgHomComplexPrecomp_cochainHomLinearEquivDGCycles]

section FullSubcategory

variable {P : CochainComplex C ℤ → Prop} {F G K : DGFullSubcategory P}

/-- Strict postcomposition in the dg nerve of a full DG subcategory of cochain complexes
corresponds to the linear Hom postcomposition map of the underlying complexes. -/
@[reassoc]
theorem rightPostcomp_comp_rightMappingSpaceIsoCochainToSSet_hom_fullSubcategory
    (F : DGFullSubcategory P) (f : G.obj ⟶ K.obj) (g : dgCycles R G K)
    (hg : g.val = Cochain.ofHom f) :
    rightPostcomp F g ≫ (rightMappingSpaceIsoCochainToSSet F K).hom =
      (rightMappingSpaceIsoCochainToSSet F G).hom ≫ SSet.uliftFunctor.map
        ((cochainToSSet R).map (linearHomComplexPostcomp R F.obj f)) := by
  rw [rightPostcomp_comp_rightMappingSpaceIsoCochainToSSet_hom,
    DGFullSubcategory.dgHomComplexPostcomp_eq_linearHomComplexPostcomp F f g hg]

/-- Strict precomposition in the dg nerve of a full DG subcategory of cochain complexes
corresponds to the linear Hom precomposition map of the underlying complexes. -/
@[reassoc]
theorem leftPrecomp_comp_leftMappingSpaceIsoCochainToSSet_hom_fullSubcategory
    (f : F.obj ⟶ G.obj) (K : DGFullSubcategory P) (g : dgCycles R F G)
    (hg : g.val = Cochain.ofHom f) :
    leftPrecomp F G K g ≫ (leftMappingSpaceIsoCochainToSSet F K).hom =
      (leftMappingSpaceIsoCochainToSSet G K).hom ≫ SSet.uliftFunctor.map
        ((cochainToSSet R).map (linearHomComplexPrecomp R f K.obj)) := by
  rw [leftPrecomp_comp_leftMappingSpaceIsoCochainToSSet_hom,
    DGFullSubcategory.dgHomComplexPrecomp_eq_linearHomComplexPrecomp f K g hg]

end FullSubcategory

end TauCeti.dgNerve
