/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.LeftMappingSpace.Precomposition
public import TauCeti.AlgebraicTopology.DoldKan.SimplexChainMap.Comparison
public import TauCeti.CategoryTheory.DG.Composition
import TauCeti.AlgebraicTopology.SimplicialSet.ULift

/-!
# Composition on the Hom-complex models of dg-nerve mapping spaces

Strict composition in the right and left mapping spaces of a dg nerve is identified under
the Dold–Kan comparisons with the cochain maps on Hom complexes induced by a closed morphism.
These maps are homotopic to the corresponding geometric composition maps.
-/

public section

open CategoryTheory CochainComplex Opposite Simplicial

namespace TauCeti.dgNerve

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]
variable {F G K : C}

/-- The normalized simplex-chain comparison intertwines strict postcomposition with
postcomposition of Hom complexes. -/
@[reassoc]
theorem rightPostcomp_comp_rightMappingSpaceIso_hom (F : C) (f : dgCycles R G K) :
    rightPostcomp F f ≫ (rightMappingSpaceIso F K).hom =
      (rightMappingSpaceIso F G).hom ≫ SSet.uliftFunctor.map
        (simplexChainMapsMap (dgHomComplexPostcomp F f)) := by
  apply NatTrans.ext
  funext Δ
  apply ConcreteCategory.hom_ext
  intro s
  apply ULift.ext
  simp only [NatTrans.comp_app, types_comp_apply, rightMappingSpaceIso_hom_app_apply,
    ULift.down_up]
  -- The underlying simplex type of the universe lift is the lifted simplex-chain model.
  erw [SSet.uliftFunctor_map_app_down, ULift.down_up, simplexChainMapsMap_app]
  refine SimplexChainMap.ext (funext₂ fun J d ↦ ?_)
  rw [rightMappingSpaceEquiv_rightPostcomp_val, SimplexChainMap.postcomp_val,
    dgHomComplexPostcomp_f_apply]

/-- The normalized simplex-chain comparison intertwines strict precomposition with
precomposition of Hom complexes. -/
@[reassoc]
theorem leftPrecomp_comp_leftMappingSpaceIso_hom (f : dgCycles R F G) (K : C) :
    leftPrecomp F G K f ≫ (leftMappingSpaceIso F K).hom =
      (leftMappingSpaceIso G K).hom ≫ SSet.uliftFunctor.map
        (simplexChainMapsMap (dgHomComplexPrecomp f K)) := by
  apply NatTrans.ext
  funext Δ
  apply ConcreteCategory.hom_ext
  intro s
  apply ULift.ext
  simp only [NatTrans.comp_app, types_comp_apply, leftMappingSpaceIso_hom_app_apply,
    ULift.down_up]
  -- The underlying simplex type of the universe lift is the lifted simplex-chain model.
  erw [SSet.uliftFunctor_map_app_down, ULift.down_up, simplexChainMapsMap_app]
  refine SimplexChainMap.ext (funext₂ fun J d ↦ ?_)
  rw [leftMappingSpaceEquiv_leftPrecomp_val, SimplexChainMap.postcomp_val,
    dgHomComplexPrecomp_f_apply]

/-- Strict postcomposition corresponds under the Dold–Kan mapping-space comparison to the
Dold–Kan map of the cochain map on Hom complexes. -/
@[reassoc]
theorem rightPostcomp_comp_rightMappingSpaceIsoCochainToSSet_hom
    (F : C) (f : dgCycles R G K) :
    rightPostcomp F f ≫
        (rightMappingSpaceIsoCochainToSSet F K).hom =
      (rightMappingSpaceIsoCochainToSSet F G).hom ≫ SSet.uliftFunctor.map
        ((cochainToSSet R).map (dgHomComplexPostcomp F f)) := by
  rw [rightMappingSpaceIsoCochainToSSet_def, rightMappingSpaceIsoCochainToSSet_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  rw [← Category.assoc, rightPostcomp_comp_rightMappingSpaceIso_hom,
    Category.assoc, ← Functor.map_comp]
  -- Apply naturality of the normalized-chain comparison at the coefficient map.
  erw [simplexChainMapsIso_comp_cochainToSSet_map R]
  simp only [Functor.map_comp, Category.assoc]

/-- Strict precomposition corresponds under the Dold–Kan mapping-space comparison to the
Dold–Kan map of the cochain map on Hom complexes. -/
@[reassoc]
theorem leftPrecomp_comp_leftMappingSpaceIsoCochainToSSet_hom
    (f : dgCycles R F G) (K : C) :
    leftPrecomp F G K f ≫
        (leftMappingSpaceIsoCochainToSSet F K).hom =
      (leftMappingSpaceIsoCochainToSSet G K).hom ≫ SSet.uliftFunctor.map
        ((cochainToSSet R).map (dgHomComplexPrecomp f K)) := by
  rw [leftMappingSpaceIsoCochainToSSet_def, leftMappingSpaceIsoCochainToSSet_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  rw [← Category.assoc, leftPrecomp_comp_leftMappingSpaceIso_hom,
    Category.assoc, ← Functor.map_comp]
  -- Apply naturality of the normalized-chain comparison at the coefficient map.
  erw [simplexChainMapsIso_comp_cochainToSSet_map R]
  simp only [Functor.map_comp, Category.assoc]

end TauCeti.dgNerve
