/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.LeftMappingSpace.Precomposition
public import TauCeti.AlgebraicTopology.DoldKan.SimplexChainMap.Comparison
public import TauCeti.CategoryTheory.DG.Composition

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

section

variable {R : Type v} [Ring R]

-- It suffices to compare all degreewise values after removing the universe lift.
private theorem liftedSimplexChainMap_square {A B : SSet.{max u v}}
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : A ⟶ B) (f : K ⟶ L)
    (eA : A ≅ SSet.uliftFunctor.{u, v}.obj K.simplexChainMaps)
    (eB : B ≅ SSet.uliftFunctor.{u, v}.obj L.simplexChainMaps)
    (h : ∀ Δ (s : A.obj Δ) J d,
      ((eB.hom.app Δ (φ.app Δ s)).down : L.SimplexChainMap Δ.unop.len).val J d =
        (f.f d).hom (((eA.hom.app Δ s).down : K.SimplexChainMap Δ.unop.len).val J d)) :
    φ ≫ eB.hom = eA.hom ≫ SSet.uliftFunctor.map (simplexChainMapsMap f) := by
  apply NatTrans.ext
  funext Δ
  apply ConcreteCategory.hom_ext
  intro s
  apply ULift.ext
  simp only [NatTrans.comp_app, types_comp_apply]
  rw [SSet.uliftFunctor_map_app_down, simplexChainMapsMap_app]
  refine SimplexChainMap.ext (funext₂ fun J d ↦ ?_)
  exact (h Δ s J d).trans (SimplexChainMap.postcomp_val
    ((eA.hom.app Δ s).down : K.SimplexChainMap Δ.unop.len) f J d).symm

-- Naturality of the Dold–Kan comparison transports this square to the connective model.
private theorem cochainToSSet_square {A B : SSet.{max u v}}
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : A ⟶ B) (f : K ⟶ L)
    (eA : A ≅ SSet.uliftFunctor.{u, v}.obj K.simplexChainMaps)
    (eB : B ≅ SSet.uliftFunctor.{u, v}.obj L.simplexChainMaps)
    (h : φ ≫ eB.hom = eA.hom ≫ SSet.uliftFunctor.map (simplexChainMapsMap f)) :
    φ ≫ (eB ≪≫ SSet.uliftFunctor.mapIso
        (L.simplexChainMapsIso ≪≫ eqToIso (cochainToSSet_obj R L).symm)).hom =
      (eA ≪≫ SSet.uliftFunctor.mapIso
        (K.simplexChainMapsIso ≪≫ eqToIso (cochainToSSet_obj R K).symm)).hom ≫
          SSet.uliftFunctor.map ((cochainToSSet R).map f) := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp]
  rw [simplexChainMapsMap_comp_simplexChainMapsIso_hom R]
  simp only [Functor.map_comp, Category.assoc]

end

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]
variable {F G K : C}

/-- The normalized simplex-chain comparison intertwines strict postcomposition with
postcomposition of Hom complexes. -/
@[reassoc]
theorem rightPostcomp_comp_rightMappingSpaceIso_hom (F : C) (f : dgCycles R G K) :
    rightPostcomp F f ≫ (rightMappingSpaceIso F K).hom =
      (rightMappingSpaceIso F G).hom ≫ SSet.uliftFunctor.map
        (simplexChainMapsMap (dgHomComplexPostcomp F f)) := by
  apply liftedSimplexChainMap_square
  intro Δ s J d
  simp only [rightMappingSpaceIso_hom_app_apply, ULift.down_up, dgHomComplexPostcomp_f_apply]
  exact rightMappingSpaceEquiv_rightPostcomp_val f s J d

/-- The normalized simplex-chain comparison intertwines strict precomposition with
precomposition of Hom complexes. -/
@[reassoc]
theorem leftPrecomp_comp_leftMappingSpaceIso_hom (f : dgCycles R F G) (K : C) :
    leftPrecomp F G K f ≫ (leftMappingSpaceIso F K).hom =
      (leftMappingSpaceIso G K).hom ≫ SSet.uliftFunctor.map
        (simplexChainMapsMap (dgHomComplexPrecomp f K)) := by
  apply liftedSimplexChainMap_square
  intro Δ s J d
  simp only [leftMappingSpaceIso_hom_app_apply, ULift.down_up, dgHomComplexPrecomp_f_apply]
  exact leftMappingSpaceEquiv_leftPrecomp_val F G K f s J d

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
  exact cochainToSSet_square _ _ _ _ (rightPostcomp_comp_rightMappingSpaceIso_hom F f)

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
  exact cochainToSSet_square _ _ _ _ (leftPrecomp_comp_leftMappingSpaceIso_hom f K)

end TauCeti.dgNerve
