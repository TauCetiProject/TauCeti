/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Connecting morphisms of short exact sequences of complexes

The connecting map of the derived triangle of a short exact sequence of cochain
complexes agrees with the snake-lemma connecting map of the complexes. This identifies
the map on cohomology of the connecting morphism in the derived category with the one
obtained by lifting a cocycle and taking its differential.

The comparison uses Mathlib's calculation
`CochainComplex.mappingCone.homologySequenceδ_triangleh` in the homotopy category.
-/

public section

open CategoryTheory DerivedCategory

universe w v u

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {S : ShortComplex (CochainComplex C ℤ)}

/-- The comparison between derived and ordinary cohomology intertwines the connecting
morphism of the triangle of a short exact sequence with the snake-lemma connecting morphism. -/
@[reassoc]
lemma homologySequenceδ_triangleOfSES (hS : S.ShortExact) (i j : ℤ) (h : i + 1 = j) :
    HomologySequence.δ (triangleOfSES hS) i j h ≫ (homologyFunctorFactors C j).hom.app S.X₁ =
      (homologyFunctorFactors C i).hom.app S.X₃ ≫ hS.δ i j h := by
  let p := CochainComplex.mappingCone.descShortComplex S
  have hc := CochainComplex.mappingCone.homologySequenceδ_triangleh hS i j h
  dsimp only [CochainComplex.mappingCone.triangleh] at hc
  rw [CochainComplex.homologySequenceδ_quotient_mapTriangle_obj] at hc
  have h' : (1 : ℤ) + i = j := (add_comm 1 i).trans h
  have hcone :
      (HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
        (CochainComplex.mappingCone.triangle S.f).mor₃ i j h' =
      HomologicalComplex.homologyMap p i ≫ hS.δ i j h := by
    apply (cancel_epi ((HomotopyCategory.homologyFunctorFactors C (.up ℤ) i).hom.app _)).mp
    apply (cancel_mono ((HomotopyCategory.homologyFunctorFactors C (.up ℤ) j).inv.app _)).mp
    simpa only [Category.assoc, CochainComplex.mappingCone.triangle_obj₁,
      CochainComplex.mappingCone.triangle_obj₃] using hc
  -- Precompose with the map from the cone to the third term. Its quasi-isomorphism
  -- property lets us compute the derived connecting map on the cone.
  have hp : _root_.QuasiIso p := CochainComplex.mappingCone.quasiIso_descShortComplex hS
  have hd := congrArg (fun f ↦ (DerivedCategory.homologyFunctor C 0).shiftMap f i j h')
    (descShortComplex_triangleOfSESδ hS)
  rw [Functor.shiftMap_comp'] at hd
  have hd' :
      (DerivedCategory.homologyFunctor C i).map (Q.map p) ≫
          HomologySequence.δ (triangleOfSES hS) i j h =
        (DerivedCategory.homologyFunctor C 0).shiftMap
          (ShiftedHom.map (CochainComplex.mappingCone.triangle S.f).mor₃ Q) i j h' := hd
  rw [← cancel_epi ((DerivedCategory.homologyFunctor C i).map (Q.map p))]
  rw [← Category.assoc, hd',
    shiftMap_homologyFunctor_map_Q_assoc (CochainComplex.mappingCone.triangle S.f).mor₃ i j h']
  simp only [CochainComplex.mappingCone.triangle_obj₁, CochainComplex.mappingCone.triangle_obj₃,
    Iso.inv_hom_id_app, hcone, Category.assoc, homologyFunctorFactors_hom_naturality_assoc]
  exact congrArg (fun f ↦ (homologyFunctorFactors C i).hom.app _ ≫
    HomologicalComplex.homologyMap p i ≫ f) (Category.comp_id (hS.δ i j h))

end CategoryTheory.ShortComplex.ShortExact
