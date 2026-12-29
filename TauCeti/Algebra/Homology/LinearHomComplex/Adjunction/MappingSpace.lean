/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Adjunction.Replacement
public import TauCeti.AlgebraicTopology.DoldKan.WeakEquivalence

/-!
# Mapping-space comparison for an adjunction

Good truncation and Dold–Kan turn the Hom-complex comparison along an additive adjunction
into a weak homotopy equivalence when the target complex is K-injective.
-/

public section

open CategoryTheory

namespace CategoryTheory.Adjunction

universe u₁ u₂ v w

variable (R : Type*) [Ring R] {C : Type u₁} {D : Type u₂} [Category.{v} C] [Category.{v} D]
  [Preadditive C] [Abelian D] [IsGrothendieckAbelian.{w} D] [Linear R C] [Linear R D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] [G.Linear R] (adj : F ⊣ G)

/-- The Hom-complex replacement comparison for a K-injective target induces a weak homotopy
equivalence on the underlying simplicial sets after good truncation and Dold–Kan. -/
theorem isWeakHomotopyEquivalence_doldKan_linearHomComplexReplacementMap
    (K : CochainComplex C ℤ) (I : CochainComplex D ℤ) [I.IsKInjective] :
    SSet.IsWeakHomotopyEquivalence (Functor.whiskerRight
      (Idempotents.DoldKan.Γ.map (HomologicalComplex.truncLE'Map
        (adj.linearHomComplexReplacementMap R K I) ComplexShape.embeddingDownNat))
      (forget (ModuleCat R))) :=
  TauCeti.isWeakHomotopyEquivalence_doldKan_truncLE'Map _ (fun _ ↦ inferInstance)

end CategoryTheory.Adjunction
