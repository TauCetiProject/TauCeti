/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CWComplex
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.ReducedMappingCone
public import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# The connecting morphism of a CW pair

Let `X` be a CW complex based at a `0`-cell and `A` a subcomplex which contains the basepoint. Since
`A` has the homotopy extension property, the reduced mapping cone of `A → X` is isomorphic to the
quotient `X/A` in the pointed homotopy category (`TauCeti.PointedHomotopyCat.coneIsoPairQuotient`).
The inverse of this isomorphism, followed by the collapse of the mapping cone onto the reduced
suspension of `A`, is the connecting morphism `X/A ⟶ ΣA`
(`TauCeti.PointedHomotopyCat.pairConnecting`). This file states it for CW pairs, as
`TauCeti.PointedCWHomotopyCat.pairConnecting`. It continues the cofiber sequence `A ⟶ X ⟶ X/A`:
the composite `X ⟶ X/A ⟶ ΣA` is the class of the constant map
(`TauCeti.PointedCWHomotopyCat.pairQuotientπ_comp_pairConnecting`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (collapsing
  contractible subcomplexes, mapping cones) and Section 4.3, the cofiber sequence.
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti.PointedCWHomotopyCat

open BasedTopologicalSpace BasedTopologicalSpace.reducedMappingCone

variable (X : BasedTopologicalSpace.{u}) [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]
  [Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
  (A : CWComplex.Subcomplex (univ : Set X.carrier)) (hA : X.basepoint ∈ A)

/-- The **connecting morphism** `X/A ⟶ ΣA` of a CW pair. -/
def pairConnecting : pairQuotient X A ⟶ reducedSuspension.obj (ofSubcomplex X A hA) :=
  ObjectProperty.homMk
    (PointedHomotopyCat.pairConnecting X hA A.hasHomotopyExtensionProperty_of_univ)

/-- The connecting morphism of a CW pair is that of the underlying subset, which has the homotopy
extension property. -/
theorem pairConnecting_hom :
    (pairConnecting X A hA).hom =
      PointedHomotopyCat.pairConnecting X hA A.hasHomotopyExtensionProperty_of_univ :=
  (rfl)

/-- The connecting morphism is characterized by its composite with the collapse `C_i → X/A` of the
cone, which is the collapse `C_i → ΣA` of `X`. -/
@[reassoc (attr := simp)]
theorem quotient_map_toPairQuotient_comp_pairConnecting_hom :
    PointedHomotopyCat.quotient.map (toPairQuotient X hA) ≫ (pairConnecting X A hA).hom =
      PointedHomotopyCat.quotient.map (collapse (ofSubsetι X hA)) := by
  rw [pairConnecting_hom]
  exact PointedHomotopyCat.quotient_map_toPairQuotient_comp_pairConnecting X hA _

/-- The composite `X ⟶ X/A ⟶ ΣA` of the cofiber sequence of a CW pair is the class of the
basepoint-constant map. -/
@[reassoc]
theorem pairQuotientπ_comp_pairConnecting :
    pairQuotientπ X A hA ≫ pairConnecting X A hA =
      homMk ⟨ContinuousMap.const _ (BasedTopologicalSpace.reducedSuspension.obj
        (ofSubset X A hA)).basepoint, rfl⟩ := by
  refine ObjectProperty.hom_ext _ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, pairConnecting_hom]
  -- `homMk f` is by definition the morphism with underlying morphism `quotient.map f`.
  exact PointedHomotopyCat.quotient_map_pairQuotientπ_comp_pairConnecting X hA _

end TauCeti.PointedCWHomotopyCat
