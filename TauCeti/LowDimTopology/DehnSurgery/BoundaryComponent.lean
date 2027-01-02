/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Geometry.Manifold.Boundary.Components
public import TauCeti.LowDimTopology.DehnSurgery.Slope
public import TauCeti.Topology.Circle.AddCircle

/-!
# Toroidal boundary components

A toroidal component of the boundary of a three-manifold gives a `BoundaryTorus` whose carrier
is the actual subspace of the three-manifold. Its attaching map is inclusion, inducing the map
on first integral homology used in gluing and filling computations.
-/

public noncomputable section

open AlgebraicTopology TauCeti
open scoped Manifold

namespace ConnectedComponents

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (C : ConnectedComponents ((𝓡∂ 3).boundary M))
  (hC : Nonempty (C.carrierIn ≃ₜ Circle × Circle))

/-- Regard a toroidal component of the boundary of a three-manifold as a boundary torus with
its subspace topology. -/
abbrev toBoundaryTorus : BoundaryTorus :=
  ⟨C.carrierIn, hC.map (fun e ↦ e.trans circleProdHomeomorphUnitAddTorus)⟩

/-- The map from the first integral homology of a boundary torus into that of the
three-manifold induced by the inclusion of the component. -/
def firstHomologyInclusion :
    (C.toBoundaryTorus hC).firstHomology →ₗ[ℤ]
      (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) :=
  ContinuousMap.singularHomologyMap ℤ 1 (ContinuousMap.subtypeVal C.carrierIn)

/-- The map on first homology is obtained by applying singular homology to the subspace
inclusion. -/
theorem firstHomologyInclusion_def :
    C.firstHomologyInclusion hC =
      ContinuousMap.singularHomologyMap ℤ 1 (ContinuousMap.subtypeVal C.carrierIn) :=
  (rfl)

/-- Inclusion of a toroidal boundary component factors on homology through the entire boundary. -/
theorem firstHomologyInclusion_eq_comp :
    C.firstHomologyInclusion hC =
      ContinuousMap.singularHomologyMap ℤ 1
        (ContinuousMap.subtypeVal ((𝓡∂ 3).boundary M)) ∘ₗ
      ContinuousMap.singularHomologyMap ℤ 1 (ContinuousMap.inclusion C.carrierIn_subset) := by
  rw [firstHomologyInclusion_def, ← ContinuousMap.singularHomologyMap_comp',
    ContinuousMap.subtypeVal_comp_inclusion]

end ConnectedComponents
