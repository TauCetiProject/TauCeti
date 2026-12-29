/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Boundary.Cover
public import TauCeti.Geometry.Manifold.PLGroupoid.Boundary
public import TauCeti.Geometry.Manifold.PLGroupoid.Product.Basic
public import TauCeti.Geometry.Manifold.PLGroupoid.Transport
public import TauCeti.Geometry.Manifold.PLGroupoid.LinearTransportMap

/-!
# The signed PL collar cylinder

The cylinder `∂M × (-1, 1)` around the seam of a boundary pushout, with depth
`TauCeti.BoundaryPushout.signedDepth`, carries the boundary-product charts moved to `ℝⁿ⁺¹` along
the linear isomorphism that puts the depth first (`TauCeti.plCylinderChartedSpace`). These charts
are PL, and they agree in the PL sense with the product charts.
-/

noncomputable section

open Set
open scoped Manifold

namespace TauCeti

open BoundaryPushout

private def cylinderModelEquiv (n : ℕ) :
    ModelProd (EuclideanSpace ℝ (Fin n)) ℝ ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
  (euclideanHalfSpaceBoundaryNormalEquiv n).toHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The boundary product charts, with the normal coordinate placed at index zero. -/
@[instance_reducible]
public def plCylinderChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) ((𝓡∂ (n + 1)).boundary M × signedDepth) :=
  (cylinderModelEquiv n).chartedSpaceComp _

/-- The signed cylinder is PL in its transported Euclidean charts. -/
public theorem hasGroupoid_PLGroupoid_plCylinderChartedSpace
    [HasGroupoid M (PLGroupoid (𝓡∂ (n + 1)))] :
    let := plCylinderChartedSpace (n := n) (M := M)
    HasGroupoid ((𝓡∂ (n + 1)).boundary M × signedDepth) (PLGroupoid (𝓡 (n + 1))) := by
  refine (cylinderModelEquiv n).hasGroupoid_PLGroupoid_chartedSpaceComp
    (I := (𝓡 n).prod 𝓘(ℝ)) (I' := 𝓡 (n + 1)) ?_ ?_ _
  · rw [← modelWithCornersSelf_prod]
    exact isPLOn_continuousAffineMap
      (euclideanHalfSpaceBoundaryNormalEquiv n).toContinuousLinearMap.toContinuousAffineMap _
  · rw [← modelWithCornersSelf_prod]
    exact isPLOn_continuousAffineMap
      (euclideanHalfSpaceBoundaryNormalEquiv n).symm.toContinuousLinearMap.toContinuousAffineMap _

/-- The collar cylinder's product charts and transported Euclidean charts agree in the PL sense. -/
public theorem isPLMap_id_plCylinderChartedSpace :
    let := plCylinderChartedSpace (n := n) (M := M)
    IsPLMap ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1))
      (id : ((𝓡∂ (n + 1)).boundary M × signedDepth) → _) := by
  let := plCylinderChartedSpace (n := n) (M := M)
  let : ChartedSpace (EuclideanSpace ℝ (Fin n) × ℝ)
      ((𝓡∂ (n + 1)).boundary M × signedDepth) := by
    change ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) _
    infer_instance
  rw [← modelWithCornersSelf_prod]
  exact isPLMap_id_chartedSpaceComp_linear (euclideanHalfSpaceBoundaryNormalEquiv n)

/-- The cylinder's transported Euclidean charts can also be read in the product model. -/
public theorem isPLMap_id_plCylinderChartedSpace_symm :
    let := plCylinderChartedSpace (n := n) (M := M)
    IsPLMap (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ))
      (id : ((𝓡∂ (n + 1)).boundary M × signedDepth) → _) := by
  let := plCylinderChartedSpace (n := n) (M := M)
  let : ChartedSpace (EuclideanSpace ℝ (Fin n) × ℝ)
      ((𝓡∂ (n + 1)).boundary M × signedDepth) := by
    change ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) _
    infer_instance
  rw [← modelWithCornersSelf_prod]
  exact isPLMap_id_chartedSpaceComp_linear_symm (euclideanHalfSpaceBoundaryNormalEquiv n)

end TauCeti
