/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.Boundary
public import TauCeti.Geometry.Manifold.PLGroupoid.Product
public import TauCeti.Geometry.Manifold.PLGroupoid.Transport
public import TauCeti.Geometry.Manifold.PLGroupoid.LinearTransportMap

/-!
# The signed PL collar cylinder
-/

noncomputable section

open Set
open scoped Manifold

namespace TauCeti

/-- The open signed interval of the seam collar. -/
@[expose]
public def plSignedDepth : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-1) 1, isOpen_Ioo⟩

private def cylinderModelEquiv (n : ℕ) :
    ModelProd (EuclideanSpace ℝ (Fin n)) ℝ ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
  (euclideanHalfSpaceBoundaryNormalEquiv n).toHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The boundary product charts, with the normal coordinate placed at index zero. -/
@[instance_reducible]
public def plCylinderChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) ((𝓡∂ (n + 1)).boundary M × plSignedDepth) :=
  (cylinderModelEquiv n).chartedSpaceComp _

/-- The signed cylinder is PL in its transported Euclidean charts. -/
public theorem hasGroupoid_PLGroupoid_plCylinderChartedSpace
    [HasGroupoid M (PLGroupoid (𝓡∂ (n + 1)))] :
    let := plCylinderChartedSpace (n := n) (M := M)
    HasGroupoid ((𝓡∂ (n + 1)).boundary M × plSignedDepth) (PLGroupoid (𝓡 (n + 1))) := by
  refine (cylinderModelEquiv n).hasGroupoid_PLGroupoid_chartedSpaceComp
    (I := (𝓡 n).prod 𝓘(ℝ)) (I' := 𝓡 (n + 1)) ?_ ?_ _
  · rw [← modelWithCornersSelf_prod]
    exact isPLOn_continuousAffineMap
      (euclideanHalfSpaceBoundaryNormalEquiv n).toContinuousLinearMap.toContinuousAffineMap _
  · rw [← modelWithCornersSelf_prod]
    exact isPLOn_continuousAffineMap
      (euclideanHalfSpaceBoundaryNormalEquiv n).symm.toContinuousLinearMap.toContinuousAffineMap _

/-- A transition that is PL on both closed depth halves is PL on its full domain. -/
public theorem isPLOn_of_signedDepth_halves {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {f : EuclideanSpace ℝ (Fin (n + 1)) → F} {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hpos : IsPLOn f (s ∩ {x | 0 ≤ x.ofLp 0}))
    (hneg : IsPLOn f (s ∩ {x | x.ofLp 0 ≤ 0})) : IsPLOn f s := by
  let depth : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hP : IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ x.ofLp 0} := by
    simpa [depth] using isConvexPolyhedron_setOf_le (-depth).toContinuousAffineMap
  have hQ : IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin (n + 1)) | x.ofLp 0 ≤ 0} :=
    isConvexPolyhedron_setOf_le depth.toContinuousAffineMap
  refine isPLOn_of_inter_of_inter hP hQ (fun x _ => ?_) hpos hneg
  rcases le_total 0 (x.ofLp 0) with hx | hx
  · exact Or.inl hx
  · exact Or.inr hx

/-- The collar cylinder's product charts and transported Euclidean charts agree in the PL sense. -/
public theorem isPLMap_id_plCylinderChartedSpace :
    let := plCylinderChartedSpace (n := n) (M := M)
    IsPLMap ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1))
      (id : ((𝓡∂ (n + 1)).boundary M × plSignedDepth) → _) := by
  let := plCylinderChartedSpace (n := n) (M := M)
  let : ChartedSpace (EuclideanSpace ℝ (Fin n) × ℝ)
      ((𝓡∂ (n + 1)).boundary M × plSignedDepth) := by
    change ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) _
    infer_instance
  rw [← modelWithCornersSelf_prod]
  exact isPLMap_id_chartedSpaceComp_linear (euclideanHalfSpaceBoundaryNormalEquiv n)

/-- The cylinder's transported Euclidean charts can also be read in the product model. -/
public theorem isPLMap_id_plCylinderChartedSpace_symm :
    let := plCylinderChartedSpace (n := n) (M := M)
    IsPLMap (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ))
      (id : ((𝓡∂ (n + 1)).boundary M × plSignedDepth) → _) := by
  let := plCylinderChartedSpace (n := n) (M := M)
  let : ChartedSpace (EuclideanSpace ℝ (Fin n) × ℝ)
      ((𝓡∂ (n + 1)).boundary M × plSignedDepth) := by
    change ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) _
    infer_instance
  rw [← modelWithCornersSelf_prod]
  exact isPLMap_id_chartedSpaceComp_linear_symm (euclideanHalfSpaceBoundaryNormalEquiv n)

/-- The distance into the corresponding collar is piecewise linear across the seam. -/
public theorem isPLOn_unsignedNormalDepth (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsPLOn (fun x : EuclideanSpace ℝ (Fin (n + 1)) => |x.ofLp 0|) s := by
  let depth : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  apply isPLOn_of_signedDepth_halves
  · refine (isPLOn_continuousAffineMap depth.toContinuousAffineMap _).congr ?_
    intro x hx
    simpa [depth] using abs_of_nonneg (show 0 ≤ x.ofLp 0 from hx.2)
  · refine (isPLOn_continuousAffineMap (-depth).toContinuousAffineMap _).congr ?_
    intro x hx
    simpa [depth] using abs_of_nonpos (show x.ofLp 0 ≤ 0 from hx.2)

end TauCeti
