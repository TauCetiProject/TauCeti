/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Instances.Icc.Product
public import TauCeti.Geometry.Manifold.Orientation.Euclidean.Basic
public import TauCeti.LowDimTopology.Surface.Basic
public import TauCeti.Topology.CWComplex.Classical.ClosedBall
public import TauCeti.Topology.CWComplex.Classical.Product
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Product
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.ClosedAnnulus

/-!
# The closed annulus as a surface

The closed annulus is the product `Circle × [1, 2]` with the half-plane charts of
`ModelWithCorners.prodIccBandChartedSpace`. The map `(z, t) ↦ t z` embeds it in the plane, so its
interior, embedded as an open subset by invariance of domain, inherits the standard orientation of
the plane. This file records the annulus with this orientation and with no punctures as a surface in
the sense of `TauCeti.PuncturedSurface`. Its boundary consists of the two circles at the heights `1`
and `2`, and its Euler characteristic is `0`.

## Main definitions

* `TauCeti.annulusEmbedding`: the embedding `(z, t) ↦ t z` of the annulus in the plane.
* `TauCeti.annulusOrientation`: the orientation of the annulus induced from the plane.
* `TauCeti.PuncturedSurface.annulus`: the closed annulus as a surface without punctures.

## Main results

* `TauCeti.boundary_annulus`: the boundary of the annulus consists of its two end circles.
* `TauCeti.eulerChar_annulus`: the annulus has Euler characteristic `0`.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press, 2012,
  Section 1.1.
-/

public section

noncomputable section

open Set

open scoped Manifold Fact.Manifold

namespace TauCeti

/-- The interval `[1, 2]` is nondegenerate. -/
local instance fact_one_lt_two : Fact ((1 : ℝ) < 2) := ⟨one_lt_two⟩

/-- The closed annulus `Circle × [1, 2]`. -/
local notation "𝔸" => Circle × Icc (1 : ℝ) 2

/-- The half-plane charts of the closed annulus. -/
@[instance_reducible]
def annulusChartedSpace : ChartedSpace (EuclideanHalfSpace 2) 𝔸 :=
  (𝓡 1).prodIccBandChartedSpace Circle finrank_euclideanSpace_fin 1 2

theorem annulusChartedSpace_def :
    annulusChartedSpace = (𝓡 1).prodIccBandChartedSpace Circle finrank_euclideanSpace_fin 1 2 :=
  (rfl)

attribute [local instance] annulusChartedSpace

/-- The boundary of the annulus consists of its two end circles. -/
theorem boundary_annulus : (𝓡∂ 2).boundary 𝔸 = univ ×ˢ {⊥, ⊤} :=
  (𝓡 1).boundary_prodIccBand Circle finrank_euclideanSpace_fin 1 2

/-- The annulus has Euler characteristic `0`. -/
@[simp]
theorem eulerChar_annulus : eulerChar 𝔸 = 0 := by
  rw [eulerChar_prod, eulerChar_circle, zero_mul]

/-- The embedding `(z, t) ↦ t z` of the annulus in the plane, the inverse of the polar coordinates
`Complex.closedAnnulusHomeomorph`. -/
def annulusEmbedding (x : 𝔸) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr ((Complex.closedAnnulusHomeomorph one_pos).symm x : ℂ)

@[simp]
theorem annulusEmbedding_apply (x : 𝔸) :
    annulusEmbedding x = Complex.orthonormalBasisOneI.repr ((x.2 : ℝ) • (x.1 : ℂ)) := by
  rw [annulusEmbedding, Complex.coe_closedAnnulusHomeomorph_symm_apply]

/-- The embedding of the annulus in the plane is continuous. -/
theorem continuous_annulusEmbedding : Continuous annulusEmbedding :=
  Complex.orthonormalBasisOneI.repr.continuous.comp
    (continuous_subtypeVal.comp (Complex.closedAnnulusHomeomorph one_pos).symm.continuous)

/-- The embedding of the annulus in the plane is injective. -/
theorem annulusEmbedding_injective : Function.Injective annulusEmbedding :=
  Complex.orthonormalBasisOneI.repr.injective.comp
    (Subtype.val_injective.comp (Complex.closedAnnulusHomeomorph one_pos).symm.injective)

/-- The interior of the annulus is embedded in the plane as an open subset. -/
theorem isOpenEmbedding_annulusEmbedding_interior :
    Topology.IsOpenEmbedding fun x : (𝓡∂ 2).interior 𝔸 ↦ annulusEmbedding x :=
  Continuous.isOpenEmbedding_of_injective (E := EuclideanSpace ℝ (Fin 2))
    (F := EuclideanSpace ℝ (Fin 2)) (continuous_annulusEmbedding.comp continuous_subtypeVal)
    (annulusEmbedding_injective.comp Subtype.val_injective) rfl

/-- The orientation of the annulus induced from the standard orientation of the plane by the
embedding `(z, t) ↦ t z`. -/
def annulusOrientation :
    HomologicalOrientation ((𝓡∂ 2).interior 𝔸) (EuclideanSpace ℝ (Fin 2)) 2 :=
  ((Manifold.Orientation.euclideanSpace 2).toHomologicalOrientation
    finrank_euclideanSpace_fin).comap isOpenEmbedding_annulusEmbedding_interior

theorem annulusOrientation_def :
    annulusOrientation = ((Manifold.Orientation.euclideanSpace 2).toHomologicalOrientation
      finrank_euclideanSpace_fin).comap isOpenEmbedding_annulusEmbedding_interior :=
  (rfl)

/-- The annulus is a compact connected surface. -/
theorem isCompactConnectedSurface_annulus : IsCompactConnectedSurface 𝔸 :=
  have : ConnectedSpace (Icc (1 : ℝ) 2) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc one_le_two)
  isCompactConnectedSurface 𝔸

namespace PuncturedSurface

/-- **The closed annulus** as a surface without punctures. -/
def annulus : PuncturedSurface 𝔸 where
  isCompactConnectedSurface := isCompactConnectedSurface_annulus
  orientation := annulusOrientation
  punctures := ∅
  punctures_subset_interior := by simp

@[simp]
theorem orientation_annulus : annulus.orientation = annulusOrientation :=
  (rfl)

@[simp]
theorem punctures_annulus : annulus.punctures = ∅ :=
  (rfl)

@[simp]
theorem numPunctures_annulus : annulus.numPunctures = 0 := by
  rw [numPunctures_def, punctures_annulus, Finset.card_empty]

/-- The boundary of the annulus, as a surface, consists of its two end circles. -/
theorem image_boundary_annulus :
    Subtype.val '' (𝓡∂ 2).boundary annulus.carrier = (univ ×ˢ {⊥, ⊤} : Set 𝔸) := by
  rw [annulus.image_boundary_carrier, boundary_annulus]

end PuncturedSurface

end TauCeti
