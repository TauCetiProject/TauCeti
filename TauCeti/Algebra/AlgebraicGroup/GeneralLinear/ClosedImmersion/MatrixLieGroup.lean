/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Subgroup.Transport
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Real Lie groups of points of affine algebraic groups

Let `e` be a closed immersion into a general linear group. If the coefficient ring
`A` embeds as a closed subring of a finite-dimensional real normed algebra `R`,
the `A`-points with their point topology form a smooth real Lie group. The model
space is the Lie algebra of the closed image in the invertible matrices over `R`.
The resulting map to the space of matrices is a smooth embedding.

For real points use `RingHom.id ℝ`. The choice of charts is local to the given
representation, so that different representations can be used on the same group.
-/

public noncomputable section

open Matrix Topology
open scoped MatrixGroups Matrix.Norms.Operator ContDiff Manifold

namespace TauCeti.GeneralLinear.ClosedImmersion

open Lie

attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {K H A R : Type*} [CommRing K] [Semiring H] [HopfAlgebra K H]
  [CommRing A] [Algebra K A] [NormedCommRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  (e : ClosedImmersion K H) (φ : A →+* R)

/-- The real Lie algebra of the image of the `A`-points in the invertible matrices over `R`. -/
abbrev matrixLieModel :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) R))
    ((GeneralLinearGroup.map φ).comp (e.onPoints A)).range).toSubmodule

/-- The normed group structure inherited by the model as a submodule. Caching this instance
locally avoids repeatedly constructing the ambient manifold when elaborating the atlas. -/
local instance matrixLieModelNormedAddCommGroup : NormedAddCommGroup (e.matrixLieModel φ) :=
  inferInstance

variable [TopologicalSpace A] [IsTopologicalRing A] (hφ : IsClosedEmbedding φ)

include hφ in
/-- Transport the closed subgroup atlas along the isomorphism with the image. -/
private theorem exists_isLieGroupAtlas :
    ∃ c : ChartedSpace (e.matrixLieModel φ) (WithConv (H →ₐ[K] A)),
      IsLieGroupAtlas 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) R)
        (fun g ↦ (GeneralLinearGroup.map φ (e.onPoints A g)).val) c := by
  have : T1Space A := hφ.isEmbedding.t1Space
  let ι := (GeneralLinearGroup.map φ).comp (e.onPoints A)
  -- The operator-norm topology is the entrywise one by rfl (Matrix.linftyOpTopologicalSpace_eq).
  -- Thus the closed embedding and the equivalence with the range use the point topology as is.
  have hc : IsClosedEmbedding ι :=
    hφ.generalLinearGroup_map.comp (e.isClosedEmbedding_onPoints A)
  let f : WithConv (H →ₐ[K] A) →ₜ* GL (Fin e.dim) R := ⟨ι, hc.continuous⟩
  refine exists_isLieGroupAtlas_units_of_isClosed (K := ι.range) hc.isClosed_range
    (f.equivRangeOfIsEmbedding hc.isEmbedding) fun x ↦ ?_
  rw [ContinuousMonoidHom.equivRangeOfIsEmbedding_apply]
  rfl

/-- Charts on the point group pulled back from its closed image over `R`. -/
@[instance_reducible]
def matrixChartedSpace : ChartedSpace (e.matrixLieModel φ) (WithConv (H →ₐ[K] A)) :=
  (e.exists_isLieGroupAtlas φ hφ).choose

/-- In these charts the group operations are smooth and the matrix map is an immersion. -/
theorem isLieGroupAtlas_matrixChartedSpace :
    IsLieGroupAtlas 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) R)
      (fun g ↦ (GeneralLinearGroup.map φ (e.onPoints A g)).val) (e.matrixChartedSpace φ hφ) :=
  (e.exists_isLieGroupAtlas φ hφ).choose_spec

/-- The `A`-points with the point topology form a smooth real Lie group. -/
theorem lieGroup_matrixChartedSpace :
    letI := e.matrixChartedSpace φ hφ
    LieGroup 𝓘(ℝ, e.matrixLieModel φ) ∞ (WithConv (H →ₐ[K] A)) :=
  (e.isLieGroupAtlas_matrixChartedSpace φ hφ).lieGroup

/-- The matrix representation on points, with entries mapped along `φ`, is a smooth embedding. -/
theorem isSmoothEmbedding_map_onPoints_val :
    letI := e.matrixChartedSpace φ hφ
    Manifold.IsSmoothEmbedding 𝓘(ℝ, e.matrixLieModel φ) 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) R) ∞
      (fun g ↦ (GeneralLinearGroup.map φ (e.onPoints A g)).val) := by
  let _ := e.matrixChartedSpace φ hφ
  exact ⟨(e.isLieGroupAtlas_matrixChartedSpace φ hφ).isImmersion,
    Units.isOpenEmbedding_val.isEmbedding.comp
      (hφ.isEmbedding.generalLinearGroup_map.comp (e.isEmbedding_onPoints A))⟩

end TauCeti.GeneralLinear.ClosedImmersion
