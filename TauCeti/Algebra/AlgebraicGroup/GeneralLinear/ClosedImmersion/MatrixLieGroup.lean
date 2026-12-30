/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Subgroup.Transport
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Real Lie groups of points of affine algebraic groups

Let `e` be a closed immersion into a general linear group. If the coefficient ring
`A` embeds as a closed subring of a finite-dimensional real normed algebra `R`,
the `A`-points with their point topology form a smooth real Lie group. The algebra `R`
need not be commutative. The model space is the Lie algebra of the closed image in the
invertible matrices over `R`.
The map to matrices is a smooth embedding, so it detects smoothness of maps to the group.
Changing the closed immersion or the coefficient embedding gives a diffeomorphic atlas.

For real points use `RingHom.id ℝ`. The choice of charts is local to the given
representation, so that different representations can be used on the same group.
Open the scope `TauCeti.GeneralLinear.ClosedImmersion` to use the cached normed group
instance for the model space.
-/

public noncomputable section

open Matrix Topology
open scoped MatrixGroups Matrix.Norms.Operator ContDiff Manifold

namespace TauCeti.GeneralLinear.ClosedImmersion

open Lie

attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {K H A R : Type*} [CommRing K] [Semiring H] [HopfAlgebra K H]
  [CommRing A] [Algebra K A] [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  (e : ClosedImmersion K H) (φ : A →+* R)

/-- The real Lie algebra of the image of the `A`-points in the invertible matrices over `R`. -/
abbrev matrixLieModel :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) R))
    ((Units.map φ.mapMatrix.toMonoidHom).comp (e.onPoints A)).range).toSubmodule

/-- The normed group structure inherited by the model as a submodule. Caching this instance
in the closed immersion scope avoids rebuilding the ambient manifold during elaboration. -/
scoped instance matrixLieModelNormedAddCommGroup : NormedAddCommGroup (e.matrixLieModel φ) :=
  inferInstance

variable [TopologicalSpace A] [IsTopologicalRing A] (hφ : IsClosedEmbedding φ)

include hφ in
/-- Transport the closed subgroup atlas along the isomorphism with the image. -/
private theorem exists_isLieGroupAtlas :
    ∃ c : ChartedSpace (e.matrixLieModel φ) (WithConv (H →ₐ[K] A)),
      IsLieGroupAtlas 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) R)
        (fun g ↦ φ.mapMatrix (e.onPoints A g).val) c := by
  have : T1Space A := hφ.isEmbedding.t1Space
  let ι := (Units.map φ.mapMatrix.toMonoidHom).comp (e.onPoints A)
  -- The operator-norm topology is the entrywise one by rfl (Matrix.linftyOpTopologicalSpace_eq).
  -- Thus the closed embedding and the equivalence with the range use the point topology as is.
  have hu : IsClosedEmbedding (Units.map (φ.mapMatrix (m := Fin e.dim)).toMonoidHom) :=
    hφ.matrix_map.units_map
  have hc : IsClosedEmbedding ι := hu.comp (e.isClosedEmbedding_onPoints A)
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
      (fun g ↦ φ.mapMatrix (e.onPoints A g).val) (e.matrixChartedSpace φ hφ) :=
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
      (fun g ↦ φ.mapMatrix (e.onPoints A g).val) := by
  let _ := e.matrixChartedSpace φ hφ
  have hu : IsEmbedding (Units.map (φ.mapMatrix (m := Fin e.dim)).toMonoidHom) :=
    hφ.isEmbedding.matrix_map.units_map
  exact ⟨(e.isLieGroupAtlas_matrixChartedSpace φ hφ).isImmersion,
    Units.isOpenEmbedding_val.isEmbedding.comp (hu.comp (e.isEmbedding_onPoints A))⟩

section Smoothness

variable {E P M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E P} [TopologicalSpace M] [ChartedSpace P M] {r : ℕ∞ω}
  {f : M → WithConv (H →ₐ[K] A)} {s : Set M} {x : M}

/-- A map to the `A`-points is `C^r` within a set at a point iff its matrix-valued composite is. -/
theorem contMDiffWithinAt_iff_comp_map_onPoints_val (hr : r ≤ ∞) :
    letI := e.matrixChartedSpace φ hφ
    ContMDiffWithinAt I 𝓘(ℝ, e.matrixLieModel φ) r f s x ↔
      ContMDiffWithinAt I 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) R) r
        (fun y ↦ φ.mapMatrix (e.onPoints A (f y)).val) s x :=
  letI := e.matrixChartedSpace φ hφ
  ((e.isSmoothEmbedding_map_onPoints_val φ hφ).of_le hr).contMDiffWithinAt_iff_comp

/-- A map to the `A`-points is `C^r` at a point iff its matrix-valued composite is. -/
theorem contMDiffAt_iff_comp_map_onPoints_val (hr : r ≤ ∞) :
    letI := e.matrixChartedSpace φ hφ
    ContMDiffAt I 𝓘(ℝ, e.matrixLieModel φ) r f x ↔
      ContMDiffAt I 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) R) r
        (fun y ↦ φ.mapMatrix (e.onPoints A (f y)).val) x :=
  letI := e.matrixChartedSpace φ hφ
  ((e.isSmoothEmbedding_map_onPoints_val φ hφ).of_le hr).contMDiffAt_iff_comp

/-- A map to the `A`-points is `C^r` on a set iff its matrix-valued composite is. -/
theorem contMDiffOn_iff_comp_map_onPoints_val (hr : r ≤ ∞) :
    letI := e.matrixChartedSpace φ hφ
    ContMDiffOn I 𝓘(ℝ, e.matrixLieModel φ) r f s ↔
      ContMDiffOn I 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) R) r
        (fun y ↦ φ.mapMatrix (e.onPoints A (f y)).val) s :=
  letI := e.matrixChartedSpace φ hφ
  ((e.isSmoothEmbedding_map_onPoints_val φ hφ).of_le hr).contMDiffOn_iff_comp

/-- A map to the `A`-points is `C^r` iff its matrix-valued composite is. -/
theorem contMDiff_iff_comp_map_onPoints_val (hr : r ≤ ∞) :
    letI := e.matrixChartedSpace φ hφ
    ContMDiff I 𝓘(ℝ, e.matrixLieModel φ) r f ↔
      ContMDiff I 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) R) r
        (fun y ↦ φ.mapMatrix (e.onPoints A (f y)).val) :=
  letI := e.matrixChartedSpace φ hφ
  ((e.isSmoothEmbedding_map_onPoints_val φ hφ).of_le hr).contMDiff_iff_comp

end Smoothness

variable {R' : Type*} [NormedRing R'] [NormedAlgebra ℝ R'] [FiniteDimensional ℝ R']
  (e' : ClosedImmersion K H) (φ' : A →+* R') (hφ' : IsClosedEmbedding φ')

/-- The identity on points is a diffeomorphism when either the closed immersion or the
closed embedding of the coefficient ring changes. -/
def matrixDiffeomorph :
    letI := e.matrixChartedSpace φ hφ
    letI := e'.matrixChartedSpace φ' hφ'
    WithConv (H →ₐ[K] A) ≃ₘ⟮𝓘(ℝ, e.matrixLieModel φ),
      𝓘(ℝ, e'.matrixLieModel φ')⟯ WithConv (H →ₐ[K] A) :=
  letI := e.matrixChartedSpace φ hφ
  letI := e'.matrixChartedSpace φ' hφ'
  letI := e.lieGroup_matrixChartedSpace φ hφ
  letI := e'.lieGroup_matrixChartedSpace φ' hφ'
  (ContinuousMulEquiv.refl _).toDiffeomorph _ _

@[simp]
theorem matrixDiffeomorph_apply (g : WithConv (H →ₐ[K] A)) :
    e.matrixDiffeomorph φ hφ e' φ' hφ' g = g := by
  let _ := e.matrixChartedSpace φ hφ
  let _ := e'.matrixChartedSpace φ' hφ'
  let _ := e.lieGroup_matrixChartedSpace φ hφ
  let _ := e'.lieGroup_matrixChartedSpace φ' hφ'
  rw [matrixDiffeomorph, ContinuousMulEquiv.coe_toDiffeomorph]
  rfl

@[simp]
theorem matrixDiffeomorph_symm_apply (g : WithConv (H →ₐ[K] A)) :
    letI := e.matrixChartedSpace φ hφ
    letI := e'.matrixChartedSpace φ' hφ'
    (e.matrixDiffeomorph φ hφ e' φ' hφ').symm g = g := by
  let _ := e.matrixChartedSpace φ hφ
  let _ := e'.matrixChartedSpace φ' hφ'
  let _ := e.lieGroup_matrixChartedSpace φ hφ
  let _ := e'.lieGroup_matrixChartedSpace φ' hφ'
  rw [matrixDiffeomorph, ContinuousMulEquiv.coe_toDiffeomorph_symm]
  rfl

end TauCeti.GeneralLinear.ClosedImmersion
