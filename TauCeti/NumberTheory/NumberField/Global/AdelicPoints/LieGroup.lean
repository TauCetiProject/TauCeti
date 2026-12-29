/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion.MatrixLieGroup
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Archimedean

/-!
# Lie groups at archimedean places

The points at an infinite place, with their point topology, form a real Lie group
modelled on the Lie algebra of their image in the invertible complex matrices.
The matrix-valued map is a smooth embedding, so smoothness of maps into the
group can be checked on matrices. For any two closed immersions the identity
on points is a diffeomorphism between the resulting manifolds.
Open the scope `TauCeti.GeneralLinear.ClosedImmersion` for the model space instances.
-/

public noncomputable section

open NumberField Matrix
open scoped MatrixGroups Matrix.Norms.Operator ContDiff Manifold

namespace TauCeti.GeneralLinear.ClosedImmersion

open Lie InfinitePlace.Completion

attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {K H : Type*} [Field K] [Semiring H] [HopfAlgebra K H]
  (e : ClosedImmersion K H) (w : InfinitePlace K)

/-- The real Lie algebra of the image of the local points in the complex matrix group. -/
abbrev complexMatrixLieModel :=
  e.matrixLieModel (extensionEmbedding w)

/-- Charts obtained using the embedding of the completion into the complex numbers. -/
@[instance_reducible]
def complexMatrixChartedSpace :
    ChartedSpace (e.complexMatrixLieModel w) (WithConv (H →ₐ[K] w.Completion)) :=
  e.matrixChartedSpace (extensionEmbedding w) (isometry_extensionEmbedding w).isClosedEmbedding

/-- The atlas at infinity uses the closed embedding of the completion into the complex numbers. -/
theorem complexMatrixChartedSpace_def :
    e.complexMatrixChartedSpace w =
      e.matrixChartedSpace (extensionEmbedding w)
        (isometry_extensionEmbedding w).isClosedEmbedding :=
  (rfl)

/-- The local points form a real Lie group for which the matrix map is a smooth immersion. -/
theorem isLieGroupAtlas_complexMatrixChartedSpace :
    IsLieGroupAtlas 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) ℂ)
      (fun g ↦ (e.complexMatrix w g).val) (e.complexMatrixChartedSpace w) := by
  simp only [complexMatrix_eq_map_onPoints]
  exact e.isLieGroupAtlas_matrixChartedSpace _ (isometry_extensionEmbedding w).isClosedEmbedding

/-- The group operations are smooth in the chosen charts. -/
theorem lieGroup_complexMatrixChartedSpace :
    letI := e.complexMatrixChartedSpace w
    LieGroup 𝓘(ℝ, e.complexMatrixLieModel w) ∞ (WithConv (H →ₐ[K] w.Completion)) :=
  (e.isLieGroupAtlas_complexMatrixChartedSpace w).lieGroup

/-- The complex matrix attached to a local point gives a smooth embedding. -/
theorem isSmoothEmbedding_complexMatrix_val :
    letI := e.complexMatrixChartedSpace w
    Manifold.IsSmoothEmbedding 𝓘(ℝ, e.complexMatrixLieModel w)
      𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) ℂ) ∞ (fun g ↦ (e.complexMatrix w g).val) := by
  simp only [complexMatrix_eq_map_onPoints]
  exact e.isSmoothEmbedding_map_onPoints_val _ (isometry_extensionEmbedding w).isClosedEmbedding

section Smoothness

variable {E P M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E P} [TopologicalSpace M] [ChartedSpace P M] {r : ℕ∞ω}
  {f : M → WithConv (H →ₐ[K] w.Completion)} {s : Set M} {x : M}

/-- A map to local points is `C^r` within a set at a point iff its matrix-valued composite is. -/
theorem contMDiffWithinAt_iff_comp_complexMatrix_val (hr : r ≤ ∞) :
    letI := e.complexMatrixChartedSpace w
    ContMDiffWithinAt I 𝓘(ℝ, e.complexMatrixLieModel w) r f s x ↔
      ContMDiffWithinAt I 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) ℂ) r
        (fun y ↦ (e.complexMatrix w (f y)).val) s x := by
  simp only [complexMatrix_eq_map_onPoints]
  exact e.contMDiffWithinAt_iff_comp_map_onPoints_val _
    (isometry_extensionEmbedding w).isClosedEmbedding hr

/-- A map to local points is `C^r` at a point iff its matrix-valued composite is. -/
theorem contMDiffAt_iff_comp_complexMatrix_val (hr : r ≤ ∞) :
    letI := e.complexMatrixChartedSpace w
    ContMDiffAt I 𝓘(ℝ, e.complexMatrixLieModel w) r f x ↔
      ContMDiffAt I 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) ℂ) r
        (fun y ↦ (e.complexMatrix w (f y)).val) x := by
  simp only [complexMatrix_eq_map_onPoints]
  exact e.contMDiffAt_iff_comp_map_onPoints_val _
    (isometry_extensionEmbedding w).isClosedEmbedding hr

/-- A map to local points is `C^r` on a set iff its matrix-valued composite is. -/
theorem contMDiffOn_iff_comp_complexMatrix_val (hr : r ≤ ∞) :
    letI := e.complexMatrixChartedSpace w
    ContMDiffOn I 𝓘(ℝ, e.complexMatrixLieModel w) r f s ↔
      ContMDiffOn I 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) ℂ) r
        (fun y ↦ (e.complexMatrix w (f y)).val) s := by
  simp only [complexMatrix_eq_map_onPoints]
  exact e.contMDiffOn_iff_comp_map_onPoints_val _
    (isometry_extensionEmbedding w).isClosedEmbedding hr

/-- A map to local points is `C^r` iff its matrix-valued composite is. -/
theorem contMDiff_iff_comp_complexMatrix_val (hr : r ≤ ∞) :
    letI := e.complexMatrixChartedSpace w
    ContMDiff I 𝓘(ℝ, e.complexMatrixLieModel w) r f ↔
      ContMDiff I 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) ℂ) r
        (fun y ↦ (e.complexMatrix w (f y)).val) := by
  simp only [complexMatrix_eq_map_onPoints]
  exact e.contMDiff_iff_comp_map_onPoints_val _
    (isometry_extensionEmbedding w).isClosedEmbedding hr

end Smoothness

variable (e' : ClosedImmersion K H)

/-- Changing the closed immersion gives a diffeomorphism that is the identity on points. -/
def complexMatrixDiffeomorph :
    letI := e.complexMatrixChartedSpace w
    letI := e'.complexMatrixChartedSpace w
    WithConv (H →ₐ[K] w.Completion) ≃ₘ⟮𝓘(ℝ, e.complexMatrixLieModel w),
      𝓘(ℝ, e'.complexMatrixLieModel w)⟯ WithConv (H →ₐ[K] w.Completion) :=
  e.matrixDiffeomorph _ (isometry_extensionEmbedding w).isClosedEmbedding e' _
    (isometry_extensionEmbedding w).isClosedEmbedding

@[simp]
theorem complexMatrixDiffeomorph_apply (g : WithConv (H →ₐ[K] w.Completion)) :
    e.complexMatrixDiffeomorph w e' g = g := by
  rw [complexMatrixDiffeomorph, matrixDiffeomorph_apply]

@[simp]
theorem complexMatrixDiffeomorph_symm_apply (g : WithConv (H →ₐ[K] w.Completion)) :
    letI := e.complexMatrixChartedSpace w
    letI := e'.complexMatrixChartedSpace w
    (e.complexMatrixDiffeomorph w e').symm g = g := by
  rw [complexMatrixDiffeomorph, matrixDiffeomorph_symm_apply]

end TauCeti.GeneralLinear.ClosedImmersion
