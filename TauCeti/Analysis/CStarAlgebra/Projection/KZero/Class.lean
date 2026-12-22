/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Projection.Scalar
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Sum
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.UnitalComparison

/-!
# The class of a projection in the operator `K₀`-group

A projection `p` of a C⋆-algebra `K`, unital or not, has a class `[p]` in `K₀(K)`
(`TauCeti.UnitizationKZero.projectionClass`), the class of the `1 × 1` matrix with entry `p`. It is
the image of the generator `[1]` of `K₀(ℂ)` under the homomorphism `z ↦ z p`
(`TauCeti.UnitizationKZero.map_smulProjection_one`), it is natural for star homomorphisms
(`TauCeti.UnitizationKZero.map_projectionClass`), and it is additive on orthogonal projections
(`TauCeti.UnitizationKZero.projectionClass_add`).
-/

public section

open Algebra

namespace TauCeti

namespace UnitizationKZero

variable {K : Type*} [NonUnitalCStarAlgebra K] {p q : K}

private theorem map_smulProjection_matrix_one (hp : IsStarProjection p) :
    (1 : Matrix (Fin 1) (Fin 1) ℂ).map (smulProjection ℂ hp) = Matrix.of fun _ _ ↦ p := by
  ext i j
  simp [Subsingleton.elim i j]

/-- The class in `K₀(K)` of a projection of a C⋆-algebra `K`: the class of the `1 × 1` matrix with
entry `p`. -/
noncomputable def projectionClass (hp : IsStarProjection p) : UnitizationKZero ℂ K :=
  ofProjectionKZero ℂ K <| GrothendieckAddGroup.of <| ProjectionMonoid.mk
    (Matrix.of fun _ _ : Fin 1 ↦ p) <| map_smulProjection_matrix_one hp ▸
      (IsStarProjection.one _).matrix_map (NonUnitalStarRingHom.ofClass (smulProjection ℂ hp))

/-- The class of a projection `p` is the class of the `1 × 1` matrix with entry `p` in the
Grothendieck group of projections. -/
theorem projectionClass_def (hp : IsStarProjection p)
    (hp' : IsStarProjection (Matrix.of fun _ _ : Fin 1 ↦ p)) :
    projectionClass hp =
      ofProjectionKZero ℂ K (GrothendieckAddGroup.of (ProjectionMonoid.mk _ hp')) :=
  (rfl)

/-- The homomorphism `z ↦ z p` sends the generator `[1]` of `K₀(ℂ)` to the class of `p`. -/
theorem map_smulProjection_one (hp : IsStarProjection p) :
    map (smulProjection ℂ hp) (ofProjectionKZero ℂ ℂ (GrothendieckAddGroup.of
      (ProjectionMonoid.mk (1 : Matrix (Fin 1) (Fin 1) ℂ) (.one _)))) = projectionClass hp := by
  rw [map_ofProjectionKZero, ProjectionKZero.map_of_mk, projectionClass]
  congr 3
  exact map_smulProjection_matrix_one hp

/-- Star homomorphisms send classes of projections to classes of projections. -/
@[simp]
theorem map_projectionClass {L : Type*} [NonUnitalCStarAlgebra L] (φ : K →⋆ₙₐ[ℂ] L)
    (hp : IsStarProjection p) : map φ (projectionClass hp) = projectionClass (hp.map φ) := by
  rw [← map_smulProjection_one, map_map, ← map_smulProjection_one]
  congr 2
  ext z
  simp

/-- The class of a sum of orthogonal projections is the sum of their classes. -/
theorem projectionClass_add (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : IsStarProjection (p + q)) (h : p * q = 0) :
    projectionClass hpq = projectionClass hp + projectionClass hq := by
  rw [← map_smulProjection_one, map_eq_add_of_orthogonal (φ := smulProjection ℂ hp)
    (ψ := smulProjection ℂ hq) (by simp) (by simp [smul_mul_smul_comm, h]), add_apply,
    map_smulProjection_one, map_smulProjection_one]

end UnitizationKZero

end TauCeti
