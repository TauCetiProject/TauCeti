/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Projection.Scalar
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Order
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.UnitalComparison

/-!
# The class of a projection in `K₀`

Let `K` be a star algebra over a commutative star ring `R`, unital or not. A projection `p` of `K`
has a class `[p]` in the group `K₀(K)` defined through the unitization
(`TauCeti.UnitizationKZero.projectionClass`), the class of the `1 × 1` matrix with entry `p`. For a
C⋆-algebra `K` and `R = ℂ` this is its class in the operator `K₀`-group.

Murray–von Neumann equivalent projections have the same class
(`TauCeti.UnitizationKZero.projectionClass_eq_of_star_mul_self_eq`). The class is natural for star
homomorphisms (`TauCeti.UnitizationKZero.map_projectionClass`) and additive on orthogonal
projections (`TauCeti.UnitizationKZero.projectionClass_add`). It is the image of the class `[1]` of
`K₀(R)` under the homomorphism `z ↦ z • p` (`TauCeti.UnitizationKZero.map_smulProjection_one`).
-/

public section

open Algebra Matrix

namespace TauCeti

namespace UnitizationKZero

variable (R : Type*) {K L : Type*} [CommRing R] [StarRing R]
  [NonUnitalRing K] [StarRing K] [Module R K] [IsScalarTower R K K] [SMulCommClass R K K]
  [StarModule R K] [NonUnitalRing L] [StarRing L] [Module R L] [IsScalarTower R L L]
  [SMulCommClass R L L] [StarModule R L] {p q : K}

/-- The class in `K₀(K)` of a projection `p` of a star algebra `K`: the class of the `1 × 1` matrix
with entry `p`. -/
noncomputable def projectionClass (hp : IsStarProjection p) : UnitizationKZero R K :=
  ofProjectionKZero R K <| GrothendieckAddGroup.of <| ProjectionMonoid.mk
    (diagonal fun _ : Fin 1 ↦ p) (isStarProjection_diagonal_iff.2 fun _ ↦ hp)

/-- The class of a projection `p` is the class of the `1 × 1` matrix with entry `p` in the
Grothendieck group of projections. -/
theorem projectionClass_def (hp : IsStarProjection p) :
    projectionClass R hp = ofProjectionKZero R K (GrothendieckAddGroup.of (ProjectionMonoid.mk
      (diagonal fun _ : Fin 1 ↦ p) (isStarProjection_diagonal_iff.2 fun _ ↦ hp))) :=
  (rfl)

/-- In `K₀(K⁺)`, the class of a projection `p` of `K` is the class of the `1 × 1` matrix with entry
`p`, seen as an element of the unitization `K⁺`. -/
theorem coe_projectionClass (hp : IsStarProjection p) :
    (projectionClass R hp : ProjectionKZero (Unitization R K)) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk (diagonal fun _ : Fin 1 ↦ (p : Unitization R K))
        (isStarProjection_diagonal_iff.2 fun _ ↦ hp.inr)) := by
  rw [projectionClass_def, coe_ofProjectionKZero, ProjectionKZero.map_of_mk]
  congr 2
  simp [diagonal_map]

/-- **Murray–von Neumann invariance.** Projections `p = v⋆ v` and `q = v v⋆` have the same class in
`K₀(K)`. -/
theorem projectionClass_eq_of_star_mul_self_eq (hp : IsStarProjection p) (hq : IsStarProjection q)
    {v : K} (hvp : star v * v = p) (hvq : v * star v = q) :
    projectionClass R hp = projectionClass R hq := by
  rw [projectionClass_def, projectionClass_def]
  congr 2
  exact ProjectionMonoid.mk_eq_mk
    ⟨isStarProjection_diagonal_iff.2 fun _ ↦ hp, isStarProjection_diagonal_iff.2 fun _ ↦ hq,
      diagonal fun _ ↦ v, by simp [diagonal_conjTranspose, Pi.star_def, hvp],
      by simp [diagonal_conjTranspose, Pi.star_def, hvq]⟩

/-- The projection `0` has class zero. -/
@[simp]
theorem projectionClass_zero : projectionClass R (.zero K) = 0 := by
  rw [projectionClass_def, (ProjectionMonoid.mk_eq_zero_iff _).2 diagonal_zero, _root_.map_zero,
    _root_.map_zero]

/-- The class of the unit is the order unit `[1]` of `K₀(A)`. -/
theorem projectionClass_one {A : Type*} [Ring A] [StarRing A] [Algebra R A] [StarModule R A] :
    projectionClass R (.one A) = ofProjectionKZero R A (ProjectionKZero.orderUnit A) := by
  rw [projectionClass_def, ProjectionKZero.orderUnit_def]
  congr 3

/-- Star homomorphisms send classes of projections to classes of projections. -/
@[simp]
theorem map_projectionClass (φ : K →⋆ₙₐ[R] L) (hp : IsStarProjection p) :
    map φ (projectionClass R hp) = projectionClass R (hp.map φ) := by
  rw [projectionClass_def, projectionClass_def, map_ofProjectionKZero, ProjectionKZero.map_of_mk]
  congr 3
  simp [diagonal_map]

/-- Unital star homomorphisms preserve the class of the unit. -/
theorem map_projectionClass_one {A B : Type*} [Ring A] [StarRing A] [Algebra R A] [StarModule R A]
    [Ring B] [StarRing B] [Algebra R B] [StarModule R B] (φ : A →⋆ₐ[R] B) :
    map φ.toNonUnitalStarAlgHom (projectionClass R (.one A)) = projectionClass R (.one B) := by
  rw [map_projectionClass]
  congr 1
  simp

/-- The homomorphism `z ↦ z • p` sends the class `[1]` of `K₀(R)` to the class of `p`. -/
theorem map_smulProjection_one (hp : IsStarProjection p) :
    map (hp.smulProjection R) (ofProjectionKZero R R (ProjectionKZero.orderUnit R)) =
      projectionClass R hp := by
  rw [← projectionClass_one, map_projectionClass]
  congr 1
  simp

/-- The class of a sum of orthogonal projections is the sum of their classes. -/
theorem projectionClass_add (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p * q = 0) :
    projectionClass R (hp.add hq h) = projectionClass R hp + projectionClass R hq := by
  have hpq : diagonal (fun _ : Fin 1 ↦ p) * diagonal (fun _ ↦ q) = 0 := by simp [h]
  rw [projectionClass_def, projectionClass_def, projectionClass_def, ← map_add, ← map_add,
    ← ProjectionMonoid.mk_add_of_mul_eq_zero _ _ hpq]
  congr 3
  exact (diagonal_add _ _).symm

end UnitizationKZero

end TauCeti
