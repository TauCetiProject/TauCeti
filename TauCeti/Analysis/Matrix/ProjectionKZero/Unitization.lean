/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Matrix.ProjectionKZero.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.ProjectionClass

/-!
# Scalar ranks and nonunital K₀

For a star algebra over `ℝ` or `ℂ`, `TauCeti.ProjectionKZero.rankAddEquiv` identifies
the augmentation of a projection class with the rank of its scalar part. When the scalar
ranks agree, padding the projections into opposite corners and conjugating the first by
a scalar unitary makes their scalar parts equal. This follows from
`TauCeti.hasProjectionCancellation_rclike` and
`TauCeti.UnitizationKZero.of_mk_sub_of_mk_mem_iff_exists_unitary_conj_scalar_parts_eq`.

For `𝕜 = ℝ` or `ℂ` itself, the isomorphism of `K₀(𝕜)` with `ℤ` by the rank sends the class of the
unit to `1` (`TauCeti.UnitizationKZero.rankAddEquiv_unitalEquiv_projectionClass_one`).

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed. (1998), §§5.4–5.5.
-/

public section

open Algebra Matrix

namespace TauCeti.UnitizationKZero

variable {𝕜 A m n : Type*} [RCLike 𝕜] [NonUnitalSemiring A] [StarRing A] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarModule 𝕜 A] [Fintype m] [Fintype n]
  {p : Matrix m m (Unitization 𝕜 A)} {q : Matrix n n (Unitization 𝕜 A)}

/-- A difference of projection classes over the unitization lies in `K₀(A)` exactly when
the scalar parts have equal rank. -/
theorem of_mk_sub_of_mk_mem_iff_scalar_rank_eq (hp : IsStarProjection p)
    (hq : IsStarProjection q) :
    GrothendieckAddGroup.of (ProjectionMonoid.mk p hp) -
        GrothendieckAddGroup.of (ProjectionMonoid.mk q hq) ∈ UnitizationKZero 𝕜 A ↔
      (p.map (Unitization.fstStarAlgHom 𝕜 A)).rank =
        (q.map (Unitization.fstStarAlgHom 𝕜 A)).rank := by
  rw [mem_iff, map_sub, sub_eq_zero, ← (ProjectionKZero.rankAddEquiv 𝕜).injective.eq_iff]
  simp only [augmentation_def, ProjectionKZero.map_of_mk, ProjectionKZero.rankAddEquiv_of_mk,
    Nat.cast_inj, NonUnitalStarRingHom.coe_ofClass]

-- Not `@[simp]`: `unitalEquiv_apply` is a simp lemma, so the left-hand side is not in simp normal
-- form.
/-- **Normalization of the rank on `K₀(𝕜)`.** For `𝕜 = ℝ` or `ℂ` and `K₀(𝕜)` defined through the
unitization over a commutative star ring `R`, the class of the unit has rank one. -/
theorem rankAddEquiv_unitalEquiv_projectionClass_one (R 𝕜 : Type*) [RCLike 𝕜] [CommRing R]
    [StarRing R] [Algebra R 𝕜] [StarModule R 𝕜] :
    ProjectionKZero.rankAddEquiv 𝕜 (unitalEquiv R 𝕜 (projectionClass R (.one 𝕜))) = 1 := by
  rw [projectionClass_one, unitalEquiv_ofProjectionKZero, ProjectionKZero.orderUnit_def,
    ProjectionKZero.rankAddEquiv_of_mk_one, Nat.cast_one]

end TauCeti.UnitizationKZero
