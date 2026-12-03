/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Coordinate integrality at a place

For a basis `b : Module.Basis ι R E` and a ring homomorphism `place : R →+* K` into a seminormed
ring, a vector is coordinate-integral when all its coordinates have image of norm at most one.
At an ultrametric place these vectors form an additive subgroup. When `‖(1 : K)‖ = 1`, they also
form the submodule spanned by the basis over the subring of integral scalars.
-/

public section

open Module

namespace TauCeti

universe u v w

variable {ι : Type u} {E : Type v}

section Local

variable {R : Type*} [Semiring R]

section AddCommMonoid

variable [AddCommMonoid E] [Module R E]

/-- A vector is coordinate-integral under a ring homomorphism into a seminormed ring if all its
coordinates in the given basis have norm at most one. -/
def IsCoordinateIntegralAt {K : Type w} [SeminormedRing K] (place : R →+* K)
    (b : Basis ι R E) (x : E) : Prop :=
  ∀ j, ‖place (b.repr x j)‖ ≤ 1

/-- A vector is coordinate-integral exactly when each coordinate has norm at most one at
`place`. -/
theorem isCoordinateIntegralAt_def {K : Type w} [SeminormedRing K] {place : R →+* K}
    {b : Basis ι R E} {x : E} :
    IsCoordinateIntegralAt place b x ↔ ∀ j, ‖place (b.repr x j)‖ ≤ 1 := Iff.rfl

/-- A basis vector is coordinate-integral at a place into a seminormed ring with `‖1‖ = 1`. -/
@[simp]
theorem isCoordinateIntegralAt_basis {K : Type w} [SeminormedRing K] [NormOneClass K]
    (place : R →+* K) (b : Basis ι R E) (i : ι) : IsCoordinateIntegralAt place b (b i) := by
  classical
  intro j
  rw [b.repr_self_apply]
  split <;> simp

/-- The zero vector is coordinate-integral at every place. -/
@[simp]
theorem isCoordinateIntegralAt_zero {K : Type w} [SeminormedRing K]
    (place : R →+* K) (b : Basis ι R E) : IsCoordinateIntegralAt place b 0 := by
  intro j
  simp

/-- Adding coordinate-integral vectors preserves coordinate integrality at an ultrametric place. -/
theorem IsCoordinateIntegralAt.add {K : Type w} [SeminormedRing K] [IsUltrametricDist K]
    {place : R →+* K} {b : Basis ι R E} {x y : E} (hx : IsCoordinateIntegralAt place b x)
    (hy : IsCoordinateIntegralAt place b y) : IsCoordinateIntegralAt place b (x + y) := by
  intro j
  rw [map_add, Finsupp.add_apply, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx j) (hy j))

/-- Multiplying by a scalar of norm at most one preserves coordinate integrality. -/
theorem IsCoordinateIntegralAt.smul {K : Type w} [SeminormedRing K] {place : R →+* K}
    {b : Basis ι R E} {x : E} {a : R} (hx : IsCoordinateIntegralAt place b x)
    (ha : ‖place a‖ ≤ 1) : IsCoordinateIntegralAt place b (a • x) := by
  intro j
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hx j)).trans ha)

end AddCommMonoid

variable [AddCommGroup E] [Module R E]

/-- Negating a coordinate-integral vector preserves coordinate integrality. -/
theorem IsCoordinateIntegralAt.neg {K : Type w} [SeminormedRing K]
    {place : R →+* K} {b : Basis ι R E} {x : E} (hx : IsCoordinateIntegralAt place b x) :
    IsCoordinateIntegralAt place b (-x) := by
  intro j
  -- Over a semiring, `ι →₀ R` has only additive monoid structure, so cancel in `K`.
  have hneg : place (b.repr (-x) j) = -place (b.repr x j) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add, ← Finsupp.add_apply, ← map_add, neg_add_cancel]
    simp
  rw [hneg, norm_neg]
  exact hx j

/-- Negation leaves the coordinate-integrality condition unchanged. -/
@[simp]
theorem isCoordinateIntegralAt_neg_iff {K : Type w} [SeminormedRing K]
    {place : R →+* K} {b : Basis ι R E} {x : E} :
    IsCoordinateIntegralAt place b (-x) ↔ IsCoordinateIntegralAt place b x :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsCoordinateIntegralAt.neg⟩

/-- The coordinate lattice at an ultrametric place, as an additive subgroup of the ambient space. -/
noncomputable def coordinateIntegralLattice {K : Type w} [SeminormedRing K] [IsUltrametricDist K]
    (place : R →+* K) (b : Basis ι R E) : AddSubgroup E :=
  ⨅ j, (IsUltrametricDist.closedBall_openAddSubgroup K one_pos).toAddSubgroup.comap
    (place.toAddMonoidHom.comp (b.coord j).toAddMonoidHom)

/-- Membership in `coordinateIntegralLattice` is coordinate integrality at `place`. -/
@[simp]
theorem mem_coordinateIntegralLattice {K : Type w} [SeminormedRing K] [IsUltrametricDist K]
    {place : R →+* K} {b : Basis ι R E} {x : E} :
    x ∈ coordinateIntegralLattice place b ↔ IsCoordinateIntegralAt place b x := by
  simp [coordinateIntegralLattice, IsCoordinateIntegralAt, Basis.coord_apply,
    IsUltrametricDist.closedBall_openAddSubgroup]

/-- A scalar integral at `place` preserves membership in the coordinate lattice. -/
theorem smul_mem_coordinateIntegralLattice {K : Type w} [SeminormedRing K] [IsUltrametricDist K]
    {place : R →+* K} {b : Basis ι R E} {x : E} {a : R} (ha : ‖place a‖ ≤ 1)
    (hx : x ∈ coordinateIntegralLattice place b) : a • x ∈ coordinateIntegralLattice place b :=
  mem_coordinateIntegralLattice.mpr ((mem_coordinateIntegralLattice.mp hx).smul ha)

end Local

section IntegralScalars

variable {R : Type*} [Ring R] {K : Type w} [SeminormedRing K] [NormOneClass K]
  [IsUltrametricDist K]

variable [AddCommGroup E] [Module R E]

/-- The coordinate lattice viewed as a module over the subring of integral scalars. -/
noncomputable def coordinateIntegralSubmodule (place : R →+* K) (b : Basis ι R E) :
    Submodule (place.integralScalarSubring) E where
  __ := coordinateIntegralLattice place b
  smul_mem' a _ hx :=
    smul_mem_coordinateIntegralLattice (RingHom.mem_integralScalarSubring.mp a.property) hx

/-- Membership in the coordinate submodule is coordinate integrality at the place. -/
@[simp]
theorem mem_coordinateIntegralSubmodule {place : R →+* K} {b : Basis ι R E} {x : E} :
    x ∈ coordinateIntegralSubmodule place b ↔ IsCoordinateIntegralAt place b x :=
  mem_coordinateIntegralLattice

/-- The local coordinate submodule is spanned over the integral scalars by the basis vectors. -/
theorem coordinateIntegralSubmodule_eq_span (place : R →+* K) (b : Basis ι R E) :
    coordinateIntegralSubmodule place b =
      Submodule.span (place.integralScalarSubring) (Set.range b) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hx' := mem_coordinateIntegralSubmodule.mp hx
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    let a : place.integralScalarSubring :=
      ⟨b.repr x i, RingHom.mem_integralScalarSubring.mpr (hx' i)⟩
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self i))
  · rintro _ ⟨i, rfl⟩
    exact mem_coordinateIntegralSubmodule.mpr (isCoordinateIntegralAt_basis place b i)

end IntegralScalars

end TauCeti
