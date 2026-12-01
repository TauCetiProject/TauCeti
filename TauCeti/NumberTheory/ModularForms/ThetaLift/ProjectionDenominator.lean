/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Field.UnitBall
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Coordinate integrality and projection denominators

A basis `b : Module.Basis ι R E` determines an integral model of a module `E`. For any ring
homomorphism `place : R →+* K` into a seminormed ring `K`, a vector is
coordinate-integral at `place` (`TauCeti.ThetaLift.IsCoordinateIntegralAt`) when every coordinate
has norm at most one. When `K` is ultrametric, the coordinate-integral vectors form an additive
subgroup `TauCeti.ThetaLift.coordinateIntegralLattice` and a submodule
`TauCeti.ThetaLift.coordinateIntegralSubmodule` over the ring of integral scalars. A vector is
globally coordinate-integral at a prime `p` (`TauCeti.ThetaLift.IsCoordinateIntegralEverywhere`)
if it is coordinate-integral at every complex embedding `ℂ →+* ℂ_[p]`.

For a finite-dimensional subspace `Z` of a complex inner product space `E`, an ultrametric place
`place : ℂ →+* K`, a rank factor `r`, an admissible subspace `admissible`, and a real budget `β`,
the predicate `TauCeti.ThetaLift.DenominatorLe` asserts the existence of an endomorphism `Λ` of `Z`
whose determinant at `place` satisfies `exp(-(finrank ℂ Z * r) * β) ≤ ‖place (det Λ)‖` and which
maps the orthogonal projection `Z.orthogonalProjectionOnto y` of every locally integral vector
`y ∈ admissible` into the local coordinate lattice with integral pairings against every globally
coordinate-integral vector.

## Main declarations

* `TauCeti.ThetaLift.IsCoordinateIntegralAt`: coordinate norm bound at a place.
* `TauCeti.ThetaLift.coordinateIntegralLattice`: the local coordinate lattice as an `AddSubgroup`.
* `TauCeti.ThetaLift.coordinateIntegralSubmodule`: the lattice over the ring of integral scalars.
* `TauCeti.ThetaLift.IsCoordinateIntegralEverywhere`: global coordinate integrality at a prime `p`.
* `TauCeti.ThetaLift.DenominatorLe`: determinant-controlled denominator bound for orthogonal
  projection onto a finite-dimensional subspace.
* `TauCeti.ThetaLift.denominatorLe_bot`, `TauCeti.ThetaLift.denominatorLe_top_zero`,
  `TauCeti.ThetaLift.DenominatorLe.mono_beta`, `TauCeti.ThetaLift.DenominatorLe.mono_rank`,
  `TauCeti.ThetaLift.DenominatorLe.restrict_admissible`,
  `TauCeti.ThetaLift.DenominatorLe.sup_of_orthogonal`: structural API for `DenominatorLe`,
  including closure under orthogonal direct sums.

## References

* L. Sernau, `lsernau/grh-lean` at commit `72fead1`, `New/OneLift/TestedForms.lean`
  (`New.Selmer.DenominatorLe`).
-/

public section

open scoped InnerProductSpace

open Module

namespace TauCeti.ThetaLift

universe u v w

section CoordinateIntegrality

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

/-- A basis vector is coordinate-integral at any place. -/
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
  have ha' : place a ∈ Subsemigroup.unitClosedBall K := mem_closedBall_zero_iff.mpr ha
  have hx' : place (b.repr x j) ∈ Subsemigroup.unitClosedBall K :=
    mem_closedBall_zero_iff.mpr (hx j)
  exact mem_closedBall_zero_iff.mp (mul_mem ha' hx')

end AddCommMonoid

variable [AddCommGroup E] [Module R E]

/-- Negating a coordinate-integral vector preserves coordinate integrality. -/
theorem IsCoordinateIntegralAt.neg {K : Type w} [SeminormedRing K]
    {place : R →+* K} {b : Basis ι R E} {x : E} (hx : IsCoordinateIntegralAt place b x) :
    IsCoordinateIntegralAt place b (-x) := by
  intro j
  have hneg : place (b.repr (-x) j) = -place (b.repr x j) :=
    map_neg (place.toAddMonoidHom.comp (b.coord j).toAddMonoidHom) x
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

/-- The subring of scalars whose images at `place` have norm at most one. -/
def integralScalarSubring (place : R →+* K) : Subring R :=
  (Subring.unitClosedBall K).comap place

/-- An integral scalar is one whose image at the place has norm at most one. -/
@[simp]
theorem mem_integralScalarSubring {place : R →+* K} {a : R} :
    a ∈ integralScalarSubring place ↔ ‖place a‖ ≤ 1 :=
  Subring.mem_unitClosedBall

variable [AddCommGroup E] [Module R E]

/-- The coordinate lattice viewed as a module over the subring of integral scalars. -/
noncomputable def coordinateIntegralSubmodule (place : R →+* K) (b : Basis ι R E) :
    Submodule (integralScalarSubring place) E where
  __ := coordinateIntegralLattice place b
  smul_mem' a _ hx :=
    smul_mem_coordinateIntegralLattice (mem_integralScalarSubring.mp a.property) hx

/-- Membership in the coordinate submodule is coordinate integrality at the place. -/
@[simp]
theorem mem_coordinateIntegralSubmodule {place : R →+* K} {b : Basis ι R E} {x : E} :
    x ∈ coordinateIntegralSubmodule place b ↔ IsCoordinateIntegralAt place b x :=
  mem_coordinateIntegralLattice

/-- The local coordinate submodule is spanned over the integral scalars by the basis vectors. -/
theorem coordinateIntegralSubmodule_eq_span (place : R →+* K) (b : Basis ι R E) :
    coordinateIntegralSubmodule place b =
      Submodule.span (integralScalarSubring place) (Set.range b) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hx' := mem_coordinateIntegralSubmodule.mp hx
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    let a : integralScalarSubring place := ⟨b.repr x i, mem_integralScalarSubring.mpr (hx' i)⟩
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self i))
  · rintro _ ⟨i, rfl⟩
    exact mem_coordinateIntegralSubmodule.mpr (isCoordinateIntegralAt_basis place b i)

end IntegralScalars

section Global

variable [AddCommMonoid E] [Module ℂ E]

/-- Global coordinate integrality at a prime `p` means coordinate integrality under every complex
embedding into `ℂ_[p]`. -/
def IsCoordinateIntegralEverywhere (p : ℕ) [Fact p.Prime] (b : Basis ι ℂ E) (x : E) : Prop :=
  ∀ place : ℂ →+* ℂ_[p], IsCoordinateIntegralAt place b x

/-- Global coordinate integrality is equivalent to integrality at every place over `p`. -/
theorem isCoordinateIntegralEverywhere_def {p : ℕ} [Fact p.Prime] {b : Basis ι ℂ E} {x : E} :
    IsCoordinateIntegralEverywhere p b x ↔
      ∀ place : ℂ →+* ℂ_[p], IsCoordinateIntegralAt place b x := Iff.rfl

/-- Every basis vector is coordinate-integral at every place. -/
@[simp]
theorem isCoordinateIntegralEverywhere_basis (p : ℕ) [Fact p.Prime] (b : Basis ι ℂ E) (i : ι) :
    IsCoordinateIntegralEverywhere p b (b i) :=
  fun place ↦ isCoordinateIntegralAt_basis place b i

variable {p : ℕ} [Fact p.Prime] {b : Basis ι ℂ E} {x y : E}

/-- Global coordinate integrality implies coordinate integrality at each chosen place. -/
theorem IsCoordinateIntegralEverywhere.at_place (hx : IsCoordinateIntegralEverywhere p b x)
    (place : ℂ →+* ℂ_[p]) : IsCoordinateIntegralAt place b x :=
  isCoordinateIntegralEverywhere_def.mp hx place

/-- The zero vector is globally coordinate-integral. -/
@[simp]
theorem isCoordinateIntegralEverywhere_zero (p : ℕ) [Fact p.Prime] (b : Basis ι ℂ E) :
    IsCoordinateIntegralEverywhere p b 0 :=
  fun place ↦ isCoordinateIntegralAt_zero place b

/-- Global coordinate integrality is preserved by addition. -/
theorem IsCoordinateIntegralEverywhere.add (hx : IsCoordinateIntegralEverywhere p b x)
    (hy : IsCoordinateIntegralEverywhere p b y) : IsCoordinateIntegralEverywhere p b (x + y) :=
  fun place ↦ (hx place).add (hy place)

/-- A scalar integral at every place over `p` preserves global coordinate integrality. -/
theorem IsCoordinateIntegralEverywhere.smul (hx : IsCoordinateIntegralEverywhere p b x)
    {a : ℂ} (ha : ∀ place : ℂ →+* ℂ_[p], ‖place a‖ ≤ 1) :
    IsCoordinateIntegralEverywhere p b (a • x) :=
  fun place ↦ (hx place).smul (ha place)

end Global

/-- Global coordinate integrality is preserved by negation. -/
theorem IsCoordinateIntegralEverywhere.neg [AddCommGroup E] [Module ℂ E] {p : ℕ} [Fact p.Prime]
    {b : Basis ι ℂ E} {x : E} (hx : IsCoordinateIntegralEverywhere p b x) :
    IsCoordinateIntegralEverywhere p b (-x) :=
  fun place ↦ (hx place).neg

/-- Negation leaves the global coordinate-integrality condition unchanged. -/
@[simp]
theorem isCoordinateIntegralEverywhere_neg_iff [AddCommGroup E] [Module ℂ E] {p : ℕ}
    [Fact p.Prime] {b : Basis ι ℂ E} {x : E} :
    IsCoordinateIntegralEverywhere p b (-x) ↔ IsCoordinateIntegralEverywhere p b x := by
  simp only [isCoordinateIntegralEverywhere_def, isCoordinateIntegralAt_neg_iff]

end CoordinateIntegrality

section Denominator

variable {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The projection to `Z` has denominator at most `β` at `place` if some endomorphism `Λ` of `Z`
has determinant norm at least `exp(-(finrank ℂ Z * r) * β)` and clears the projection denominators
on `admissible`, with integral pairings against every globally integral vector. -/
def DenominatorLe (p : ℕ) [Fact p.Prime] {K : Type w} [SeminormedRing K] [IsUltrametricDist K]
    (place : ℂ →+* K) (b : Basis ι ℂ E) (Z : Submodule ℂ E) [FiniteDimensional ℂ Z]
    (admissible : Submodule ℂ E) (r : ℕ) (β : ℝ) : Prop :=
  ∃ Λ : Module.End ℂ Z,
    Real.exp (-((Module.finrank ℂ Z * r : ℕ) : ℝ) * β) ≤ ‖place (LinearMap.det Λ)‖ ∧
    ∀ y ∈ coordinateIntegralLattice place b, y ∈ admissible →
      ((Λ (Z.orthogonalProjectionOnto y) : Z) : E) ∈ coordinateIntegralLattice place b ∧
      ∀ y', IsCoordinateIntegralEverywhere p b y' →
        ‖place ⟪y', ((Λ (Z.orthogonalProjectionOnto y) : Z) : E)⟫_ℂ‖ ≤ 1

/-- A denominator bound is equivalent to the existence of a denominator-clearing endomorphism
with the required determinant bound and integral pairings on `admissible`. -/
theorem denominatorLe_def {p : ℕ} [Fact p.Prime] {K : Type w}
    [SeminormedRing K] [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E}
    {Z : Submodule ℂ E} [FiniteDimensional ℂ Z] {admissible : Submodule ℂ E} {r : ℕ} {β : ℝ} :
    DenominatorLe p place b Z admissible r β ↔
      ∃ Λ : Module.End ℂ Z,
        Real.exp (-((Module.finrank ℂ Z * r : ℕ) : ℝ) * β) ≤ ‖place (LinearMap.det Λ)‖ ∧
        ∀ y ∈ coordinateIntegralLattice place b, y ∈ admissible →
          ((Λ (Z.orthogonalProjectionOnto y) : Z) : E) ∈ coordinateIntegralLattice place b ∧
          ∀ y', IsCoordinateIntegralEverywhere p b y' →
            ‖place ⟪y', ((Λ (Z.orthogonalProjectionOnto y) : Z) : E)⟫_ℂ‖ ≤ 1 := Iff.rfl

/-- A denominator bound for the zero subspace holds exactly when the norm of one is at least one.
Every endomorphism of the zero space has determinant one. -/
@[simp]
theorem denominatorLe_bot (p : ℕ) [Fact p.Prime] {K : Type w} [SeminormedRing K]
    [IsUltrametricDist K] (place : ℂ →+* K) (b : Basis ι ℂ E) (admissible : Submodule ℂ E)
    (r : ℕ) (β : ℝ) :
    DenominatorLe p place b ⊥ admissible r β ↔ 1 ≤ ‖(1 : K)‖ := by
  constructor
  · rintro ⟨Λ, hΛ, _⟩
    simpa [LinearMap.det_eq_one_of_subsingleton] using hΛ
  · intro h₁
    refine ⟨0, by simpa using h₁, ?_⟩
    intro y _ _
    simp

/-- If every globally integral vector pairs integrally with the locally integral vectors in
`admissible`, then the projection to the whole space has denominator zero, witnessed by
`LinearMap.id`. -/
theorem denominatorLe_top_zero (p : ℕ) [Fact p.Prime] {K : Type w}
    [SeminormedRing K] [IsUltrametricDist K]
    (place : ℂ →+* K) (b : Basis ι ℂ E) [FiniteDimensional ℂ E]
    (admissible : Submodule ℂ E) (r : ℕ) (h₁ : 1 ≤ ‖(1 : K)‖)
    (hpair : ∀ y', IsCoordinateIntegralEverywhere p b y' →
      ∀ y ∈ coordinateIntegralLattice place b, y ∈ admissible → ‖place ⟪y', y⟫_ℂ‖ ≤ 1) :
    DenominatorLe p place b ⊤ admissible r 0 := by
  refine ⟨LinearMap.id, by simpa using h₁, ?_⟩
  intro y hy hadm
  simpa [Submodule.starProjection_top] using And.intro hy (fun y' hy' ↦ hpair y' hy' y hy hadm)

/-- Increasing the product of the rank factor and budget preserves the denominator bound. -/
theorem DenominatorLe.mono_mul {p : ℕ} [Fact p.Prime] {K : Type w} [SeminormedRing K]
    [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E} {Z : Submodule ℂ E}
    [FiniteDimensional ℂ Z] {admissible : Submodule ℂ E} {r₁ r₂ : ℕ} {β₁ β₂ : ℝ}
    (h : DenominatorLe p place b Z admissible r₁ β₁)
    (hβ : (r₁ : ℝ) * β₁ ≤ (r₂ : ℝ) * β₂) : DenominatorLe p place b Z admissible r₂ β₂ := by
  obtain ⟨Λ, hdet, hΛ⟩ := h
  refine ⟨Λ, (Real.exp_le_exp.mpr ?_).trans hdet, hΛ⟩
  simp only [Nat.cast_mul, neg_mul, mul_assoc, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg _)

/-- Increasing the real denominator budget preserves `DenominatorLe`. -/
theorem DenominatorLe.mono_beta {p : ℕ} [Fact p.Prime] {K : Type w} [SeminormedRing K]
    [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E} {Z : Submodule ℂ E}
    [FiniteDimensional ℂ Z] {admissible : Submodule ℂ E} {r : ℕ} {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) (h : DenominatorLe p place b Z admissible r β₁) :
    DenominatorLe p place b Z admissible r β₂ :=
  h.mono_mul (mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg _))

/-- For a nonnegative denominator budget, increasing the rank factor preserves `DenominatorLe`. -/
theorem DenominatorLe.mono_rank {p : ℕ} [Fact p.Prime] {K : Type w} [SeminormedRing K]
    [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E} {Z : Submodule ℂ E}
    [FiniteDimensional ℂ Z] {admissible : Submodule ℂ E} {r₁ r₂ : ℕ} {β : ℝ}
    (hr : r₁ ≤ r₂) (hβ : 0 ≤ β) (h : DenominatorLe p place b Z admissible r₁ β) :
    DenominatorLe p place b Z admissible r₂ β :=
  h.mono_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) hβ)

/-- A denominator bound provides a projection-clearing map at every larger budget. -/
theorem DenominatorLe.clearsProjection {p : ℕ} [Fact p.Prime] {K : Type w} [SeminormedRing K]
    [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E} {Z : Submodule ℂ E}
    [FiniteDimensional ℂ Z] {admissible : Submodule ℂ E} {r : ℕ} {β₁ β₂ : ℝ}
    (h : DenominatorLe p place b Z admissible r β₁) (hβ : β₁ ≤ β₂) :
    ∃ Λ : Module.End ℂ Z,
      Real.exp (-((Module.finrank ℂ Z * r : ℕ) : ℝ) * β₂) ≤ ‖place (LinearMap.det Λ)‖ ∧
      ∀ y ∈ coordinateIntegralLattice place b, y ∈ admissible →
        ((Λ (Z.orthogonalProjectionOnto y) : Z) : E) ∈ coordinateIntegralLattice place b := by
  obtain ⟨Λ, hdet, hΛ⟩ := h.mono_beta hβ
  exact ⟨Λ, hdet, fun y hy hadm ↦ (hΛ y hy hadm).1⟩

/-- In rank one, the determinant bound controls the pairing with the unscaled projection. -/
theorem DenominatorLe.norm_inner_starProjection_le {p : ℕ} [Fact p.Prime] {K : Type w}
    [SeminormedRing K] [NormMulClass K] [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E}
    {Z : Submodule ℂ E} [FiniteDimensional ℂ Z] {admissible : Submodule ℂ E}
    {r : ℕ} {β : ℝ} (h : DenominatorLe p place b Z admissible r β)
    (hZ : Module.finrank ℂ Z = 1) {y y' : E}
    (hy : y ∈ coordinateIntegralLattice place b) (hadm : y ∈ admissible)
    (hy' : IsCoordinateIntegralEverywhere p b y') :
    Real.exp (-(r : ℝ) * β) * ‖place ⟪y', Z.starProjection y⟫_ℂ‖ ≤ 1 := by
  obtain ⟨Λ, hdet, hΛ⟩ := h
  have hpair := (hΛ y hy hadm).2 y' hy'
  rw [LinearMap.apply_eq_det_smul_of_finrank_eq_one hZ, Submodule.coe_smul_of_tower,
    inner_smul_right, map_mul, norm_mul] at hpair
  have hdet' : Real.exp (-(r : ℝ) * β) ≤ ‖place (LinearMap.det Λ)‖ := by
    simpa only [hZ, one_mul] using hdet
  exact (mul_le_mul_of_nonneg_right hdet' (norm_nonneg _)).trans hpair

/-- Restricting to a smaller admissible subspace preserves `DenominatorLe`. -/
theorem DenominatorLe.restrict_admissible {p : ℕ} [Fact p.Prime] {K : Type w} [SeminormedRing K]
    [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E} {Z : Submodule ℂ E}
    [FiniteDimensional ℂ Z] {U W : Submodule ℂ E} {r : ℕ} {β : ℝ} (hUW : U ≤ W)
    (h : DenominatorLe p place b Z W r β) : DenominatorLe p place b Z U r β := by
  obtain ⟨Λ, hdet, hΛ⟩ := h
  exact ⟨Λ, hdet, fun y hy hyU ↦ hΛ y hy (hUW hyU)⟩

/-- Orthogonal summands combine with a dimension-weighted denominator budget. -/
theorem DenominatorLe.sup_of_orthogonal_of_le {p : ℕ} [Fact p.Prime] {K : Type w}
    [SeminormedRing K] [NormMulClass K] [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E}
    {Z₁ Z₂ : Submodule ℂ E} [FiniteDimensional ℂ Z₁] [FiniteDimensional ℂ Z₂]
    {admissible : Submodule ℂ E} {r : ℕ} {β₁ β₂ β : ℝ} (hZ : Z₁ ≤ Z₂ᗮ)
    (h₁ : DenominatorLe p place b Z₁ admissible r β₁)
    (h₂ : DenominatorLe p place b Z₂ admissible r β₂)
    (hβ : (Module.finrank ℂ Z₁ : ℝ) * β₁ + (Module.finrank ℂ Z₂ : ℝ) * β₂ ≤
      ((Module.finrank ℂ Z₁ : ℝ) + (Module.finrank ℂ Z₂ : ℝ)) * β) :
    DenominatorLe p place b (Z₁ ⊔ Z₂) admissible r β := by
  obtain ⟨Λ₁, hdet₁, hΛ₁⟩ := h₁
  obtain ⟨Λ₂, hdet₂, hΛ₂⟩ := h₂
  have hortho : Z₁.IsOrtho Z₂ := Submodule.isOrtho_iff_le.mpr hZ
  let e := Z₁.prodEquivSupOfDisjoint Z₂ hortho.disjoint
  refine ⟨e.conj (LinearMap.prodMap Λ₁ Λ₂), ?_, ?_⟩
  · have hdim : Module.finrank ℂ ↥(Z₁ ⊔ Z₂) = Module.finrank ℂ Z₁ + Module.finrank ℂ Z₂ := by
      rw [← Z₁.finrank_sup_add_finrank_inf_eq Z₂, hortho.disjoint.eq_bot,
        finrank_bot, add_zero]
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
      LinearMap.det_prodMap, map_mul, norm_mul]
    refine le_trans (Real.exp_le_exp.mpr ?_)
      ((Real.exp_add _ _).trans_le (mul_le_mul hdet₁ hdet₂ (Real.exp_nonneg _) (norm_nonneg _)))
    simp only [hdim, Nat.cast_mul, Nat.cast_add]
    nlinarith [mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) r)]
  · intro y hy hadm
    have hproj : e.symm ((Z₁ ⊔ Z₂).orthogonalProjectionOnto y) =
        (Z₁.orthogonalProjectionOnto y, Z₂.orthogonalProjectionOnto y) :=
      hortho.prodEquivSupOfDisjoint_symm_orthogonalProjectionOnto y
    have hval : ((e.conj (LinearMap.prodMap Λ₁ Λ₂)
        ((Z₁ ⊔ Z₂).orthogonalProjectionOnto y) : ↥(Z₁ ⊔ Z₂)) : E) =
        ((Λ₁ (Z₁.orthogonalProjectionOnto y) : Z₁) : E) +
          ((Λ₂ (Z₂.orthogonalProjectionOnto y) : Z₂) : E) := by
      simp only [LinearEquiv.conj_apply_apply, hproj, LinearMap.prodMap_apply, e,
        Submodule.coe_prodEquivSupOfDisjoint_apply]
    rw [hval]
    refine ⟨add_mem (hΛ₁ y hy hadm).1 (hΛ₂ y hy hadm).1, fun y' hy' ↦ ?_⟩
    rw [inner_add_right, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((hΛ₁ y hy hadm).2 y' hy') ((hΛ₂ y hy hadm).2 y' hy'))

/-- Orthogonal summands with a common denominator budget give the same budget on their sum. -/
theorem DenominatorLe.sup_of_orthogonal {p : ℕ} [Fact p.Prime] {K : Type w}
    [SeminormedRing K] [NormMulClass K] [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E}
    {Z₁ Z₂ : Submodule ℂ E} [FiniteDimensional ℂ Z₁] [FiniteDimensional ℂ Z₂]
    {admissible : Submodule ℂ E} {r : ℕ} {β : ℝ} (hZ : Z₁ ≤ Z₂ᗮ)
    (h₁ : DenominatorLe p place b Z₁ admissible r β)
    (h₂ : DenominatorLe p place b Z₂ admissible r β) :
    DenominatorLe p place b (Z₁ ⊔ Z₂) admissible r β :=
  DenominatorLe.sup_of_orthogonal_of_le hZ h₁ h₂ (by rw [add_mul])

end Denominator

end TauCeti.ThetaLift
