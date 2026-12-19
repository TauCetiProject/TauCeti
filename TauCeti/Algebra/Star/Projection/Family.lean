/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.RingTheory.Idempotents

/-!
# Complete orthogonal projection families

A complete orthogonal projection family is a complete family of orthogonal idempotents whose
members are self-adjoint. For endomorphisms of a Hilbert space, these families describe orthogonal
decompositions of the identity.

The matched overlap `∑ i, Q i * P i` has algebraic block formulas requiring only orthogonal
idempotents. These formulas support simultaneous intertwining of projection families, without
requiring the spectral or polar-decomposition API here.

In a star ring with a proper star, self-adjoint elements with an idempotent sum and with pairwise
zero products are orthogonal idempotents
(`TauCeti.orthogonalIdempotents_of_isIdempotentElem_sum`).

A combination `∑ₖ cₖ • pₖ` of pairwise star-orthogonal star projections, indexed by a finite set,
acts on the range of each `pᵢ` by the scalar `cᵢ`: `(∑ₖ cₖ • pₖ) pᵢ = cᵢ • pᵢ = pᵢ (∑ₖ cₖ • pₖ)`
(`TauCeti.sum_smul_mul_eq_smul_of_isStarProjection`,
`TauCeti.mul_sum_smul_eq_smul_of_isStarProjection`).
-/

public section

open scoped Function StarRing

namespace TauCeti

variable {R ι : Type*} [Semiring R] [Fintype ι]

/-- A finite family of self-adjoint orthogonal idempotents with sum equal to the identity.
For Hilbert-space endomorphisms, its members are orthogonal projections. -/
structure IsCompleteOrthogonalProjectionFamily [Star R] (P : ι → R) : Prop
    extends CompleteOrthogonalIdempotents P where
  /-- Each member is self-adjoint. -/
  isSelfAdjoint : ∀ i, IsSelfAdjoint (P i)

/-- Every member of a complete orthogonal projection family is a star projection. -/
theorem IsCompleteOrthogonalProjectionFamily.isStarProjection [Star R] {P : ι → R}
    (hP : IsCompleteOrthogonalProjectionFamily P) (i : ι) : IsStarProjection (P i) :=
  ⟨hP.idem i, hP.isSelfAdjoint i⟩

/-- Complete orthogonal projection families are complete orthogonal idempotent families
whose members are star projections. -/
theorem isCompleteOrthogonalProjectionFamily_iff [Star R] (P : ι → R) :
    IsCompleteOrthogonalProjectionFamily P ↔
      CompleteOrthogonalIdempotents P ∧ ∀ i, IsStarProjection (P i) :=
  ⟨fun hP ↦ ⟨hP.toCompleteOrthogonalIdempotents, hP.isStarProjection⟩,
    fun ⟨hP, hPstar⟩ ↦ ⟨hP, fun i ↦ (hPstar i).isSelfAdjoint⟩⟩

/-- The overlap between two projection families, with each source block sent into the
corresponding target block in the endomorphism setting. -/
noncomputable def projectionFamilyOverlap (P Q : ι → R) : R := ∑ i, Q i * P i

/-- The overlap is the sum of the matched projection products. -/
theorem projectionFamilyOverlap_def (P Q : ι → R) :
    projectionFamilyOverlap P Q = ∑ i, Q i * P i := (rfl)

/-- Taking the star of the overlap reverses the two self-adjoint families. -/
@[simp]
theorem star_projectionFamilyOverlap [StarRing R] {P Q : ι → R}
    (hP : ∀ i, IsSelfAdjoint (P i)) (hQ : ∀ i, IsSelfAdjoint (Q i)) :
    star (projectionFamilyOverlap P Q) = projectionFamilyOverlap Q P := by
  simp only [projectionFamilyOverlap_def, star_sum, star_mul,
    fun i ↦ (hP i).star_eq, fun i ↦ (hQ i).star_eq]

end TauCeti

namespace OrthogonalIdempotents

open TauCeti

variable {R ι : Type*} [Semiring R] [Fintype ι] {P Q : ι → R}

/-- Restricting the overlap to a source block retains just its matched product. -/
@[simp]
theorem projectionFamilyOverlap_mul (hP : OrthogonalIdempotents P) (Q : ι → R) (i : ι) :
    projectionFamilyOverlap P Q * P i = Q i * P i := by
  classical
  simp [projectionFamilyOverlap_def, Finset.sum_mul, mul_assoc, hP.mul_eq, mul_ite]

/-- Projecting the overlap onto a target block retains just its matched product. -/
@[simp]
theorem mul_projectionFamilyOverlap (hQ : OrthogonalIdempotents Q) (P : ι → R) (i : ι) :
    Q i * projectionFamilyOverlap P Q = Q i * P i := by
  classical
  simp [projectionFamilyOverlap_def, Finset.mul_sum, ← mul_assoc, hQ.mul_eq, ite_mul]

end OrthogonalIdempotents

namespace TauCeti

section IsProperStar

variable {R ι : Type*} [Ring R] [StarRing R] [IsProperStar R] [Fintype ι] {b : ι → R}

/-- In a star ring with a proper star, self-adjoint elements `b i` with an idempotent sum and with
`b i * b j = 0` for `i ≠ j` are orthogonal idempotents. -/
theorem orthogonalIdempotents_of_isIdempotentElem_sum (hb : ∀ i, IsSelfAdjoint (b i))
    (hsum : IsIdempotentElem (∑ i, b i)) (hbb : Pairwise fun i j ↦ b i * b j = 0) :
    OrthogonalIdempotents b := by
  refine ⟨fun j ↦ ?_, hbb⟩
  have hmul : b j * ∑ i, b i = b j * b j := by
    rw [Finset.mul_sum, Fintype.sum_eq_single j fun i hij ↦ hbb hij.symm]
  -- `b j ^ 3 = b j ^ 2`, since `b j * ∑ i, b i = b j ^ 2` and the sum is idempotent
  have hc : b j * (b j * b j) = b j * b j :=
    calc b j * (b j * b j) = b j * b j * ∑ i, b i := by rw [mul_assoc, hmul]
      _ = b j * b j := by rw [← hmul, mul_assoc, hsum.eq]
  have hcb : b j * b j * b j = b j * b j := by rw [mul_assoc, hc]
  have hcc : b j * b j * (b j * b j) = b j * b j := by rw [← mul_assoc, hcb, hcb]
  -- `d = b j ^ 2 - b j` is self-adjoint with `d * d = 0`, hence `d = 0`
  have hd : star (b j * b j - b j) * (b j * b j - b j) = 0 := by
    rw [star_sub, star_mul, (hb j).star_eq, sub_mul, mul_sub, mul_sub, hcc, hc, hcb, sub_self]
  exact sub_eq_zero.1 (star_mul_self_eq_zero.1 hd)

end IsProperStar

section Absorption

variable {R S ι : Type*} [NonUnitalSemiring R] [StarRing R] [SMulZeroClass S R]
  {s : Finset ι} {p : ι → R}

/-- A combination of pairwise star-orthogonal star projections, multiplied on the right by one of
them, keeps only that term: `(∑ k ∈ s, c k • p k) * p i = c i • p i` for `i ∈ s`. -/
theorem sum_smul_mul_eq_smul_of_isStarProjection [IsScalarTower S R R]
    (hp : ∀ i ∈ s, IsStarProjection (p i)) (hpo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on p))
    (c : ι → S) {i : ι} (hi : i ∈ s) : (∑ k ∈ s, c k • p k) * p i = c i • p i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi fun k hk hki ↦ by
    rw [smul_mul_assoc, (hpo hk hi hki).mul_eq_zero' (hp i hi).isSelfAdjoint, smul_zero],
    smul_mul_assoc, (hp i hi).isIdempotentElem.eq]

/-- A star projection times a combination of pairwise star-orthogonal star projections containing
it keeps only its own term: `p i * ∑ k ∈ s, c k • p k = c i • p i` for `i ∈ s`. -/
theorem mul_sum_smul_eq_smul_of_isStarProjection [SMulCommClass S R R]
    (hp : ∀ i ∈ s, IsStarProjection (p i)) (hpo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on p))
    (c : ι → S) {i : ι} (hi : i ∈ s) : p i * ∑ k ∈ s, c k • p k = c i • p i := by
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi fun k hk hki ↦ by
    rw [mul_smul_comm, (hpo hi hk hki.symm).mul_eq_zero' (hp k hk).isSelfAdjoint, smul_zero],
    mul_smul_comm, (hp i hi).isIdempotentElem.eq]

end Absorption

end TauCeti
