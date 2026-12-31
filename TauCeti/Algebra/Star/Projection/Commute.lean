/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Data.Finset.NoncommProd

/-!
# Commuting star projections

Two star projections `p` and `q` in a ring with a proper star (for instance a C⋆-algebra) commute
as soon as `p * q * p = q * p * q`: the commutator `x = p * q - q * p` then satisfies
`star x * x = 0`. This is the degenerate case `τ = 0` of the relation
`p * q * p - τ • p = q * p * q - τ • q` between projections.

In a star semigroup, if a self-adjoint `s` commutes with a star projection `p`, then
`star (s * p) * (s * p) = s * s * p`. In a C⋆-algebra this is how the square root of a positive
element of the corner of `p` produces a factorization `a = star g * g` with `g` in the corner.

In a star ring, a star projection `p` commutes with a self-adjoint `s` exactly when
`(1 - p) * s * p = 0` (`IsStarProjection.mul_comm_iff_one_sub_mul_mul_eq_zero`).

In a monoid with an antimultiplicative involution, a finite product of pairwise commuting star
projections is again a star projection (`Finset.isStarProjection_noncommProd`).
-/

public section

section Semigroup

variable {R : Type*} [Semigroup R] {p s : R}

/-- If a self-adjoint `s` commutes with a star projection `p`, then
`star (s * p) * (s * p) = s * s * p`. -/
theorem IsStarProjection.star_mul_self_eq_of_commute [StarMul R] (hp : IsStarProjection p)
    (hs : IsSelfAdjoint s) (hsp : Commute s p) : star (s * p) * (s * p) = s * s * p := by
  simp only [star_mul, hp.isSelfAdjoint.star_eq, hs.star_eq, mul_assoc, hsp.symm.left_comm,
    hp.isIdempotentElem.eq]

end Semigroup

namespace IsStarProjection

variable {R : Type*} [NonUnitalRing R] [StarRing R] [IsProperStar R] {p q : R}

/-- Two star projections `p` and `q` in a ring with a proper star satisfying
`p * q * p = q * p * q` commute. -/
theorem commute_of_mul_mul_eq (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p * q * p = q * p * q) : Commute p q := by
  have hpqpq : p * q * p * q = q * p * q := by rw [h, mul_assoc (q * p), hq.isIdempotentElem.eq]
  have hqpqp : q * p * q * p = p * q * p := by rw [← h, mul_assoc (p * q), hp.isIdempotentElem.eq]
  have hqppq : q * p * p * q = q * p * q := by rw [mul_assoc q p p, hp.isIdempotentElem.eq]
  have hpqqp : p * q * q * p = p * q * p := by rw [mul_assoc p q q, hq.isIdempotentElem.eq]
  have hx : star (p * q - q * p) * (p * q - q * p) = 0 := by
    simp only [star_sub, star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, sub_mul,
      mul_sub, ← mul_assoc, hqppq, hqpqp, hpqpq, hpqqp, sub_self]
  exact sub_eq_zero.mp (star_mul_self_eq_zero.mp hx)

end IsStarProjection

namespace IsStarProjection

variable {R : Type*} [Ring R] [StarRing R] {p s : R}

/-- For a star projection `p` and a self-adjoint `s`, `p` commutes with `s` exactly when
`(1 - p) * s * p = 0`. -/
theorem mul_comm_iff_one_sub_mul_mul_eq_zero (hp : IsStarProjection p) (hs : IsSelfAdjoint s) :
    p * s = s * p ↔ (1 - p) * s * p = 0 := by
  refine ⟨fun h => by rw [mul_assoc, ← h, ← mul_assoc, hp.one_sub_mul_self, zero_mul],
    fun h => ?_⟩
  have hsp : s * p = p * s * p := by
    rwa [sub_mul, sub_mul, one_mul, sub_eq_zero] at h
  exact (IsSelfAdjoint.commute_of_mul_eq_isSelfAdjoint s p _ hs hp.isSelfAdjoint
    (hs.conjugate_self hp.isSelfAdjoint) hsp).eq.symm

end IsStarProjection

section NoncommProd

open Function

/-- A finite product of pairwise commuting star projections in a monoid with an antimultiplicative
involution is a star projection. -/
theorem Finset.isStarProjection_noncommProd {ι R : Type*} [Monoid R] [StarMul R]
    (s : Finset ι) (P : ι → R) (hP : ∀ i ∈ s, IsStarProjection (P i))
    (hC : (s : Set ι).Pairwise (Commute on P)) :
    IsStarProjection (s.noncommProd P hC) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsStarProjection.one]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hPa := hP a (Finset.mem_insert_self a s)
    have hQ := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
      (hC.mono (by simp [Set.subset_insert]))
    have hcomm : Commute (P a) (s.noncommProd P (hC.mono (by simp [Set.subset_insert]))) :=
      Finset.noncommProd_commute s P _ (P a) fun i hi =>
        hC.forall₂ (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
    exact ⟨hPa.isIdempotentElem.mul_of_commute hcomm hQ.isIdempotentElem,
      (IsSelfAdjoint.commute_iff hPa.isSelfAdjoint hQ.isSelfAdjoint).mp hcomm⟩

end NoncommProd
