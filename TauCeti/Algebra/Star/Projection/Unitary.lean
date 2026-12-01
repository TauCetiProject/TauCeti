/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Basic.Real.Star
import TauCeti.RingTheory.Idempotents.SquareRootOne

/-!
# Star projections and unitaries

Algebraic identities relating star projections (`IsStarProjection`) and unitaries (`unitary`):
multiplication by elements whose square norm acts as the identity on a projection
(`mul_star_self_mul`, `star_mul_self_mul_of_star_mul_self_mul_eq`,
`star_mul_self_mul_of_star_mul_self_eq_one`, `star_mul_self_unitary_mul`), projection
conjugation (`IsStarProjection.conj_of_star_mul_self_mul_eq`, `IsStarProjection.conj_unitary`),
and the reflection projection `2⁻¹ • (1 - u)` of a self-adjoint unitary
(`Unitary.isStarProjection_half_one_sub`).
-/

public section

section
variable {R : Type*} [Semigroup R] [StarMul R] {p : R}
/-- For a star projection `p`, `(a * p) * star (a * p) = a * p * star a`. -/
theorem IsStarProjection.mul_star_self_mul (hp : IsStarProjection p) (a : R) :
    (a * p) * star (a * p) = a * p * star a := by
  rw [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc p, hp.isIdempotentElem.eq,
    mul_assoc]
/-- If `star u * u` acts as the identity on the range of a star projection `p`, then
`star (u * p) * (u * p) = p`. -/
theorem IsStarProjection.star_mul_self_mul_of_star_mul_self_mul_eq (hp : IsStarProjection p)
    {u : R} (hu : star u * u * p = p) : star (u * p) * (u * p) = p := by
  rw [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star u), hu,
    hp.isIdempotentElem.eq]
/-- If `star u * u` acts as the identity on the range of a star projection `p`, then
`u * p * star u` is a star projection. -/
theorem IsStarProjection.conj_of_star_mul_self_mul_eq (hp : IsStarProjection p)
    {u : R} (hu : star u * u * p = p) : IsStarProjection (u * p * star u) where
  isIdempotentElem := by
    rw [IsIdempotentElem, mul_assoc (u * p) (star u) (u * p * star u),
      ← mul_assoc (star u) (u * p) (star u), ← mul_assoc (star u) u p, hu,
      ← mul_assoc (u * p) p (star u), mul_assoc u p p, hp.isIdempotentElem.eq]
  isSelfAdjoint := by
    simp [isSelfAdjoint_iff, star_mul, hp.isSelfAdjoint.star_eq, mul_assoc]
end

section
variable {R : Type*} [Monoid R] [StarMul R] {p u : R}
/-- For an isometry `u` (`star u * u = 1`) and a star projection `p`, `(u * p)⋆ * (u * p) = p`. -/
theorem IsStarProjection.star_mul_self_mul_of_star_mul_self_eq_one (hp : IsStarProjection p)
    (hu : star u * u = 1) : star (u * p) * (u * p) = p :=
  hp.star_mul_self_mul_of_star_mul_self_mul_eq (by rw [hu, one_mul])
/-- For a unitary `u` and a star projection `p`, the initial projection of `u * p` is `p`. -/
theorem IsStarProjection.star_mul_self_unitary_mul (hp : IsStarProjection p) (u : unitary R) :
    star ((u : R) * p) * ((u : R) * p) = p :=
  hp.star_mul_self_mul_of_star_mul_self_eq_one (Unitary.coe_star_mul_self u)
/-- Conjugating a star projection `p` by a unitary `u` produces a star projection. -/
theorem IsStarProjection.conj_unitary (hp : IsStarProjection p) (u : unitary R) :
    IsStarProjection ((u : R) * p * star (u : R)) :=
  hp.conj_of_star_mul_self_mul_eq (by rw [Unitary.coe_star_mul_self, one_mul])
end

/-- For a self-adjoint unitary `u` in a real star-algebra, `(2⁻¹ : ℝ) • (1 - u)` is a projection. -/
theorem Unitary.isStarProjection_half_one_sub {A : Type*} [Ring A] [StarRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarModule ℝ A] (u : unitary A)
    (hu : IsSelfAdjoint (u : A)) : IsStarProjection ((2⁻¹ : ℝ) • (1 - (u : A))) := by
  let _ : Algebra ℝ A := Algebra.ofModule smul_mul_assoc mul_smul_comm
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hu2 : (u : A) * (u : A) = 1 := by simpa [hu.star_eq] using Unitary.coe_star_mul_self u
  have hsub : (2⁻¹ : ℝ) • (1 - (u : A)) = TauCeti.halfOneAdd ℝ (-(u : A)) := by
    simp only [TauCeti.halfOneAdd_def, invOf_eq_inv, sub_eq_add_neg]
  rw [hsub]
  exact ⟨TauCeti.isIdempotentElem_halfOneAdd_neg ℝ hu2, TauCeti.isSelfAdjoint_halfOneAdd ℝ hu.neg⟩
