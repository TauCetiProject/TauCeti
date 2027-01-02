/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Ring

/-!
# The sign of the grading

On a ring graded by natural numbers, multiplying the component of degree `i`
by `(-1)^i` defines a ring homomorphism and an involution. This is the sign operation on
the even integral cohomology used to compare conjugate total Chern classes.
-/

public section

open scoped DirectSum

namespace TauCeti.DirectSum

variable (A : ℕ → Type*) [∀ i, AddCommGroup (A i)] [_root_.DirectSum.GRing A]

/-- The homomorphism multiplying every homogeneous component by the sign of its degree. -/
@[expose] def gradingSign : (⨁ i, A i) →+* ⨁ i, A i :=
  _root_.DirectSum.toSemiring (A := A)
    (fun i ↦
      { toFun := fun x ↦ (-1 : ℤ) ^ i • _root_.DirectSum.of A i x
        map_zero' := by simp
        map_add' := by intros; simp [smul_add] })
    (by
      change (-1 : ℤ) ^ 0 • _root_.DirectSum.of A 0 GradedMonoid.GOne.one = 1
      rw [pow_zero, one_smul]
      rfl)
    (by
      intro i j x y
      change (-1 : ℤ) ^ (i + j) • _root_.DirectSum.of A (i + j)
          (GradedMonoid.GMul.mul x y) =
        ((-1 : ℤ) ^ i • _root_.DirectSum.of A i x) *
          ((-1 : ℤ) ^ j • _root_.DirectSum.of A j y)
      rw [← _root_.DirectSum.of_mul_of]
      rw [pow_add, smul_mul_assoc, mul_smul_comm, smul_smul])

/-- The sign operation on a homogeneous class. -/
@[simp] theorem gradingSign_of (i : ℕ) (x : A i) :
    gradingSign A (_root_.DirectSum.of A i x) = (-1 : ℤ) ^ i • _root_.DirectSum.of A i x :=
  _root_.DirectSum.toSemiring_of _ _ _ _ _

/-- Applying the sign operation twice is the identity, integrally. -/
theorem gradingSign_involutive : Function.Involutive (gradingSign A) := by
  intro x
  induction x using _root_.DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of i x =>
    rw [gradingSign_of, map_zsmul, gradingSign_of, smul_smul, ← mul_pow]
    simp

/-- The sign operation acts by the integer sign on every component. -/
@[simp] theorem gradingSign_apply (x : ⨁ i, A i) (i : ℕ) :
    gradingSign A x i = (-1 : ℤ) ^ i • x i := by
  induction x using _root_.DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, _root_.DirectSum.add_apply, hx, hy, smul_add]
  | of j y =>
    rw [gradingSign_of, ← (_root_.DirectSum.of A j).map_zsmul ((-1 : ℤ) ^ j) y]
    by_cases h : j = i
    · subst j; simp only [_root_.DirectSum.of_eq_same]
    · simp only [_root_.DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), smul_zero]

/-- Degree-preserving additive maps commute with the sign operation. -/
theorem map_gradingSign {B : ℕ → Type*} [∀ i, AddCommGroup (B i)]
    [_root_.DirectSum.GRing B] (f : ∀ i, A i →+ B i) (x : ⨁ i, A i) :
    _root_.DirectSum.map f (gradingSign A x) = gradingSign B (_root_.DirectSum.map f x) := by
  induction x using _root_.DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of i y =>
    rw [gradingSign_of, ← map_zsmul, _root_.DirectSum.map_of, _root_.DirectSum.map_of,
      gradingSign_of, ← map_zsmul]
    simp only [map_zsmul]

end TauCeti.DirectSum
