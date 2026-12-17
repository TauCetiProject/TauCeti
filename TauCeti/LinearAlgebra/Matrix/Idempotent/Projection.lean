/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Matrices of projections onto subspaces

A projection lets us extend an operator by the identity on a complement.
The power formula requires invariance only on the image of the projection.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `A = a * s` commutes with `s` and `s` acts by a scalar on the columns of `P`,
then each power of `A` acts on these columns by the corresponding power of `a`
times the scalar power. -/
theorem pow_mul_eq_smul_pow_mul_of_commute {R : Type*} [CommSemiring R]
    {P A a s : Matrix ι ι R} {r : R}
    (ha : A = a * s) (hc : Commute s A) (hs : s * P = r • P) (n : ℕ) :
    A ^ n * P = (r ^ n) • (a ^ n * P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = a * (A ^ n * (s * P)) := by
        rw [pow_succ' A, ← mul_assoc (A ^ n), ← (hc.pow_right n).eq, ← mul_assoc,
          ← mul_assoc, ← ha]
      _ = _ := by
        rw [hs, Matrix.mul_smul, ih, Matrix.mul_smul, Matrix.mul_smul, ← mul_assoc,
          ← pow_succ', smul_smul, ← pow_succ']

/-- Extend an operator on the range of an idempotent by the identity
on the kernel. Taking powers commutes with this extension. -/
theorem pow_mul_add_one_sub_of_isIdempotentElem {R : Type*} [Ring R]
    {P A : Matrix ι ι R} (hp : IsIdempotentElem P)
    (ha : P * A * P = A * P) (n : ℕ) :
    (A * P + (1 - P)) ^ n = A ^ n * P + (1 - P) := by
  let B := A * P + (1 - P)
  have he : P * B = A * P := by
    rw [show B = _ from rfl, mul_add, ← mul_assoc, ha, mul_sub, mul_one, hp.eq, sub_self, add_zero]
  have he' : (1 - P) * B = 1 - P := by
    rw [sub_mul, one_mul, he]
    exact add_sub_cancel_left _ _
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, add_sub_cancel]
  | succ n ih =>
    rw [pow_succ, ih, add_mul, mul_assoc, he, he', ← mul_assoc, pow_succ]

variable {K : Type*} [Field K]

/-- The complementary projection of a nonzero idempotent is singular. -/
theorem det_one_sub_eq_zero_of_isIdempotentElem
    {P : Matrix ι ι K} (hp : IsIdempotentElem P) (hne : P ≠ 0) :
    (1 - P).det = 0 := by
  by_contra h
  have hi := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  exact hne (hi.mul_left_cancel (by rw [sub_mul, one_mul, hp.eq, sub_self, mul_zero]))

omit [DecidableEq ι] in
/-- A nonzero subspace of the coordinate space is the image of a nonzero
idempotent matrix that fixes the subspace pointwise. -/
theorem exists_isIdempotentElem_mulVec_eq_self
    (W : Submodule K (ι → K)) (hne : W ≠ ⊥) :
    ∃ P : Matrix ι ι K, IsIdempotentElem P ∧ P ≠ 0 ∧
      (∀ v, P *ᵥ v ∈ W) ∧ ∀ v ∈ W, P *ᵥ v = v := by
  classical
  obtain ⟨L, hL⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let P := LinearMap.toMatrix' (W.subtype ∘ₗ L)
  have hmem (v : ι → K) : P *ᵥ v ∈ W := by
    rw [show P = _ from rfl, LinearMap.toMatrix'_mulVec]
    exact (L v).property
  have hfix (v : ι → K) (hv : v ∈ W) : P *ᵥ v = v := by
    rw [show P = _ from rfl, LinearMap.toMatrix'_mulVec]
    exact congrArg Subtype.val (LinearMap.congr_fun hL (⟨v, hv⟩ : W))
  refine ⟨P, Matrix.ext_iff_mulVec.mpr fun v ↦ ?_, ?_, hmem, hfix⟩
  · rw [← Matrix.mulVec_mulVec]
    exact hfix _ (hmem v)
  · obtain ⟨v, hv, hv'⟩ := (Submodule.ne_bot_iff W).mp hne
    intro hp
    apply hv'
    rw [← hfix v hv, hp, Matrix.zero_mulVec]

end Matrix
