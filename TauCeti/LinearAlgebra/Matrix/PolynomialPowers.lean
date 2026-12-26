/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LinearRecurrence.ExponentialPolynomial
public import Mathlib.Data.Matrix.Mul

/-!
# Unipotence from polynomial entries of powers

If each entry of the powers of a matrix agrees with a polynomial in the
exponent, a common iterated difference vanishes. Thus the matrix is unipotent.
-/

public section

open Module Polynomial

namespace Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

/-- The d-th forward difference of a sequence of entries of matrix powers
is given by right multiplication by the d-th power of the matrix minus one. -/
theorem funLeft_succ_sub_one_pow_apply (A : Matrix ι ι K) (i j : ι) (d : ℕ) :
    ((LinearMap.funLeft K K Nat.succ - 1) ^ d) (fun n ↦ (A ^ n) i j) =
      fun n ↦ (A ^ n * (A - 1) ^ d) i j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    funext n
    simp only [LinearMap.sub_apply, LinearMap.funLeft_apply, one_apply_eq_self,
      Pi.sub_apply, Nat.succ_eq_add_one]
    rw [pow_succ A, pow_succ' (A - 1), ← mul_assoc, mul_sub, mul_one, sub_mul,
      Matrix.sub_apply]

/-- Polynomial entries of the powers imply unipotence. -/
theorem isNilpotent_sub_one_of_forall_pow_apply_eq_eval (A : Matrix ι ι K)
    (hp : ∀ i j, ∃ p : K[X], ∀ n : ℕ, (A ^ n) i j = p.eval (n : K)) :
    IsNilpotent (A - 1) := by
  have hm (k : ι × ι) : (fun n : ℕ ↦ (A ^ n) k.1 k.2) ∈
      Module.End.maxGenEigenspace (LinearMap.funLeft K K Nat.succ) (1 : K) := by
    obtain ⟨p, he⟩ := hp k.1 k.2
    simpa only [he, one_pow, mul_one] using p.eval_mul_pow_mem_maxGenEigenspace 1
  choose d hd using fun k ↦ (End.mem_maxGenEigenspace _ _ _).mp (hm k)
  let D := Finset.univ.sup d
  refine ⟨D, Matrix.ext fun i j ↦ ?_⟩
  have hle : d (i, j) ≤ D := Finset.le_sup (f := d) (Finset.mem_univ _)
  have he : ((LinearMap.funLeft K K Nat.succ - 1) ^ D)
      (fun n ↦ (A ^ n) i j) = 0 := by
    have hk := hd (i, j)
    rw [one_smul] at hk
    exact (LinearMap.funLeft K K Nat.succ - 1).iterateKer.monotone hle hk
  rw [funLeft_succ_sub_one_pow_apply] at he
  simpa using congrFun he 0

end Matrix
