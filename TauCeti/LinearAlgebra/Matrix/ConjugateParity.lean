/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Parity for the scalar relation in the real Weil group

For the scalar cocharacter of weight `m`, the relation `j² = -1` asks that the matrix
at `j` times its entrywise conjugate equal the scalar matrix with entry `(-1)^m`.
A determinant obstruction in odd rank and a quaternionic block matrix in even rank
give an exact existence criterion.
-/

public section

namespace Matrix

/-- A conjugate-linear map squaring to minus the identity exists exactly in even
complex dimension. This includes the zero-dimensional space. -/
theorem exists_mul_map_star_eq_neg_one_iff (n : Type*) [Fintype n] [DecidableEq n] :
    (∃ A : Matrix n n ℂ, A * A.map star = -1) ↔ Even (Fintype.card n) := by
  constructor
  · rintro ⟨A, h⟩
    by_contra hn
    have hd := congrArg det h
    rw [det_mul] at hd
    change A.det * ((starRingEnd ℂ).mapMatrix A).det = _ at hd
    rw [← RingHom.map_det, det_neg, det_one,
      mul_one, (Nat.not_even_iff_odd.mp hn).neg_one_pow, Complex.mul_conj] at hd
    have he : Complex.normSq A.det = -1 := by simpa using congrArg Complex.re hd
    exact (Complex.normSq_nonneg A.det).not_gt (by rw [he]; norm_num)
  · rintro ⟨k, hk⟩
    let e : n ≃ Fin k ⊕ Fin k := Fintype.equivOfCardEq (by simp [hk])
    refine ⟨(J (Fin k) ℂ).submatrix e e, ?_⟩
    rw [← submatrix_map, map_star_eq_map_starRingEnd, map_J, submatrix_mul_equiv,
      J_squared, submatrix_neg]
    exact congrArg Neg.neg (submatrix_one_equiv e)

/-- The relation at the lift of complex conjugation for a scalar cocharacter of
weight `m` is solvable exactly when the weight or the rank is even. -/
theorem exists_mul_map_star_eq_scalar_neg_one_zpow_iff (n : Type*) [Fintype n]
    [DecidableEq n] (m : ℤ) :
    (∃ A : Matrix n n ℂ, A * A.map star = scalar n ((-1 : ℂ) ^ m)) ↔
      Even m ∨ Even (Fintype.card n) := by
  rw [neg_one_zpow_eq_ite]
  by_cases hm : Even m
  · simp only [hm, ite_true, map_one, true_or, iff_true]
    refine ⟨1, ?_⟩
    rw [one_mul]
    exact Matrix.map_one star (star_zero _) (star_one _)
  · rw [ite_eq_right hm, map_neg, map_one, exists_mul_map_star_eq_neg_one_iff, or_iff_right hm]

end Matrix
