/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.End.Fitting.Matrix

/-!
# The Weierstrass form of a regular matrix pencil

A *Weierstrass form* of the pencil `λ B + A` of square matrices over a commutative ring, the
pencil of the linear differential-algebraic equation `B u' + A u = d`, consists of invertible
matrices `P`, `Q`, a splitting `n = r + q` of the indices, a block `C` and a nilpotent block `N`
with

  `P B Q = diag (1, N)` and `P A Q = diag (C, 1)`.

In these coordinates the equation splits into the ordinary differential equation `y' + C y = ·`
and the algebraic part `N w' + w = ·`. Over a field, every regular pencil, one with
`det (λ B + A) ≠ 0` for some `λ`, has a Weierstrass form: with `D = λ B + A` invertible, the
Fitting decomposition of `D⁻¹ B` (`Module.End.exists_basis_toMatrix_eq_fromBlocks`) gives the two
blocks, which are then normalized.

## Main definitions

* `TauCeti.WeierstrassForm B A`: the data of a Weierstrass form of the pencil `λ B + A`.

## Main results

* `TauCeti.nonempty_weierstrassForm`: a regular pencil has a Weierstrass form.

## References

* E. Hairer, G. Wanner, *Solving Ordinary Differential Equations II*, 2nd ed., Springer, 1996,
  Theorem VII.1.1.
* P. Kunkel, V. Mehrmann, *Differential-Algebraic Equations*, EMS, 2006, Theorem 2.1.7.

The proof is adapted from `NASC.exists_weierstrassDecomposition` in
`NASC/StiffAndGeometric/StiffEquations.lean` of lean-NASC (https://github.com/bjbraams/lean-NASC).
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {K : Type*} {n : ℕ}

/-- A *Weierstrass form* of the pencil `λ B + A`, the pencil of `B u' + A u = d`: invertible `P`,
`Q` and a splitting `n = r + q` of the indices with `P B Q = diag (1, N)` and
`P A Q = diag (C, 1)`, `N` nilpotent. -/
structure WeierstrassForm [CommRing K] (B A : Matrix (Fin n) (Fin n) K) where
  /-- The size of the differential block. -/
  r : ℕ
  /-- The size of the nilpotent block. -/
  q : ℕ
  /-- The splitting of the indices. -/
  e : Fin r ⊕ Fin q ≃ Fin n
  /-- The left transformation. -/
  P : Matrix (Fin n) (Fin n) K
  /-- The right transformation. -/
  Q : Matrix (Fin n) (Fin n) K
  /-- The differential block. -/
  C : Matrix (Fin r) (Fin r) K
  /-- The nilpotent block. -/
  N : Matrix (Fin q) (Fin q) K
  /-- The left transformation is invertible. -/
  isUnit_det_P : IsUnit P.det
  /-- The right transformation is invertible. -/
  isUnit_det_Q : IsUnit Q.det
  /-- The algebraic block is nilpotent. -/
  isNilpotent_N : IsNilpotent N
  /-- The transformed leading matrix is `diag (1, N)`. -/
  eq_B : P * B * Q = reindex e e (fromBlocks 1 0 0 N)
  /-- The transformed matrix `A` is `diag (C, 1)`. -/
  eq_A : P * A * Q = reindex e e (fromBlocks C 0 0 1)

/-- **Existence of the Weierstrass form**: a regular pencil, one with `det (λ B + A) ≠ 0` for
some `λ`, has a Weierstrass form. -/
theorem nonempty_weierstrassForm [Field K] {B A : Matrix (Fin n) (Fin n) K}
    (hreg : ∃ lam : K, (lam • B + A).det ≠ 0) : Nonempty (WeierstrassForm B A) := by
  classical
  obtain ⟨z, hz⟩ := hreg
  set D := z • B + A
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr hz
  obtain ⟨r, s, e, T, Q, R, S, hTQ, hR, hS, hB⟩ := Matrix.exists_mul_mul_eq_reindex_fromBlocks
    (D⁻¹ * B)
  have hre (X Y : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K) :
      reindex e e X * reindex e e Y = reindex e e (X * Y) := by
    simp only [reindex_apply, submatrix_mul_equiv]
  have hA : T * (D⁻¹ * A) * Q = reindex e e (fromBlocks (1 - z • R) 0 0 (1 - z • S)) := by
    have hDA : D⁻¹ * A = 1 - z • (D⁻¹ * B) := by
      refine eq_sub_of_add_eq' ?_
      simpa only [D, Matrix.mul_add, Matrix.mul_smul] using Matrix.nonsing_inv_mul D hD
    have hblk : fromBlocks (1 - z • R) 0 0 (1 - z • S) = 1 - z • fromBlocks R 0 0 S := by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    simp only [hDA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hTQ, Matrix.mul_smul,
      Matrix.smul_mul, hB, hblk]
    ext i j
    simp [Matrix.one_apply]
  -- Normalize the two diagonal blocks of `D⁻¹ B` and `D⁻¹ A`.
  have hM : IsUnit (1 - z • S) := (hS.smul z).isUnit_one_sub
  have hMd : IsUnit (1 - z • S).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  set W := reindex e e (fromBlocks R⁻¹ 0 0 (1 - z • S)⁻¹)
  refine ⟨⟨r, s, e, W * T * D⁻¹, Q, R⁻¹ * (1 - z • R), (1 - z • S)⁻¹ * S, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [det_mul, W, det_reindex_self, det_fromBlocks_zero₂₁] using
      ((isUnit_nonsing_inv_det _ hR).mul (isUnit_nonsing_inv_det _ hMd)).mul
        (isUnit_det_of_right_inverse hTQ) |>.mul (isUnit_nonsing_inv_det _ hD)
  · exact isUnit_det_of_left_inverse hTQ
  · obtain ⟨k, hk⟩ := hS
    have hcomm : Commute (1 - z • S) S :=
      (Commute.one_left S).sub_left ((Commute.refl S).smul_left z)
    obtain ⟨_⟩ := hM.nonempty_invertible
    replace hcomm : Commute (1 - z • S)⁻¹ S := invOf_eq_nonsing_inv (1 - z • S) ▸ hcomm.invOf_left
    exact ⟨k, by rw [hcomm.mul_pow, hk, Matrix.mul_zero]⟩
  · rw [show W * T * D⁻¹ * B * Q = W * (T * (D⁻¹ * B) * Q) by simp only [Matrix.mul_assoc], hB,
      hre, fromBlocks_multiply]
    simp [Matrix.nonsing_inv_mul _ hR]
  · rw [show W * T * D⁻¹ * A * Q = W * (T * (D⁻¹ * A) * Q) by simp only [Matrix.mul_assoc], hA,
      hre, fromBlocks_multiply]
    simp [Matrix.nonsing_inv_mul _ hMd]

end TauCeti
