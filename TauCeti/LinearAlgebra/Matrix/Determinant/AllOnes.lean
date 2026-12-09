/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic.FieldSimp
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Matrices with a power equal to the all-ones matrix

Let `A` be a square matrix on `N` indices over a field whose rows and columns all sum to `k`, and
some power of which is the all-ones matrix `J`, as for the adjacency matrix of a de Bruijn graph.
Removing from `A` its component `(k / N) • J` leaves a nilpotent matrix
(`Matrix.isNilpotent_sub_div_smul`), and so the Laplacian `k • 1 - A` plus `J` has determinant
`N * k ^ (N - 1)` (`Matrix.det_smul_one_sub_add_of_one`), with no eigenvalue computation.

The determinant comes from the factorization of `k • 1 - A + J` as the product of
`k • 1 - B`, for the nilpotent `B = A - (k / N) • J`, and a rank-one perturbation of the identity.
-/

public section

open Finset

namespace Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {A J : Matrix ι ι K} {k N : K}

/-- If `J * A = k • J`, `J * J = N • J` and `A ^ n = J`, then removing from `A` its component
`(k / N) • J` leaves a nilpotent matrix. -/
theorem isNilpotent_sub_div_smul {n : ℕ} (hN : N ≠ 0) (hJA : J * A = k • J)
    (hJJ : J * J = N • J) (hpow : A ^ n = J) : IsNilpotent (A - (k / N) • J) := by
  have hJB : J * (A - (k / N) • J) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hJA, hJJ, smul_smul, div_mul_cancel₀ _ hN, sub_self]
  -- `B * B = A * B`, so `B ^ (m + 1) = A ^ m * B`, and `A ^ n * B = J * B = 0`.
  have hBB : (A - (k / N) • J) * (A - (k / N) • J) = A * (A - (k / N) • J) := by
    rw [Matrix.sub_mul _ _ (A - (k / N) • J), Matrix.smul_mul, hJB, smul_zero, sub_zero]
  have hpowB (m : ℕ) : (A - (k / N) • J) ^ (m + 1) = A ^ m * (A - (k / N) • J) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Matrix.mul_assoc, hBB, ← Matrix.mul_assoc, ← pow_succ]
  exact ⟨n + 1, by rw [hpowB, hpow, hJB]⟩

/-- If `J * A = k • J` and `A ^ n = J` for the all-ones matrix `J` on `N` indices, with
`k ≠ 0` and `N ≠ 0` in the field, then `det (k • 1 - A + J) = N * k ^ (N - 1)`. -/
theorem det_smul_one_sub_add_of_one {n : ℕ} (hk : k ≠ 0)
    (hN : (Fintype.card ι : K) ≠ 0)
    (hJA : of (fun _ _ ↦ 1) * A = k • of (fun _ _ ↦ 1)) (hpow : A ^ n = of fun _ _ ↦ 1) :
    (k • 1 - A + of fun _ _ ↦ 1).det = Fintype.card ι * k ^ (Fintype.card ι - 1) := by
  -- `A` commutes with its power `J`, so `A * J = J * A = k • J`.
  have hAJ : A * of (fun _ _ ↦ 1) = k • of (fun _ _ ↦ 1) := by
    rw [← hJA, ← hpow]
    exact (Commute.self_pow A n).eq
  set N : K := ((Fintype.card ι : ℕ) : K)
  have hJJ : (of fun _ _ ↦ 1 : Matrix ι ι K) * of (fun _ _ ↦ 1) = N • of fun _ _ ↦ 1 := by
    ext
    simp [Matrix.mul_apply, N]
  set B := A - (k / N) • of fun _ _ ↦ (1 : K)
  -- Factor `k • 1 - A + J` through the nilpotent matrix `B`.
  have hfactor : k • 1 - A + of (fun _ _ ↦ 1) =
      (k • 1 - B) * (1 + vecMulVec ((1 / k - 1 / N) • fun _ ↦ 1) fun _ : ι ↦ 1) := by
    have hJ : vecMulVec ((1 / k - 1 / N) • fun _ : ι ↦ (1 : K)) (fun _ : ι ↦ 1) =
        (1 / k - 1 / N) • of fun _ _ ↦ 1 := by
      ext
      simp [vecMulVec_apply]
    rw [hJ]
    simp only [B, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hAJ, hJJ, smul_smul, smul_sub]
    match_scalars <;> field_simp
    ring
  rw [hfactor, det_mul, det_smul_one_sub_of_isNilpotent (isNilpotent_sub_div_smul hN hJA hJJ hpow),
    det_add_vecMulVec, adjugate_one, det_one, Matrix.one_mulVec]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_one, sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := Fintype.card ι) fun h ↦ hN (by simp [N, h])
  simp only [N, hm, pow_succ, Nat.succ_sub_one] at hN ⊢
  field_simp
  ring

end Matrix
