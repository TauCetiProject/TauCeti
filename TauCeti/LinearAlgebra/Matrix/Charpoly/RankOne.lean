/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import Mathlib.Tactic.Module

/-!
# Characteristic polynomials after a rank-one perturbation

If `A u = c u`, adding `u vᵀ` replaces one factor `X - c` of the characteristic
polynomial by `X - (c + vᵀu)`. The cross-multiplied identity holds over every commutative
ring, even for a zero vector or an empty matrix. It supports spectral comparisons without
the characteristic-zero assumption needed to recover characteristic polynomials from traces.
-/

public section

namespace Matrix

open Polynomial

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- A rank-one perturbation along an eigenvector replaces the characteristic-polynomial
factor `X - C c` by `X - C (c + v ⬝ᵥ u)`, in cross-multiplied form. -/
theorem charpoly_add_vecMulVec_of_mulVec_eq_smul {A : Matrix ι ι R} {u : ι → R} {c : R}
    (hu : A *ᵥ u = c • u) (v : ι → R) :
    (X - C c) * (A + vecMulVec u v).charpoly =
      (X - C (c + v ⬝ᵥ u)) * A.charpoly := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [dotProduct]
  | inr h =>
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
    let U := vecMulVec (C ∘ u) (C ∘ v)
    let a : R[X] := X - C (c + v ⬝ᵥ u)
    have hU : A.charmatrix * U = (X - C c) • U := by
      have hmap : A.map C *ᵥ (C ∘ u) = C c • (C ∘ u) := by
        funext i
        simpa [← RingHom.map_mulVec, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
          using congrArg C (congrFun hu i)
      simp only [charmatrix, RingHom.mapMatrix_apply, sub_mulVec, mul_vecMulVec,
        scalar_apply, diagonal_const_mulVec, hmap, smul_vecMulVec, sub_vecMulVec, sub_smul, U]
    have hch : (A + vecMulVec u v).charmatrix = A.charmatrix - U := by
      ext i j
      simp [charmatrix, U, vecMulVec_apply, map_add, map_mul, sub_add_eq_sub_sub]
    -- Multiply by a scalar plus a rank-one matrix, whose determinant is explicit.
    have hmul : (A.charmatrix - U) * (a • 1 + U) = a • A.charmatrix := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, mul_one, hU,
        vecMulVec_mul_vecMulVec, vecMulVec_smul, U]
      have hd : (C ∘ v) ⬝ᵥ (C ∘ u) = C (v ⬝ᵥ u) := by
        simp [dotProduct, map_sum, map_mul]
      rw [hd]
      dsimp [a]
      simp only [map_add]
      module
    have hdet : (a • (1 : Matrix ι ι R[X]) + U).det =
        a ^ (Fintype.card ι - 1) * (X - C c) := by
      rw [det_smul_one_add_vecMulVec]
      simp only [hn, Nat.succ_sub_one, pow_succ, ← RingHom.map_dotProduct]
      dsimp [a]
      rw [dotProduct_comm u v]
      simp only [map_add]
      ring
    have hd := congrArg Matrix.det hmul
    rw [det_mul, hdet, det_smul, ← hch] at hd
    -- The extra power cancels because its base is monic, even over rings with zero divisors.
    apply ((monic_X_sub_C (c + v ⬝ᵥ u)).isRegular.pow (Fintype.card ι - 1)).left
    simpa only [hn, Nat.succ_sub_one, pow_succ, a, charpoly, mul_assoc, mul_left_comm, mul_comm]
      using hd

end Matrix
