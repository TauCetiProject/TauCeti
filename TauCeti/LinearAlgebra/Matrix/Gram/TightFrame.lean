/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Integral tight frames from Gram matrices

If the Gram matrix of an integral tensor embedding has an inverse after clearing a scalar
`c`, the cleared orthogonal projections of the ambient coordinate vectors give an integral
family. It reconstructs each vector with frame bound `c²` and each member has squared length at
most `c²`. The same construction applies with redundant ambient coordinates.

The application to Weyl modules follows the projection argument of
`New.GL.exists_tightFrame` in lsernau/grh-lean (`72fead1`, `Lib/GLn/SchurModule/GramMatrix.lean`).
-/

public section

open scoped BigOperators Matrix
open nonZeroDivisors

namespace Matrix

/-- A scaled right inverse of the Gram matrix `Bᵀ * B` gives the synthesis matrix `F` of a
`c²`-tight frame. Each column of `B * F` has squared coordinate length at most `c²`.
The equation `Bᵀ * B * F = c • Bᵀ` identifies the frame as cleared projections. -/
theorem exists_tightFrame_of_gram_mul_eq_smul_one {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (B : Matrix m n R) {D : Matrix n n R} {c : R}
    (h : Bᵀ * B * D = c • 1) :
    ∃ F : Matrix n m R, Bᵀ * B * F = c • Bᵀ ∧
      F * Fᵀ * (Bᵀ * B) = c ^ 2 • 1 ∧ ∀ i, ∑ j, (B * F) j i ^ 2 ≤ c ^ 2 := by
  by_cases hc : c = 0
  · refine ⟨0, ?_⟩
    simp [hc]
  let G := Bᵀ * B
  let F := D * Bᵀ
  have hG : G.IsSymm := isSymm_transpose_mul_self B
  have hD : D * G = c • 1 := (mul_eq_smul_one_comm (mem_nonZeroDivisors_of_ne_zero hc)).mp h
  have hF : G * F = c • Bᵀ := by
    simp only [F, ← Matrix.mul_assoc, G, h, smul_mul, Matrix.one_mul]
  have hFt : Fᵀ * G = c • B := by
    simpa only [transpose_mul, hG.eq, transpose_smul, transpose_transpose] using congr(($hF)ᵀ)
  refine ⟨F, hF, ?_, fun i ↦ ?_⟩
  · calc
      F * Fᵀ * G = F * (Fᵀ * G) := Matrix.mul_assoc ..
      _ = c • (D * G) := by rw [hFt, Matrix.mul_smul, ← Matrix.mul_assoc]
      _ = c ^ 2 • 1 := by rw [hD, smul_smul, pow_two]
  · let P := B * F
    -- The cleared projection has column Gram matrix `c • P`.
    have hP : Pᵀ * P = c • P := calc
      (B * F)ᵀ * (B * F) = (Fᵀ * G) * F := by
        simp only [transpose_mul, Matrix.mul_assoc, G]
      _ = c • P := by rw [hFt, smul_mul]
    have hdiag : ∑ j, P j i ^ 2 = c * P i i := by
      simpa only [Matrix.mul_apply, transpose_apply, pow_two, Matrix.smul_apply, smul_eq_mul]
        using congrFun (congrFun hP i) i
    have hi : P i i ^ 2 ≤ c * P i i := hdiag ▸
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (P j i)) (Finset.mem_univ i)
    rw [hdiag]
    nlinarith [sq_nonneg (c - P i i)]

/-- The integral frame supplied by a cleared inverse reconstructs vectors in the complex
Hermitian form of `Bᵀ * B`. Its squared lengths in that form are bounded by the frame constant.
The family is indexed by the rows of `B`, even when they are redundant. -/
theorem exists_int_tightFrame_of_gram_mul_eq_smul_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℤ)
    {D : Matrix n n ℤ} {c : ℤ} (h : Bᵀ * B * D = c • 1) :
    ∃ e : m → n → ℤ,
      (∀ x : n → ℂ, ∑ i, (star (fun j ↦ (e i j : ℂ)) ⬝ᵥ
        ((Bᵀ * B).map (Int.castRingHom ℂ) *ᵥ x)) • (fun j ↦ (e i j : ℂ)) =
          (c : ℂ) ^ 2 • x) ∧
      ∀ i, (star (fun j ↦ (e i j : ℂ)) ⬝ᵥ
        ((Bᵀ * B).map (Int.castRingHom ℂ) *ᵥ (fun j ↦ (e i j : ℂ)))).re ≤ (c : ℝ) ^ 2 := by
  obtain ⟨F, _, hframe, hnorm⟩ := B.exists_tightFrame_of_gram_mul_eq_smul_one h
  let G := (Bᵀ * B).map (Int.castRingHom ℂ)
  let E := F.map (Int.castRingHom ℂ)
  have hstar (i : m) : star (fun j ↦ (F.col i j : ℂ)) = fun j ↦ (F.col i j : ℂ) := by
    funext j
    exact star_intCast _
  refine ⟨F.col, fun x ↦ ?_, fun i ↦ ?_⟩
  · have he : E * Eᵀ * G = (c : ℂ) ^ 2 • 1 := by
      have hm := congr(Matrix.map $hframe (Int.castRingHom ℂ))
      simp only [Matrix.map_mul (f := Int.castRingHom ℂ), transpose_map,
        Matrix.map_smul' _ _ _ (map_mul (Int.castRingHom ℂ)), map_pow,
        Matrix.map_one _ (map_zero (Int.castRingHom ℂ)) (map_one (Int.castRingHom ℂ))] at hm
      simpa only [E, G, Matrix.map_mul (f := Int.castRingHom ℂ), transpose_map, Int.coe_castRingHom]
        using hm
    calc
      _ = E *ᵥ (Eᵀ *ᵥ (G *ᵥ x)) := by
        rw [mulVec_eq_sum (M := E)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcol : Eᵀ i = fun j ↦ (F.col i j : ℂ) := by
          funext j
          simp only [E, transpose_apply, map_apply, Int.coe_castRingHom, col_apply]
        rw [mulVec_apply, row_apply', hcol, hstar, op_smul_eq_smul]
      _ = _ := by simp only [mulVec_mulVec, ← Matrix.mul_assoc, he, smul_mulVec, one_mulVec]
  · let v := F.col i
    have he : (v ⬝ᵥ (Bᵀ * B) *ᵥ v) = ∑ j, (B * F) j i ^ 2 := by
      rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
      simp only [dotProduct, ← col_mul_eq_mulVec_col, v, col_apply, pow_two]
    have hcast : (Int.castRingHom ℂ) (v ⬝ᵥ (Bᵀ * B) *ᵥ v) =
        (fun j ↦ (v j : ℂ)) ⬝ᵥ G *ᵥ (fun j ↦ (v j : ℂ)) := by
      rw [RingHom.map_dotProduct]
      congr 1
      exact funext fun j ↦ RingHom.map_mulVec _ _ _ j
    have hnorm' : v ⬝ᵥ (Bᵀ * B) *ᵥ v ≤ c ^ 2 := he ▸ hnorm i
    rw [hstar, ← hcast]
    simpa only [Int.coe_castRingHom, Complex.intCast_re, Int.cast_pow] using
      (Int.cast_le.mpr hnorm' : ((v ⬝ᵥ (Bᵀ * B) *ᵥ v : ℤ) : ℝ) ≤ ((c ^ 2 : ℤ) : ℝ))

end Matrix
