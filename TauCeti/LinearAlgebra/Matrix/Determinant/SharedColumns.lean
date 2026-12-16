/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinants modulo shared vectors

Let `N` be a square matrix over a normed field, indexed by a linearly ordered type, and let
`e : m → n` pick out some of the basis vectors. Suppose that `q` is a left inverse of the
inclusion `e` (`q.submatrix id e = 1`) and that for every index `b` outside the range of `e`
`N` maps a vector `x'` to a vector `x = N x'` in the kernel of `q`, where `x` and `x'` have last
nonzero coefficient at `b`, of the same norm. Then `‖det N‖ = ‖det (q * N.submatrix id e)‖`
(`Matrix.norm_det_eq_norm_det_mul_submatrix`): the determinant of `N` can be computed on the
columns `e` alone, modulo the vectors that `N` maps into the kernel of `q`.

This is the linear algebra behind the computation of the volume ratio of two frames modulo the
vectors that the two flags share.

Adapted from `New.RealPlace.norm_det_eq_norm_det_mul_inclMatrix` in
`src/New/Spanning/RemainingTerms/OneRealPlace.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean.
-/

public section

open Matrix

namespace Matrix

variable {𝕜 n m : Type*} [NormedField 𝕜] [Fintype n] [LinearOrder n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

/-- **A determinant modulo shared vectors.** Let `q` be a left inverse of the inclusion `e`,
`q.submatrix id e = 1`. Suppose that for every index `b` outside the range of `e`, `N` maps a
vector `x'` to a vector `x` in the kernel of `q`, where `x` and `x'` vanish above `b` and have
coefficients of the same nonzero norm at `b`. Then `‖det N‖ = ‖det (q * N.submatrix id e)‖`. -/
theorem norm_det_eq_norm_det_mul_submatrix {e : m → n} {N : Matrix n n 𝕜} {q : Matrix m n 𝕜}
    (hq : q.submatrix id e = 1)
    (h_off : ∀ b, b ∉ Set.range e → ∃ x x' : n → 𝕜, N *ᵥ x' = x ∧ q *ᵥ x = 0 ∧
      ‖x b‖ = ‖x' b‖ ∧ x' b ≠ 0 ∧ ∀ a, b < a → x a = 0 ∧ x' a = 0) :
    ‖N.det‖ = ‖(q * N.submatrix id e).det‖ := by
  -- `N` and `M = 1 + (N e - e) q` differ by two triangular changes of basis whose diagonals
  -- have entries of equal norms.
  let E : Matrix n m 𝕜 := (1 : Matrix n n 𝕜).submatrix id e
  have hqE : q * E = 1 := by rw [← hq]; ext; simp [E, Matrix.mul_apply, Matrix.one_apply]
  have hNE : N * E = N.submatrix id e := by ext; simp [E, Matrix.mul_apply, Matrix.one_apply]
  let M : Matrix n n 𝕜 := 1 + (N * E - E) * q
  have h_col (b : n) : ∃ x x' : n → 𝕜, N *ᵥ x' = M *ᵥ x ∧ ‖x b‖ = ‖x' b‖ ∧ x' b ≠ 0 ∧
      ∀ a, b < a → x a = 0 ∧ x' a = 0 := by
    by_cases hb : b ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hb
      have h_single : Pi.single (e l) (1 : 𝕜) = E *ᵥ Pi.single l 1 := by
        ext k; simp [E, Matrix.one_apply, Pi.single_apply]
      refine ⟨Pi.single (e l) 1, Pi.single (e l) 1, ?_, rfl, by simp,
        fun a ha ↦ by simp [ha.ne']⟩
      simp only [h_single, mulVec_mulVec, M, Matrix.add_mul, Matrix.mul_assoc, hqE,
        Matrix.one_mul, Matrix.mul_one, add_sub_cancel]
    · obtain ⟨x, x', h_map, h_ker, h_lead⟩ := h_off b hb
      exact ⟨x, x', by simp [M, add_mulVec, ← mulVec_mulVec, h_ker, h_map], h_lead⟩
  choose x x' h_eq h_norm h_ne h_above using h_col
  have h_mat : N * of (fun a b ↦ x' b a) = M * of (fun a b ↦ x b a) := by
    ext a b; simpa [mulVec, dotProduct, Matrix.mul_apply] using congrFun (h_eq b) a
  have h_dets : ‖N.det‖ * ∏ b, ‖x' b b‖ = ‖M.det‖ * ∏ b, ‖x' b b‖ := by
    have hX : ‖(of fun a b ↦ x b a).det‖ = ∏ b, ‖x' b b‖ := by
      rw [det_of_isUpperTriangular (M := of fun a b ↦ x b a) fun a b hab ↦ (h_above b a hab).1]
      simp [h_norm]
    have hX' : ‖(of fun a b ↦ x' b a).det‖ = ∏ b, ‖x' b b‖ := by
      rw [det_of_isUpperTriangular (M := of fun a b ↦ x' b a) fun a b hab ↦ (h_above b a hab).2]
      simp
    simpa [det_mul, hX, hX'] using congrArg (‖det ·‖) h_mat
  rw [mul_left_inj' (Finset.prod_ne_zero_iff.2 fun b _ ↦ norm_ne_zero_iff.2 (h_ne b))] at h_dets
  rw [h_dets, det_one_add_mul_comm, Matrix.mul_sub, hqE, add_sub_cancel, hNE]

end Matrix
