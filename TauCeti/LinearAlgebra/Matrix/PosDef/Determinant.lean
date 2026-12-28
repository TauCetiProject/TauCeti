/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.LinearAlgebra.Matrix.Condensation

/-!
# Positivity of the determinant of a matrix with positive quadratic form

A square matrix `N` over a linearly ordered commutative ring with `0 < x ⬝ᵥ N *ᵥ x` for every
`x ≠ 0` has positive determinant. The matrix need not be symmetric, so this does not follow from
`Matrix.PosDef.det_pos`, which asks for a Hermitian matrix. The proof is an induction on the size:
the condensation of `N` at its first entry again has positive quadratic form, and Chiò's identity
relates the two determinants.

## Main results

* `Matrix.det_pos_of_forall_dotProduct_mulVec_pos`: a positive quadratic form gives a positive
  determinant.
-/

public section

namespace Matrix

variable {K n : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The induction on the size behind `Matrix.det_pos_of_forall_dotProduct_mulVec_pos`. -/
private theorem det_pos_of_forall_dotProduct_mulVec_pos_fin :
    ∀ {m : ℕ} (N : Matrix (Fin m) (Fin m) K), (∀ x, x ≠ 0 → 0 < x ⬝ᵥ N *ᵥ x) → 0 < N.det
  | 0, N, _ => by simp
  | m + 1, N, hN => by
    have ha : 0 < N 0 0 := by
      simpa using hN (Pi.single 0 1) (by simp)
    -- The condensation of `N` at its first entry.
    set M : Matrix (Fin m) (Fin m) K :=
      of fun i j ↦ N 0 0 * N i.succ j.succ - N i.succ 0 * N 0 j.succ with hMdef
    have hM : 0 < M.det := by
      refine det_pos_of_forall_dotProduct_mulVec_pos_fin M fun y hy ↦ ?_
      set t : K := -((fun j ↦ N 0 j.succ) ⬝ᵥ y) with ht
      set x : Fin (m + 1) → K := Fin.cons t (N 0 0 • y)
      have hx : x ≠ 0 := fun h ↦ hy <| funext fun i ↦ by
        simpa [x, ha.ne'] using congrFun h i.succ
      have h0 : (N *ᵥ x) 0 = 0 := by
        simp only [x, mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ht,
          Pi.smul_apply, smul_eq_mul, mul_left_comm _ (N 0 0), ← Finset.mul_sum]
        ring
      have hsucc (i : Fin m) : (N *ᵥ x) i.succ = (M *ᵥ y) i := by
        have hM' : (M *ᵥ y) i = N 0 0 * (∑ j, N i.succ j.succ * y j) -
            N i.succ 0 * ∑ j, N 0 j.succ * y j := by
          simp only [M, mulVec, dotProduct, of_apply, sub_mul, Finset.sum_sub_distrib,
            Finset.mul_sum, mul_assoc]
        rw [hM']
        simp only [x, mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ht,
          Pi.smul_apply, smul_eq_mul, mul_left_comm _ (N 0 0), ← Finset.mul_sum]
        ring
      have hxNx : x ⬝ᵥ N *ᵥ x = N 0 0 * (y ⬝ᵥ M *ᵥ y) := by
        rw [dotProduct, Fin.sum_univ_succ, h0, mul_zero, zero_add, dotProduct, Finset.mul_sum]
        simp only [hsucc, x, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact pos_of_mul_pos_right (hxNx ▸ hN x hx) ha.le
    have h := mul_pos ha hM
    rw [hMdef, N.mul_det_condensation_eq_pow_mul_det] at h
    exact pos_of_mul_pos_right h (pow_pos ha m).le

/-- **A positive quadratic form gives a positive determinant.** If `0 < x ⬝ᵥ N *ᵥ x` for every
`x ≠ 0`, then `0 < det N`. The matrix `N` need not be symmetric. -/
theorem det_pos_of_forall_dotProduct_mulVec_pos [Fintype n] [DecidableEq n] (N : Matrix n n K)
    (hN : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ N *ᵥ x) : 0 < N.det := by
  set e := (Fintype.equivFin n).symm
  rw [← det_submatrix_equiv_self e N]
  refine det_pos_of_forall_dotProduct_mulVec_pos_fin _ fun x hx ↦ ?_
  have hx' : x ∘ e.symm ≠ 0 := fun h ↦ hx <| funext fun i ↦ by simpa using congrFun h (e i)
  have h := hN _ hx'
  rwa [submatrix_mulVec_equiv, ← comp_equiv_symm_dotProduct]

end Matrix
