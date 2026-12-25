/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Endomorphisms positive for a positive bilinear form have positive determinant

Let `W` be a vector space over a linearly ordered field `K` and `B` a bilinear form on `W` with
`0 < B x x` for every `x ≠ 0`, for instance a real inner product. If an endomorphism `T` satisfies
`0 < B x (T x)` for every `x ≠ 0`, then `det T > 0`
(`LinearMap.det_pos_of_forall_pos`). Neither `B` nor `T` need be symmetric. The reason is that a
square matrix `N` over `K` with `0 < x ⬝ᵥ N *ᵥ x` for every `x ≠ 0` has positive determinant, by
induction on its size through the Schur complement of its first entry; `T` is compared with the
identity through the matrices of `B` and of `B x (T y)`. When `W` is infinite-dimensional,
`det T = 1` by the convention of `LinearMap.det`.

The typical use compares two identifications of a pair of spaces of the same dimension. If
`β : W × U → K` is bilinear and `e : W ≃ U` and `φ : W → U` are linear with `0 < β x (e x)` and
`0 < β x (φ x)` for every `x ≠ 0`, then the endomorphism `e⁻¹ ∘ φ` of `W` has positive determinant
(`LinearMap.det_pos_of_forall_pos_of_forall_pos`). When `W` is finite-dimensional, `e⁻¹ ∘ φ` is
therefore an automorphism, and over `ℝ` this says that `e` and `φ` carry each orientation of `W` to
the same orientation of `U`. For instance, two isomorphisms from the kernel of an operator onto its
cokernel, each positive for a pairing of the kernel with the cokernel, induce the same orientation
of its determinant line.

## Main results

* `LinearMap.det_pos_of_forall_pos`: `0 < B x x` and `0 < B x (T x)` for `x ≠ 0` give
  `0 < det T`.
* `LinearMap.det_pos_of_forall_pos_of_forall_pos`: for two maps positive for the same pairing, the
  endomorphism comparing them has positive determinant.
-/

public section

open Matrix Module

/-- A square matrix over a linearly ordered field whose quadratic form is positive on nonzero
vectors, not necessarily symmetric, has positive determinant. -/
private theorem det_pos_of_forall_dotProduct_mulVec_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : ∀ {n : ℕ} (N : Matrix (Fin n) (Fin n) K),
      (∀ x, x ≠ 0 → 0 < x ⬝ᵥ N *ᵥ x) → 0 < N.det
  | 0, N, _ => by simp
  | n + 1, N, hN => by
    have ha : 0 < N 0 0 := by
      simpa using hN (Pi.single 0 1) (by simp)
    -- Clear the first column below `N 0 0`; the remaining block is the Schur complement.
    set M : Matrix (Fin n) (Fin n) K :=
      of fun i j ↦ N i.succ j.succ - N i.succ 0 / N 0 0 * N 0 j.succ
    set N' : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      of (Fin.cons (N 0) fun i j ↦ N i.succ j - N i.succ 0 / N 0 0 * N 0 j)
    have hdet : N.det = N'.det := by
      refine det_eq_of_forall_row_eq_smul_add_const
        (Fin.cons 0 fun i ↦ N i.succ 0 / N 0 0) 0 (Fin.cons_zero _ _) fun i j ↦ ?_
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [N']
    have hN' : N'.det = N 0 0 * M.det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ]
      have h0 (i : Fin n) : N' i.succ 0 = 0 := by simp [N', ha.ne']
      have hsub : N'.submatrix Fin.succ Fin.succ = M := by
        ext i j
        simp [N', M]
      simp [h0, hsub, show N' 0 0 = N 0 0 by simp [N']]
    have hM : 0 < M.det := by
      refine det_pos_of_forall_dotProduct_mulVec_pos M fun y hy ↦ ?_
      set t : K := -((fun j ↦ N 0 j.succ) ⬝ᵥ y) / N 0 0 with ht
      have hx : (Fin.cons t y : Fin (n + 1) → K) ≠ 0 := fun h ↦
        hy <| funext fun i ↦ by simpa using congrFun h i.succ
      have h0 : (N *ᵥ Fin.cons t y) 0 = 0 := by
        simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ht]
        rw [mul_div_cancel₀ _ ha.ne', neg_add_cancel]
      have hsucc (i : Fin n) : (N *ᵥ Fin.cons t y) i.succ = (M *ᵥ y) i := by
        have hM' : (M *ᵥ y) i = (∑ j, N i.succ j.succ * y j) -
            N i.succ 0 / N 0 0 * ∑ j, N 0 j.succ * y j := by
          simp only [M, mulVec, dotProduct, of_apply, sub_mul, Finset.sum_sub_distrib,
            Finset.mul_sum, mul_assoc]
        rw [hM']
        simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ht]
        ring
      have h := hN _ hx
      simpa only [dotProduct, Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ, h0,
        mul_zero, zero_add, hsucc] using h
    rw [hdet, hN']
    exact mul_pos ha hM

namespace LinearMap

variable {K W U : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup W]
  [Module K W] [AddCommGroup U] [Module K U]

/-- **An endomorphism positive for a positive bilinear form has positive determinant.** If
`0 < B x x` and `0 < B x (T x)` for every `x ≠ 0`, then `0 < det T`. Neither `B` nor `T` need be
symmetric, and `W` may be infinite-dimensional, where `det T = 1` by convention. -/
theorem det_pos_of_forall_pos (B : W →ₗ[K] W →ₗ[K] K) {T : W →ₗ[K] W}
    (hB : ∀ x, x ≠ 0 → 0 < B x x) (hT : ∀ x, x ≠ 0 → 0 < B x (T x)) : 0 < T.det := by
  by_contra hneg
  -- The determinant is `1` unless `W` is finite-dimensional.
  have : FiniteDimensional K W := finite_of_det_ne_one fun h ↦ hneg (h ▸ one_pos)
  set b := finBasis K W
  have hpos (C : W →ₗ[K] W →ₗ[K] K) (hC : ∀ x, x ≠ 0 → 0 < C x x) :
      0 < (toMatrix₂ b b C).det := by
    refine det_pos_of_forall_dotProduct_mulVec_pos _ fun x hx ↦ ?_
    have h := hC (b.equivFun.symm x) (b.equivFun.symm.map_ne_zero_iff.2 hx)
    have hr : ⇑(b.repr (b.equivFun.symm x)) = x := b.equivFun.apply_symm_apply x
    rwa [apply_eq_dotProduct_toMatrix₂_mulVec b b, hr] at h
  have h := hpos (B.compl₂ T) (by simpa using hT)
  rw [toMatrix₂_compl₂ b b b, Matrix.det_mul, det_toMatrix] at h
  exact hneg (pos_of_mul_pos_right h (hpos B hB).le)

/-- **Two maps positive for one pairing compare with positive determinant.** For a bilinear pairing
`β` of `W` with `U`, a linear equivalence `e : W ≃ U` and a linear map `φ : W → U` with
`0 < β x (e x)` and `0 < β x (φ x)` for every `x ≠ 0`, the endomorphism `e⁻¹ ∘ φ` of `W` has
positive determinant. When `W` is finite-dimensional and `K = ℝ`, this says that `e` and `φ` carry
each orientation of `W` to the same orientation of `U`; when `W` is infinite-dimensional, the
determinant is `1` by convention. -/
theorem det_pos_of_forall_pos_of_forall_pos (β : W →ₗ[K] U →ₗ[K] K) (e : W ≃ₗ[K] U)
    {φ : W →ₗ[K] U} (he : ∀ x, x ≠ 0 → 0 < β x (e x)) (hφ : ∀ x, x ≠ 0 → 0 < β x (φ x)) :
    0 < (e.symm.toLinearMap ∘ₗ φ).det :=
  det_pos_of_forall_pos (β.compl₂ e.toLinearMap) he fun x hx => by
    simpa using hφ x hx

end LinearMap
