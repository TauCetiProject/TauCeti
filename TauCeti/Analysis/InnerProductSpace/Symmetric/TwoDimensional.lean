/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Identities for symmetric operators in dimension two

For a symmetric endomorphism of a two-dimensional real inner product space, its squared
Hilbert–Schmidt norm times `‖v‖²` is
`2 ‖A v‖² - 2 ⟪A v, v⟫ tr A + (tr A)² ‖v‖²`.

The Hilbert–Schmidt norm is expressed as the double sum of squared matrix coefficients in an
arbitrary orthonormal basis. The identity holds for every vector, including zero.

Its determinant is read off any pair of vectors through their Gram determinant:
`⟪A u, u⟫ ⟪A v, v⟫ - ⟪A u, v⟫² = det A · det Gram(u, v)`
(`LinearMap.IsSymmetric.inner_mul_inner_sub_inner_sq_eq_det_mul_det_gram`), for all `u, v`.

Adapted from Otis Chodosh's formalization in
`ForTauCeti/Analysis/InnerProductSpace/Symmetric/TwoDimensional.lean` in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory)
(commit `4c7bbc449a836e5e574058ccf0ac3f5110a99bd4`).
-/

public section

open Module
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E →ₗ[ℝ] E}

/-- A symmetric operator in dimension two satisfies this identity relating its squared
Hilbert–Schmidt norm, trace, and value on an arbitrary vector. -/
theorem sum_sq_inner_apply_mul_norm_sq_eq (hA : A.IsSymmetric)
    (b : OrthonormalBasis (Fin 2) ℝ E) (v : E) :
    (∑ i, ∑ j, ⟪A (b i), b j⟫_ℝ ^ 2) * ‖v‖ ^ 2 =
      2 * ‖A v‖ ^ 2 - 2 * ⟪A v, v⟫_ℝ * LinearMap.trace ℝ E A +
        (LinearMap.trace ℝ E A) ^ 2 * ‖v‖ ^ 2 := by
  have hsym : ⟪A (b 1), b 0⟫_ℝ = ⟪A (b 0), b 1⟫_ℝ :=
    (hA (b 1) (b 0)).trans (real_inner_comm (b 1) (A (b 0))).symm
  have hAv (i : Fin 2) : ⟪A v, b i⟫_ℝ =
      ⟪b 0, v⟫_ℝ * ⟪A (b 0), b i⟫_ℝ +
        ⟪b 1, v⟫_ℝ * ⟪A (b 1), b i⟫_ℝ := by
    have h := congrArg (fun w ↦ inner ℝ (A w) (b i)) (b.sum_repr' v)
    simpa only [Fin.sum_univ_two, map_add, map_smul, inner_add_left,
      real_inner_smul_left] using h.symm
  simp_rw [← b.sum_sq_inner_left v, ← b.sum_sq_inner_left (A v)]
  rw [← b.sum_inner_mul_inner (A v) v]
  simp only [LinearMap.trace_eq_sum_inner A b, Fin.sum_univ_two, hAv,
    real_inner_comm v (b 0), real_inner_comm v (b 1),
    real_inner_comm (b 0) (A (b 0)), real_inner_comm (b 1) (A (b 1)), hsym]
  ring

/-- The independent case of
`LinearMap.IsSymmetric.inner_mul_inner_sub_inner_sq_eq_det_mul_det_gram`, in the basis `u, v`. -/
private theorem inner_mul_inner_sub_inner_sq_eq_det_mul_det_gram_of_linearIndependent
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hV : finrank ℝ V = 2)
    {S : V →ₗ[ℝ] V} (hS : S.IsSymmetric) {u v : V} (huv : LinearIndependent ℝ ![u, v]) :
    ⟪S u, u⟫_ℝ * ⟪S v, v⟫_ℝ - ⟪S u, v⟫_ℝ ^ 2 =
      LinearMap.det S * (Matrix.gram ℝ ![u, v]).det := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  let b : Basis (Fin 2) ℝ V := basisOfLinearIndependentOfCardEqFinrank huv (by simp [hV])
  have hb : ∀ i, b i = ![u, v] i := fun i ↦ by simp [b]
  set A := LinearMap.toMatrix b b S
  -- `S (b j) = ∑ i, A i j • b i`.
  have hS' (j : Fin 2) : S (b j) = A 0 j • u + A 1 j • v := by
    rw [← b.sum_repr (S (b j)), Fin.sum_univ_two, hb 0, hb 1]
    simp [A, LinearMap.toMatrix_apply]
  have hu : S u = A 0 0 • u + A 1 0 • v := by simpa [hb] using hS' 0
  have hv : S v = A 0 1 • u + A 1 1 • v := by simpa [hb] using hS' 1
  -- Symmetry of `S` splits the square of the off-diagonal entry into its two matrix entries.
  have hsq : ⟪S u, v⟫_ℝ ^ 2 = ⟪S u, v⟫_ℝ * ⟪S v, u⟫_ℝ := by
    rw [sq, hS u v, real_inner_comm]
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, Matrix.det_fin_two, hsq]
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hu, hv]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm u v]
  ring

/-- **The determinant of a self-adjoint operator on a plane, through any pair of vectors.** If `V`
has dimension two and `S` is self-adjoint, then
`⟪S u, u⟫ ⟪S v, v⟫ - ⟪S u, v⟫² = det S · det Gram(u, v)` for all `u, v`; both sides vanish when
`u, v` are linearly dependent. -/
theorem inner_mul_inner_sub_inner_sq_eq_det_mul_det_gram
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hV : finrank ℝ V = 2)
    {S : V →ₗ[ℝ] V} (hS : S.IsSymmetric) (u v : V) :
    ⟪S u, u⟫_ℝ * ⟪S v, v⟫_ℝ - ⟪S u, v⟫_ℝ ^ 2 =
      LinearMap.det S * (Matrix.gram ℝ ![u, v]).det := by
  by_cases huv : LinearIndependent ℝ ![u, v]
  · exact inner_mul_inner_sub_inner_sq_eq_det_mul_det_gram_of_linearIndependent hV hS huv
  rcases eq_or_ne u 0 with rfl | hu
  · simp [Matrix.det_fin_two, Matrix.gram_apply]
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, a • u = v := by
    simpa [LinearIndependent.pair_iff' hu] using huv
  simp only [Matrix.det_fin_two, Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

end LinearMap.IsSymmetric
