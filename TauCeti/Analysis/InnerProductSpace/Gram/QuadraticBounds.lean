/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Quadratic-form bounds for Gram matrices

`Matrix.sum_mul_inner_nonneg_of_quadratic_nonneg` and
`Matrix.weighted_norm_sq_le_sum_inner_of_quadratic_le` show that nonnegativity and weighted
lower bounds, respectively, for the scalar quadratic form of a real matrix `M` give lower
bounds on `∑ i, ∑ j, M i j * ⟪u i, u j⟫_ℝ` for families `u` in a real inner product space.
These bounds transfer matrix conditions on Butcher tableaux to stage differences in
Runge–Kutta stability estimates.

`Matrix.PosDef.sum_mul_inner_pos` is the strict counterpart for complex families: for a real
positive definite `G` and a nonzero `V : ι → ℂ`, `∑ i, ∑ j, G i j * ⟪V i, V j⟫_ℝ` is positive,
since it is the real part of the quadratic form of the complexification of `G` at `V`.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Matrix

variable {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real matrix whose scalar quadratic form is nonnegative has nonnegative pairing
with the Gram matrix of any family in a real inner product space. -/
theorem sum_mul_inner_nonneg_of_quadratic_nonneg (M : Matrix ι ι ℝ)
    (hM : ∀ x : ι → ℝ, 0 ≤ ∑ i, ∑ j, M i j * x i * x j) (u : ι → E) :
    0 ≤ ∑ i, ∑ j, M i j * ⟪u i, u j⟫_ℝ := by
  have hsymm (p : ι → ι → ℝ) (hp : ∀ i j, p i j = p j i) :
      (∑ i, ∑ j, (M + Mᴴ : Matrix ι ι ℝ) i j * p i j) = 2 * ∑ i, ∑ j, M i j * p i j := by
    have hswap : (∑ i, ∑ j, M j i * p i j) = ∑ i, ∑ j, M i j * p i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hp j i]
    simp only [Matrix.add_apply, conjTranspose_apply, star_trivial, add_mul, Finset.sum_add_distrib,
      hswap, two_mul]
  have hpsd : (M + Mᴴ).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · simp only [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    have hx : star x ⬝ᵥ ((M + Mᴴ) *ᵥ x) = ∑ i, ∑ j, (M + Mᴴ) i j * (x i * x j) := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hx, hsymm _ (fun i j ↦ mul_comm (x i) (x j))]
    exact mul_nonneg zero_le_two (by simpa only [mul_assoc] using hM x)
  have hgram : 0 ≤ ∑ i, ∑ j, (M + Mᴴ) i j * ⟪u i, u j⟫_ℝ := by
    simpa only [hadamard_apply, gram_apply] using
      (hpsd.hadamard (posSemidef_gram ℝ u)).sum_entries_nonneg
  rw [hsymm _ (fun i j ↦ real_inner_comm (u j) (u i))] at hgram
  exact nonneg_of_mul_nonneg_right hgram zero_lt_two

/-- A diagonal lower bound for a real matrix quadratic form also holds for vector
families, replacing scalar products by inner products and squares by squared norms. -/
theorem weighted_norm_sq_le_sum_inner_of_quadratic_le (M : Matrix ι ι ℝ) {w : ι → ℝ}
    (hM : ∀ x : ι → ℝ, (∑ i, w i * x i ^ 2) ≤ ∑ i, ∑ j, M i j * x i * x j)
    (u : ι → E) :
    (∑ i, w i * ‖u i‖ ^ 2) ≤ ∑ i, ∑ j, M i j * ⟪u i, u j⟫_ℝ := by
  classical
  have hsub (p : ι → ι → ℝ) :
      (∑ i, ∑ j, (M - diagonal w : Matrix ι ι ℝ) i j * p i j) =
        (∑ i, ∑ j, M i j * p i j) - ∑ i, w i * p i i := by
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hquad (x : ι → ℝ) : 0 ≤ ∑ i, ∑ j, (M - diagonal w) i j * x i * x j := by
    simpa only [mul_assoc, hsub, ← pow_two] using sub_nonneg.mpr (hM x)
  have hgram := (M - diagonal w).sum_mul_inner_nonneg_of_quadratic_nonneg hquad u
  rw [hsub] at hgram
  simpa only [real_inner_self_eq_norm_sq] using sub_nonneg.mp hgram

open scoped ComplexOrder in
/-- For a real positive definite matrix `G` and a nonzero complex family `V`, the pairing of `G`
with the real Gram matrix of `V` is positive: it is the real part of `Vᴴ G V`, with `G` viewed as
a complex matrix. -/
theorem PosDef.sum_mul_inner_pos {G : Matrix ι ι ℝ} (hG : G.PosDef) {V : ι → ℂ} (hV : V ≠ 0) :
    0 < ∑ i, ∑ j, G i j * ⟪V i, V j⟫_ℝ := by
  have hsum : ∑ i, ∑ j, G i j * ⟪V i, V j⟫_ℝ =
      (star V ⬝ᵥ (G.map ((↑) : ℝ → ℂ) *ᵥ V)).re := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, map_apply, Complex.re_sum,
      Complex.inner, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (starRingEnd ℂ) (V i) * ((G i j : ℂ) * V j) =
      (G i j : ℂ) * (V j * (starRingEnd ℂ) (V i)) by ring, Complex.re_ofReal_mul]
  rw [hsum]
  exact (Complex.pos_iff.mp (hG.map_ofReal.dotProduct_mulVec_pos hV)).1

end Matrix
