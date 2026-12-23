/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Quadratic-form bounds for Gram matrices

`Matrix.sum_mul_inner_nonneg_of_quadratic_nonneg` and
`Matrix.weighted_norm_sq_le_sum_inner_of_quadratic_le` show that nonnegativity and weighted
lower bounds, respectively, for the scalar quadratic form of a real matrix `M` give lower
bounds on `∑ i, ∑ j, M i j * ⟪u i, u j⟫_ℝ` for families `u` in a real inner product space.
These bounds transfer matrix conditions on Butcher tableaux to stage differences in
Runge–Kutta stability estimates.

`Matrix.PosDef.sum_mul_inner_pos` is the strict counterpart: for a real positive definite `G`
and a nonzero family `V` in a real inner product space, `∑ i, ∑ j, G i j * ⟪V i, V j⟫_ℝ` is
positive.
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

/-- For a real positive definite matrix `G` and a nonzero family `V` in a real inner product
space, the pairing of `G` with the Gram matrix of `V` is positive. -/
theorem PosDef.sum_mul_inner_pos {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) {V : ι → F} (hV : V ≠ 0) :
    0 < ∑ i, ∑ j, G i j * ⟪V i, V j⟫_ℝ := by
  -- Expand `V` in an orthonormal basis `b` of its span, with coordinates `c l i = ⟪b l, V i⟫`.
  let K := Submodule.span ℝ (Set.range V)
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range V)
  let b := stdOrthonormalBasis ℝ K
  let W : ι → K := fun i ↦ ⟨V i, Submodule.subset_span ⟨i, rfl⟩⟩
  let c : _ → ι → ℝ := fun l i ↦ ⟪b l, W i⟫_ℝ
  have hinner (i j : ι) : ⟪V i, V j⟫_ℝ = ∑ l, c l i * c l j := by
    -- `W i` is `V i` viewed in `K`, whose inner product is the one of `F` (`coe_inner`).
    rw [show ⟪V i, V j⟫_ℝ = ⟪W i, W j⟫_ℝ from (K.coe_inner (W i) (W j)).symm,
      ← b.sum_inner_mul_inner (W i) (W j)]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_comm]
  -- The pairing is the sum over `l` of the quadratic forms of `G` at the coordinate vectors.
  have hsum : ∑ i, ∑ j, G i j * ⟪V i, V j⟫_ℝ = ∑ l, c l ⬝ᵥ (G *ᵥ c l) := calc
    _ = ∑ i, ∑ j, ∑ l, c l i * (G i j * c l j) := by
      simp only [hinner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ i, ∑ l, ∑ j, c l i * (G i j * c l j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ l, c l ⬝ᵥ (G *ᵥ c l) := by
      rw [Finset.sum_comm]
      simp only [dotProduct, mulVec, Finset.mul_sum]
  -- Some coordinate vector is nonzero, since otherwise every `V i` vanishes.
  obtain ⟨l, hl⟩ : ∃ l, c l ≠ 0 := by
    by_contra! h
    refine hV (funext fun i ↦ congrArg Subtype.val (?_ : W i = 0))
    rw [← b.sum_repr' (W i)]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [show ⟪b l, W i⟫_ℝ = 0 from congrFun (h l) i, zero_smul]
  rw [hsum]
  exact Finset.sum_pos' (fun l _ ↦ hG.posSemidef.dotProduct_mulVec_nonneg (c l))
    ⟨l, Finset.mem_univ _, hG.dotProduct_mulVec_pos hl⟩

end Matrix
