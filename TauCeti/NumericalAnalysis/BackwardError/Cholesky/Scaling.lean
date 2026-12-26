/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.DiagonalScaling
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonally weighted quadratic forms for Cholesky error analysis

The off-diagonal part of an error matrix is bounded entrywise by a multiple of the Gram
matrix of the absolute values of the columns of `R`. Each pair of columns then contributes
at most half the sum of two weighted column norms squared. Keeping the actual diagonal
error separate lets us handle a candidate pivot that has not yet been square-rooted.

The lower bound for the matrix scaled to unit diagonal is expressed in the original
coordinates, with the diagonal entries as weights.
-/

public section

open Finset

namespace Matrix

variable {ι ρ : Type*} [Fintype ρ]

private theorem sqrt_mul_ne_zero {A : Matrix ι ι ℝ} (hA : ∀ i, 0 < A i i)
    {v : ι → ℝ} (hv : v ≠ 0) : (fun i ↦ Real.sqrt (A i i) * v i) ≠ 0 := by
  intro he
  apply hv
  ext i
  exact (mul_eq_zero.mp (congrFun he i)).resolve_left (Real.sqrt_pos.mpr (hA i)).ne'

private theorem sqrt_mul_dotProduct [Fintype ι] (A : Matrix ι ι ℝ) (hA : ∀ i, 0 < A i i)
    (v : ι → ℝ) :
    let w := fun i ↦ Real.sqrt (A i i) * v i
    w ⬝ᵥ w = ∑ i, A i i * v i ^ 2 ∧
      w ⬝ᵥ (A.unitDiagonalScaling *ᵥ w) = v ⬝ᵥ (A *ᵥ v) := by
  dsimp only
  constructor
  · apply sum_congr rfl
    intro i _
    rw [← sq, mul_pow, Real.sq_sqrt (hA i).le]
  · simp only [mulVec, dotProduct, mul_sum, unitDiagonalScaling_apply]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [Real.sqrt_mul (hA i).le]
    have hi := Real.sqrt_pos.mpr (hA i)
    have hj := Real.sqrt_pos.mpr (hA j)
    field_simp

/-- Transfer a strict lower bound for the unit-diagonal scaling to a weighted lower
bound for the original quadratic form, and conversely. -/
theorem lt_dotProduct_unitDiagonalScaling_mulVec_iff [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i, 0 < A i i) (t : ℝ) :
    (∀ w : ι → ℝ, w ≠ 0 → t * (w ⬝ᵥ w) < w ⬝ᵥ (A.unitDiagonalScaling *ᵥ w)) ↔
      ∀ v : ι → ℝ, v ≠ 0 → t * (∑ i, A i i * v i ^ 2) < v ⬝ᵥ (A *ᵥ v) := by
  constructor
  · intro h v hv
    obtain ⟨h₁, h₂⟩ := sqrt_mul_dotProduct A hA v
    rw [← h₁, ← h₂]
    exact h _ (sqrt_mul_ne_zero hA hv)
  · intro h w hw
    let v := fun i ↦ w i / Real.sqrt (A i i)
    have he : (fun i ↦ Real.sqrt (A i i) * v i) = w := by
      ext i
      dsimp only [v]
      have := Real.sqrt_pos.mpr (hA i)
      field_simp
    have hv : v ≠ 0 := by
      intro hz
      apply hw
      rw [← he, hz]
      ext i
      simp
    obtain ⟨h₁, h₂⟩ := sqrt_mul_dotProduct A hA v
    rw [he] at h₁ h₂
    rw [h₁, h₂]
    exact h v hv

private theorem gram_diag_nonneg (R : Matrix ρ ι ℝ) (i : ι) :
    0 ≤ (Rᵀ * R) i i := by
  simp only [Matrix.mul_apply, transpose_apply]
  exact sum_nonneg fun _ _ ↦ mul_self_nonneg _

private theorem offDiag_le {R : Matrix ρ ι ℝ} {γ e x y : ℝ} {i j : ι}
    (hγ : 0 ≤ γ) (h : |e| ≤ γ * (Rᵀ.map abs * R.map abs) i j) :
    x * (e * y) ≤ (γ * (Rᵀ * R) i i * x ^ 2 + γ * (Rᵀ * R) j j * y ^ 2) / 2 := by
  calc
    _ ≤ |x| * (γ * (Rᵀ.map abs * R.map abs) i j * |y|) := by
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (abs_nonneg _))
        (abs_nonneg _)
    _ = γ * ∑ p, |R p i * x| * |R p j * y| := by
      simp only [Matrix.mul_apply, transpose_apply, map_apply, sum_mul, mul_sum]
      apply sum_congr rfl
      intro p _
      simp only [abs_mul]
      ring
    _ ≤ γ * ∑ p, ((R p i * x) ^ 2 + (R p j * y) ^ 2) / 2 := by
      apply mul_le_mul_of_nonneg_left _ hγ
      apply sum_le_sum
      intro p _
      linarith only [sq_nonneg (|R p i * x| - |R p j * y|),
        sq_abs (R p i * x), sq_abs (R p j * y)]
    _ = _ := by
      simp only [Matrix.mul_apply, transpose_apply, mul_pow, div_eq_mul_inv, sum_add_distrib,
        ← sum_mul, ← sq]
      ring

variable [Fintype ι]

private theorem sum_pair_bound (f g : ι → ℝ) [DecidableEq ι] :
    (∑ i, ∑ j, ((f i + f j) / 2 + if i = j then g i - f i else 0)) =
      ∑ i, (g i + ((Fintype.card ι : ℝ) - 1) * f i) := by
  simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true, sum_sub_distrib, ← mul_sum]
  ring

/-- A one-sided quadratic form bound from **off-diagonal** Gram error estimates.
Only indices on the support of `v` matter. Each diagonal error is counted exactly;
the remaining `card ι - 1` entries each cost at most one column weight on average. -/
theorem dotProduct_mulVec_le_of_offDiag_gram {E : Matrix ι ι ℝ} {R : Matrix ρ ι ℝ}
    {γ : ℝ} (hγ : 0 ≤ γ) (v : ι → ℝ)
    (hoff : ∀ i j, v i ≠ 0 → v j ≠ 0 → i ≠ j → |E i j| ≤ γ * (Rᵀ.map abs * R.map abs) i j) :
    v ⬝ᵥ (E *ᵥ v) ≤ ∑ i, (E i i + ((Fintype.card ι : ℝ) - 1) * γ * (Rᵀ * R) i i) * v i ^ 2 := by
  classical
  let f := fun i ↦ γ * (Rᵀ * R) i i * v i ^ 2
  let g := fun i ↦ E i i * v i ^ 2
  have hf (i) : 0 ≤ f i := mul_nonneg (mul_nonneg hγ (gram_diag_nonneg R i)) (sq_nonneg _)
  have he (i j) : v i * (E i j * v j) ≤
      (f i + f j) / 2 + if i = j then g i - f i else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte]
      dsimp [g]
      exact le_of_eq (by ring)
    simp only [hij, ↓reduceIte, add_zero]
    by_cases hi : v i = 0
    · rw [hi, zero_mul]
      exact div_nonneg (add_nonneg (hf i) (hf j)) (by norm_num)
    by_cases hj : v j = 0
    · rw [hj, mul_zero, mul_zero]
      exact div_nonneg (add_nonneg (hf i) (hf j)) (by norm_num)
    exact offDiag_le hγ (hoff i j hi hj hij)
  simp only [mulVec, dotProduct, mul_sum]
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ he i j).trans_eq ?_
  rw [sum_pair_bound]
  apply sum_congr rfl
  intro i _
  dsimp only [f, g]
  ring

end Matrix
