/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Independence.Map

/-!
# Checks and sharpness examples for independence of Gaussian quadratic forms

These examples test the noncentral conditions on singular laws, including the
nonzero cross terms that can remain when a covariance product vanishes.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder RealInnerProductSpace Matrix MatrixOrder

namespace TauCeti.Examples.GaussianQuadraticForm

open TauCeti.Probability

/-- Two nonzero multiples of a standard real Gaussian are not independent. -/
private theorem not_indepFun_smul_gaussianReal (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IndepFun (fun w : ℝ ↦ a * w) (fun w : ℝ ↦ b * w) (gaussianReal 0 1) := by
  intro hind
  have hmul := hind.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)
  have h0 (c : ℝ) : ∫ w, c * w ∂gaussianReal 0 1 = 0 := by
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have h12 : ∫ w, a * w * (b * w) ∂gaussianReal 0 1 = a * b := by
    rw [show (fun w : ℝ ↦ a * w * (b * w)) = fun w ↦ (a * b) * w ^ 2 from funext fun w ↦ by ring,
      integral_const_mul, integral_sq_gaussianReal]; norm_num
  rw [h12, h0, h0, mul_zero] at hmul
  exact mul_ne_zero ha hb hmul

/-- Two nonzero multiples of the square of a standard real Gaussian are not independent. -/
private theorem not_indepFun_sq_sq_gaussianReal (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IndepFun (fun w : ℝ ↦ a * w ^ 2) (fun w : ℝ ↦ b * w ^ 2) (gaussianReal 0 1) := by
  intro hind
  have hmul := hind.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)
  have h2 (c : ℝ) : ∫ w, c * w ^ 2 ∂gaussianReal 0 1 = c := by
    rw [integral_const_mul, integral_sq_gaussianReal]; norm_num
  have h12 : ∫ w, a * w ^ 2 * (b * w ^ 2) ∂gaussianReal 0 1 = 3 * (a * b) := by
    rw [show (fun w : ℝ ↦ a * w ^ 2 * (b * w ^ 2)) = fun w ↦ (a * b) * (w - 0) ^ 4 from
      funext fun w ↦ by ring, integral_const_mul, integral_sub_pow_four_gaussianReal]
    norm_num; ring
  rw [h12, h2, h2] at hmul
  exact mul_ne_zero ha hb (by linarith)

/-- Helper computing `√(diag d) y` coordinatewise when `0 ≤ d`. -/
private theorem toEuclideanCLM_sqrt_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : 0 ≤ d) (y : ι → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (Matrix.diagonal d))
        ((EuclideanSpace.equiv ι ℝ).symm y) = WithLp.toLp 2 (fun i ↦ √(d i) * y i) := by
  rw [Matrix.sqrt_diagonal hd]
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Reduction to a single coordinate `i₀` for refuting independence under
`multivariateGaussian μ C`. -/
private theorem not_indepFun_multivariateGaussian_of_eq_eval {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i₀ : ι) {C : Matrix ι ι ℝ} {μ : EuclideanSpace ℝ ι}
    {f g : EuclideanSpace ℝ ι → ℝ} {φ ψ : ℝ → ℝ}
    (h1 : ∀ y : ι → ℝ, f (μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)
        ((EuclideanSpace.equiv ι ℝ).symm y)) = φ (y i₀))
    (h2 : ∀ y : ι → ℝ, g (μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)
        ((EuclideanSpace.equiv ι ℝ).symm y)) = ψ (y i₀))
    (hnot : ¬ IndepFun φ ψ (gaussianReal 0 1))
    (hf : Measurable f := by fun_prop) (hg : Measurable g := by fun_prop)
    (hφ : Measurable φ := by fun_prop) (hψ : Measurable ψ := by fun_prop) :
    ¬ IndepFun f g (multivariateGaussian μ C) := by
  intro hind
  rw [multivariateGaussian_eq_map_pi,
    indepFun_map_iff_comp (by fun_prop) hf.aemeasurable hg.aemeasurable] at hind
  rw [show (f ∘ _) = φ ∘ fun y : ι → ℝ ↦ y i₀ from funext h1,
    show (g ∘ _) = ψ ∘ fun y : ι → ℝ ↦ y i₀ from funext h2] at hind
  have h0 := (indepFun_map_iff_comp (measurable_pi_apply i₀).aemeasurable
    hφ.aemeasurable hψ.aemeasurable).mpr hind
  rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i₀).map_eq] at h0
  exact hnot h0

/-- `![1, 0]` is entrywise nonnegative. -/
private theorem finTwo_diag_one_zero_nonneg : (0 : Fin 2 → ℝ) ≤ ![1, 0] :=
  fun i ↦ by fin_cases i <;> norm_num

/-- `diag(1, 0) * !![0, 1; 1, 0] * diag(1, 0) = 0`. -/
private theorem finTwo_swap_sand_zero :
    Matrix.diagonal ![1, 0] * !![0, 1; 1, 0] * Matrix.diagonal ![1, 0] =
      (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- For `C = diag(1, 0)`, `μ = (0, 1)`, and `S = !![0, 1; 1, 0]`, the pullback quadratic form is
`y ↦ 2 * y 0`. -/
private theorem finTwo_swap_quad_eval (y : Fin 2 → ℝ) :
    ⟪WithLp.toLp 2 ![0, 1] + Matrix.toEuclideanCLM (𝕜 := ℝ)
          (CFC.sqrt (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ))
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm y),
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
          (WithLp.toLp 2 ![0, 1] + Matrix.toEuclideanCLM (𝕜 := ℝ)
            (CFC.sqrt (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ))
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm y))⟫ = 2 * y 0 := by
  rw [toEuclideanCLM_sqrt_diagonal finTwo_diag_one_zero_nonneg]
  simp [Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  ring

/-- Positive check: for `C = 1`, `μ = (1, 0)`, `A = diag(1, 0)`, `B = diag(0, 1)`, the forms
`(w₀ + 1)²` and `w₁²` are independent. -/
theorem indepFun_complementary_coordinates :
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
      (multivariateGaussian (WithLp.toLp 2 ![1, 0]) C) := by
  intro C A B
  refine indepFun_inner_multivariateGaussian_of_mul_mul_eq_zero ?_ ?_ _ ?_ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, C, Matrix.mul_apply, Fin.sum_univ_two])

/-- Positive singular-covariance check: for `C = diag(1, 1, 0)`, `μ = (0, 0, 1)`,
`A = !![1, 0, 1; 0, 0, 0; 1, 0, 1]`, `B = !![0, 0, 0; 0, 1, 1; 0, 1, 1]`, the forms `(w₀ + 1)²`
and `(w₁ + 1)²` are independent. -/
theorem indepFun_singular_covariance :
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 0, 0; 1, 0, 1]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1, 1; 0, 1, 1]
    IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
      (multivariateGaussian (WithLp.toLp 2 ![0, 0, 1]) C) := by
  intro C A B
  refine indepFun_inner_multivariateGaussian_of_mul_mul_eq_zero ?_ ?_ _ ?_ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, C, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three])

/-- Sharpness of `h₁ : C * A * C * B * C = 0`: for `C = 1`, `μ = 0`, `A = B = diag(1, 0)`, all
other conditions hold, yet both forms equal `w₀²` and are dependent. -/
theorem not_indepFun_without_covariance_product :
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    C.PosSemidef ∧ A.IsHermitian ∧ (C * A * C * A).toEuclideanLin 0 = 0 ∧
      ⟪(0 : EuclideanSpace ℝ (Fin 2)), (A * C * A).toEuclideanLin 0⟫ = 0 ∧
      ¬ IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, A.toEuclideanLin x⟫)
          (multivariateGaussian 0 C) := by
  intro C A
  refine ⟨Matrix.PosSemidef.one, by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
    by simp, by simp, not_indepFun_multivariateGaussian_of_eq_eval 0 (fun y ↦ ?_) (fun y ↦ ?_)
      (not_indepFun_sq_sq_gaussianReal 1 1 one_ne_zero one_ne_zero)⟩ <;>
    simp [C, A, Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, sq]

/-- Sharpness of `h₂ : (C * A * C * B) μ = 0`: for `C = diag(1, 1, 0)`, `μ = (0, 0, 1)`,
`A = diag(1, 0, 0)`, `B = !![0, 0, 1; 0, 0, 0; 1, 0, 0]`, all other conditions hold, yet the forms
are `w₀²` and `2 w₀`, which are dependent. -/
theorem not_indepFun_without_first_mean_condition :
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
    let μ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    C.PosSemidef ∧ A.IsHermitian ∧ B.IsHermitian ∧ C * A * C * B * C = 0 ∧
      (C * B * C * A).toEuclideanLin μ = 0 ∧ ⟪μ, (A * C * B).toEuclideanLin μ⟫ = 0 ∧
      ¬ IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
          (multivariateGaussian μ C) := by
  intro C A B μ
  have hd : (0 : Fin 3 → ℝ) ≤ ![1, 1, 0] := fun i ↦ by fin_cases i <;> norm_num
  have hCBC : C * B * C = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, B, Matrix.mul_apply, Fin.sum_univ_three]
  have hACB : A * C * B = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, A, B, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨Matrix.PosSemidef.diagonal hd, by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [B],
    by rw [Matrix.mul_assoc (C * A) C B, Matrix.mul_assoc (C * A) (C * B) C, hCBC, Matrix.mul_zero],
    by rw [hCBC]; simp,
    by rw [hACB]; simp [μ, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_three],
    fun hind ↦ (not_indepFun_multivariateGaussian_of_eq_eval 0 (fun y ↦ ?_) (fun y ↦ ?_)
      (not_indepFun_sq_sq_gaussianReal 1 4 one_ne_zero (by norm_num)))
      (hind.comp measurable_id (by fun_prop : Measurable fun r : ℝ ↦ r ^ 2))⟩
  · simp only [Function.comp_apply, id_eq, C, toEuclideanCLM_sqrt_diagonal hd]
    simp [μ, A, Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec_diagonal,
      Fin.sum_univ_three, Matrix.vecHead, sq]
  · simp only [Function.comp_apply, C, toEuclideanCLM_sqrt_diagonal hd]
    simp [μ, B, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_three, Matrix.vecHead,
      Matrix.vecTail]; ring

/-- Sharpness of `h₃ : (C * B * C * A) μ = 0`: for `C = diag(1, 0)`, `μ = (0, 1)`,
`A = !![0, 1; 1, 0]`, `B = diag(1, 0)`, all other conditions hold, yet the forms are `2 w₀` and
`w₀²`, which are dependent. -/
theorem not_indepFun_without_second_mean_condition :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    C.PosSemidef ∧ A.IsHermitian ∧ B.IsHermitian ∧ C * A * C * B * C = 0 ∧
      (C * A * C * B).toEuclideanLin μ = 0 ∧ ⟪μ, (A * C * B).toEuclideanLin μ⟫ = 0 ∧
      ¬ IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
          (multivariateGaussian μ C) := by
  intro C A B μ
  have hACB : A * C * B = !![0, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, A, B, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
  refine ⟨Matrix.PosSemidef.diagonal finTwo_diag_one_zero_nonneg,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [B],
    by rw [finTwo_swap_sand_zero]; simp, by rw [finTwo_swap_sand_zero]; simp,
    by rw [hACB]; simp [μ, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_two],
    fun hind ↦ (not_indepFun_multivariateGaussian_of_eq_eval 0 (fun y ↦ ?_) (fun y ↦ ?_)
      (not_indepFun_sq_sq_gaussianReal 4 1 (by norm_num) one_ne_zero))
      (hind.comp (by fun_prop : Measurable fun r : ℝ ↦ r ^ 2) measurable_id)⟩
  · simp only [Function.comp_apply, C, μ, A, finTwo_swap_quad_eval]; ring
  · simp only [Function.comp_apply, id_eq, C,
      toEuclideanCLM_sqrt_diagonal finTwo_diag_one_zero_nonneg]
    simp [μ, B, Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, Matrix.vecHead, sq]

/-- Sharpness of `h₄ : ⟪μ, (A * C * B) μ⟫ = 0`: for `C = diag(1, 0)`, `μ = (0, 1)`,
`A = B = !![0, 1; 1, 0]`, all other conditions hold, yet both forms equal `2 w₀` and are
dependent. -/
theorem not_indepFun_without_inner_condition :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    C.PosSemidef ∧ A.IsHermitian ∧ C * A * C * A * C = 0 ∧
      (C * A * C * A).toEuclideanLin μ = 0 ∧
      ¬ IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, A.toEuclideanLin x⟫)
          (multivariateGaussian μ C) := by
  intro C A μ
  exact ⟨Matrix.PosSemidef.diagonal finTwo_diag_one_zero_nonneg,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
    by rw [finTwo_swap_sand_zero]; simp, by rw [finTwo_swap_sand_zero]; simp,
    not_indepFun_multivariateGaussian_of_eq_eval 0 finTwo_swap_quad_eval finTwo_swap_quad_eval
      (not_indepFun_smul_gaussianReal 2 2 (by norm_num) (by norm_num))⟩

/-- Sharpness of `hA : A.IsHermitian`: for `C = diag(1, 0)`, `μ = (0, 1)`, non-symmetric
`A = !![0, 1; 0, 0]`, and symmetric `B = !![0, 1; 1, 0]`, all four annihilation conditions hold,
yet the forms are `w₀` and `2 w₀`, which are dependent. -/
theorem not_indepFun_without_first_symmetry :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    C.PosSemidef ∧ B.IsHermitian ∧ C * A * C * B * C = 0 ∧
      (C * A * C * B).toEuclideanLin μ = 0 ∧ (C * B * C * A).toEuclideanLin μ = 0 ∧
      ⟪μ, (A * C * B).toEuclideanLin μ⟫ = 0 ∧
      ¬ IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
          (multivariateGaussian μ C) := by
  intro C A B μ
  have hAC : A * C = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, A, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨Matrix.PosSemidef.diagonal finTwo_diag_one_zero_nonneg,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [B],
    by rw [Matrix.mul_assoc C A C, hAC]; simp, by rw [Matrix.mul_assoc C A C, hAC]; simp,
    by rw [finTwo_swap_sand_zero]; simp, by rw [hAC]; simp,
    not_indepFun_multivariateGaussian_of_eq_eval 0 (fun y ↦ ?_) finTwo_swap_quad_eval
      (not_indepFun_smul_gaussianReal 1 2 one_ne_zero (by norm_num))⟩
  simp only [C, toEuclideanCLM_sqrt_diagonal finTwo_diag_one_zero_nonneg]
  simp [μ, A, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_two, Matrix.vecHead,
    Matrix.vecTail]

/-- Sharpness of `hB : B.IsHermitian`: for `C = diag(1, 0)`, `μ = (0, 1)`, symmetric
`A = !![0, 1; 1, 0]`, and non-symmetric `B = !![0, 0; 1, 0]`, all four annihilation conditions
hold, yet the forms are `2 w₀` and `w₀`, which are dependent. -/
theorem not_indepFun_without_second_symmetry :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    C.PosSemidef ∧ A.IsHermitian ∧ C * A * C * B * C = 0 ∧
      (C * A * C * B).toEuclideanLin μ = 0 ∧ (C * B * C * A).toEuclideanLin μ = 0 ∧
      ⟪μ, (A * C * B).toEuclideanLin μ⟫ = 0 ∧
      ¬ IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
          (multivariateGaussian μ C) := by
  intro C A B μ
  have hCB : C * B = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, B, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨Matrix.PosSemidef.diagonal finTwo_diag_one_zero_nonneg,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
    by rw [finTwo_swap_sand_zero]; simp, by rw [finTwo_swap_sand_zero]; simp, by rw [hCB]; simp,
    by rw [Matrix.mul_assoc A C B, hCB]; simp,
    not_indepFun_multivariateGaussian_of_eq_eval 0 finTwo_swap_quad_eval (fun y ↦ ?_)
      (not_indepFun_smul_gaussianReal 2 1 (by norm_num) one_ne_zero)⟩
  simp only [C, toEuclideanCLM_sqrt_diagonal finTwo_diag_one_zero_nonneg]
  simp [μ, B, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_two, Matrix.vecHead,
    Matrix.vecTail]

/-- Sharpness of `hC : C.PosSemidef` in `Matrix.PosSemidef.sqrt_mul_mul_sqrt_eq_zero_iff`: for
`C = -1` and `M = 1` on `Fin 1`, `CFC.sqrt C = 0` so `√C * M * √C = 0`, whereas `C * M * C = 1`. -/
theorem sqrt_sandwich_zero_of_negative_one :
    let C : Matrix (Fin 1) (Fin 1) ℝ := -1
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    CFC.sqrt C * M * CFC.sqrt C = 0 ∧ C * M * C ≠ 0 := by
  intro C M
  have hnot : ¬ (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ C := fun h ↦ by
    have h0 := (Matrix.nonneg_iff_posSemidef.mp h).diag_nonneg (i := 0)
    simp [C] at h0; linarith
  rw [CFC.sqrt_of_not_nonneg hnot]
  exact ⟨by simp, by simp [C, M]⟩

end TauCeti.Examples.GaussianQuadraticForm
