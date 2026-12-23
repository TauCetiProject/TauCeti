/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.Chebyshev
import Mathlib.Tactic.NormNum

/-!
# Checks for conjugate gradients

The conjugate gradient iterates of `Matrix.IsCGIterate` for the system `A x = b` with
`A = diag(1, 2)`, `b = (1, 1)` and starting vector `x₀ = 0`, whose solution is
`A⁻¹ b = (1, 1/2)`:

* the iterates are `x₀ = 0`, `x₁ = (2/3, 2/3)` and `x_k = (1, 1/2)` for `k ≥ 2`. The first one
  minimises the energy norm of the error over `K_1 = span {(1, 1)}`; minimising the Euclidean
  norm of the error there gives `(3/4, 3/4)` instead;
* the residuals `r₀ = (1, 1)` and `r₁ = (1/3, -1/3)` are orthogonal, and the steps `(2/3, 2/3)`
  and `(1/3, -1/6)` are `A`-conjugate;
* the grade of `r₀` is `2`, the step from which the iterates are the solution;
* the eigenvalues of `A` lie in `[1, 2]`, and the first step reduces the energy norm of the error
  by exactly the Chebyshev factor `1/T_1(3) = 1/3` of that interval: the first Chebyshev iterate
  on `[1, 2]` is the first conjugate gradient iterate. This factor lies just below the
  closed-form factor `2 (√2 - 1)/(√2 + 1) = 2 (3 - 2√2) ≈ 0.343` of
  `Matrix.IsCGIterate.energyNorm_sub_le` for `κ = 2`.

For the identity matrix, the first iterate is already the solution `b`.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, Proposition 5.2,
  Proposition 6.20, Lemma 6.28 and Theorem 6.29.
* J. R. Shewchuk, *An Introduction to the Conjugate Gradient Method Without the Agonizing Pain*,
  Edition 1¼, Carnegie Mellon University, 1994, §8, §9.1 and §9.2.
-/

public section

open Matrix Module Polynomial
open scoped ComplexOrder

namespace TauCeti.Examples.ConjugateGradient

/-- `diag(1, 2)` is positive definite. -/
theorem posDef_diagonal : (diagonal ![(1 : ℝ), 2]).PosDef :=
  posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num

/-- The solution of `diag(1, 2) x = (1, 1)` is `(1, 1/2)`. -/
theorem inv_mulVec : (diagonal ![(1 : ℝ), 2])⁻¹ *ᵥ ![1, 1] = ![1, 1 / 2] := by
  have h : diagonal ![(1 : ℝ), 2] *ᵥ ![1, 1 / 2] = ![1, 1] := by
    ext i
    fin_cases i <;> norm_num [mulVec_diagonal]
  rw [← h, mulVec_mulVec,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 posDef_diagonal.isUnit), one_mulVec]

/-- The first conjugate gradient iterate is `(2/3, 2/3)`: it lies on `span {(1, 1)}` and its
residual `(1/3, -1/3)` is orthogonal to `(1, 1)`. -/
theorem isCGIterate_one : IsCGIterate (diagonal ![(1 : ℝ), 2]) ![1, 1] 0 1 ![2 / 3, 2 / 3] := by
  rw [isCGIterate_iff posDef_diagonal, mulVec_zero, sub_zero, sub_zero, krylov_one]
  refine ⟨Submodule.mem_span_singleton.2 ⟨2 / 3, ?_⟩, fun v hv ↦ ?_⟩
  · ext i
    fin_cases i <;> norm_num
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    simp [dotProduct, Fin.sum_univ_two, mulVec_diagonal]
    norm_num

/-- On the same affine Krylov space `0 + span {(1, 1)}`, the point `(3/4, 3/4)` minimises the
Euclidean norm of the error, which the conjugate gradient iterate does not. -/
theorem energyNorm_one_sub_le {y : Fin 2 → ℝ}
    (hy : y - 0 ∈ krylov (diagonal ![(1 : ℝ), 2]) (![1, 1] - diagonal ![(1 : ℝ), 2] *ᵥ 0) 1) :
    energyNorm 1 (![3 / 4, 3 / 4] - (diagonal ![(1 : ℝ), 2])⁻¹ *ᵥ ![1, 1]) ≤
      energyNorm 1 (y - (diagonal ![(1 : ℝ), 2])⁻¹ *ᵥ ![1, 1]) := by
  rw [mulVec_zero, sub_zero, sub_zero, krylov_one] at hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  simp only [energyNorm_def, one_mulVec, inv_mulVec]
  refine Real.sqrt_le_sqrt ?_
  simp [dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (c - 3 / 4)]

/-- `(3/4, 3/4)` is not the first conjugate gradient iterate. -/
theorem not_isCGIterate_one :
    ¬ IsCGIterate (diagonal ![(1 : ℝ), 2]) ![1, 1] 0 1 ![3 / 4, 3 / 4] := fun h ↦ by
  have := congrFun (h.unique posDef_diagonal isCGIterate_one) 0
  norm_num at this

/-- The grade of the initial residual `(1, 1)` is `2`: the vectors `(1, 1)` and `(1, 2)` are
linearly independent. -/
theorem finrank_krylov_eq_two :
    finrank ℝ (krylov (diagonal ![(1 : ℝ), 2]) ![1, 1] (Fintype.card (Fin 2))) = 2 := by
  refine le_antisymm (finrank_krylov_le _ _ _) ((linearIndependent_pow_mulVec_iff _ _).1 ?_)
  have h : (fun i : Fin 2 ↦ (diagonal ![(1 : ℝ), 2] ^ (i : ℕ)) *ᵥ ![1, 1]) =
      ![![1, 1], ![1, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mulVec_diagonal]
  rw [h, LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp at h0 h1
  constructor <;> linarith

/-- From the second step on, the grade of the initial residual, the conjugate gradient iterate
is the solution `(1, 1/2)`. -/
theorem isCGIterate_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    IsCGIterate (diagonal ![(1 : ℝ), 2]) ![1, 1] 0 k ![1, 1 / 2] := by
  obtain ⟨x, hx, -⟩ := existsUnique_isCGIterate posDef_diagonal ![1, 1] 0 k
  rwa [hx.eq_of_finrank_le posDef_diagonal (by rwa [mulVec_zero, sub_zero, finrank_krylov_eq_two]),
    inv_mulVec] at hx

/-- The sequence `0, (2/3, 2/3), (1, 1/2), (1, 1/2), …` of conjugate gradient iterates. -/
noncomputable def iterates : ℕ → Fin 2 → ℝ
  | 0 => 0
  | 1 => ![2 / 3, 2 / 3]
  | _ + 2 => ![1, 1 / 2]

/-- `iterates k` is the `k`-th conjugate gradient iterate. -/
theorem isCGIterate_iterates (k : ℕ) :
    IsCGIterate (diagonal ![(1 : ℝ), 2]) ![1, 1] 0 k (iterates k) :=
  match k with
  | 0 => isCGIterate_zero_iff.2 rfl
  | 1 => isCGIterate_one
  | _ + 2 => isCGIterate_of_two_le (by omega)

/-- The residual of the first iterate is `(1/3, -1/3)`. -/
theorem residual_one : ![1, 1] - diagonal ![(1 : ℝ), 2] *ᵥ ![2 / 3, 2 / 3] = ![1 / 3, -1 / 3] := by
  ext i
  fin_cases i <;> norm_num [mulVec_diagonal]

/-- The residuals `r₀ = (1, 1)` and `r₁ = (1/3, -1/3)` are orthogonal, as an instance of
`Matrix.star_residual_dotProduct_residual_eq_zero`. -/
theorem star_residual_dotProduct_residual : star ![(1 : ℝ), 1] ⬝ᵥ ![1 / 3, -1 / 3] = 0 := by
  have h := star_residual_dotProduct_residual_eq_zero posDef_diagonal isCGIterate_iterates
    (i := 0) (j := 1) zero_ne_one
  rwa [iterates, iterates, mulVec_zero, sub_zero, residual_one] at h

/-- The step from the first to the second iterate is `(1/3, -1/6)`. -/
theorem step_one : ![1, 1 / 2] - ![(2 : ℝ) / 3, 2 / 3] = ![1 / 3, -1 / 6] := by
  ext i
  fin_cases i <;> norm_num

/-- The steps `(2/3, 2/3)` and `(1/3, -1/6)` are `diag(1, 2)`-conjugate, as an instance of
`Matrix.star_step_dotProduct_mulVec_step_eq_zero`. -/
theorem star_step_dotProduct_mulVec_step :
    star ![(2 : ℝ) / 3, 2 / 3] ⬝ᵥ (diagonal ![(1 : ℝ), 2] *ᵥ ![1 / 3, -1 / 6]) = 0 := by
  have h := star_step_dotProduct_mulVec_step_eq_zero posDef_diagonal isCGIterate_iterates
    (i := 0) (j := 1) zero_ne_one
  rwa [iterates, iterates, iterates, sub_zero, step_one] at h

/-- The eigenvalues of `diag(1, 2)` lie in `[1, 2]`. -/
theorem eigenvalues_mem_Icc (i : Fin 2) :
    posDef_diagonal.isHermitian.eigenvalues i ∈ Set.Icc (1 : ℝ) 2 := by
  have h := posDef_diagonal.isHermitian.eigenvalues_mem_spectrum_real i
  rw [spectrum_diagonal] at h
  obtain ⟨j, hj⟩ := h
  rw [← hj]
  fin_cases j <;> norm_num

/-- The first Chebyshev iterate on `[1, 2]` is the first conjugate gradient iterate
`(2/3, 2/3)`. -/
theorem chebyshevIterate_one :
    chebyshevIterate (diagonal ![(1 : ℝ), 2]) ![1, 1] 1 2 1 0 = ![2 / 3, 2 / 3] := by
  have h : (C (3 : ℝ) - C 2 * X).divX = -C 2 := by
    ext n
    rcases n with _ | _ | n <;> simp [coeff_divX, coeff_C]
  rw [chebyshevIterate_def]
  norm_num [chebyshevResidual_def, Chebyshev.T_one, h, Algebra.algebraMap_eq_smul_one,
    smul_mulVec]

/-- The first step reduces the energy norm of the error by exactly the Chebyshev factor
`1/T_1(3) = 1/3` of the interval `[1, 2]`. -/
theorem energyNorm_sub_eq_inv_eval_T_mul :
    energyNorm (diagonal ![(1 : ℝ), 2]) (![2 / 3, 2 / 3] - ![1, 1 / 2]) =
      ((Chebyshev.T ℝ 1).eval ((2 + 1) / (2 - 1)))⁻¹ *
        energyNorm (diagonal ![(1 : ℝ), 2]) (0 - ![1, 1 / 2]) := by
  simp only [energyNorm_def, Chebyshev.T_one, eval_X]
  rw [show ((2 + 1) / (2 - 1) : ℝ)⁻¹ = √(1 / 9) by
    rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num,
    ← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [dotProduct, Fin.sum_univ_two, mulVec_diagonal]
  norm_num

/-- The Chebyshev factor `1/T_1(3) = 1/3` lies strictly below the closed-form factor
`2 (√2 - 1)/(√2 + 1)` of `TauCeti.inv_eval_T_le_two_mul_pow` for `κ = 2`. -/
theorem inv_eval_T_lt_two_mul_pow :
    ((Chebyshev.T ℝ 1).eval ((2 + 1) / (2 - 1)))⁻¹ <
      2 * ((√(2 / 1) - 1) / (√(2 / 1) + 1)) ^ 1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < √2 + 1 := by positivity
  simp only [Chebyshev.T_one, eval_X, div_one, pow_one]
  rw [show ((2 + 1) / (2 - 1) : ℝ)⁻¹ = 1 / 3 by norm_num, mul_div_assoc', lt_div_iff₀ hpos]
  nlinarith [Real.sqrt_nonneg 2]

/-- `Matrix.IsCGIterate.energyNorm_sub_le` for `diag(1, 2)`, with `κ = 2`. -/
theorem energyNorm_sub_le (k : ℕ) :
    energyNorm (diagonal ![(1 : ℝ), 2]) (iterates k - ![1, 1 / 2]) ≤
      2 * ((√(2 / 1) - 1) / (√(2 / 1) + 1)) ^ k *
        energyNorm (diagonal ![(1 : ℝ), 2]) (0 - ![1, 1 / 2]) := by
  simpa [inv_mulVec] using (isCGIterate_iterates k).energyNorm_sub_le
    posDef_diagonal.isHermitian one_pos eigenvalues_mem_Icc

/-- For the identity matrix, the first conjugate gradient iterate is the solution `b`. -/
theorem isCGIterate_one_one {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (b x₀ : ι → 𝕜) : IsCGIterate 1 b x₀ 1 b := by
  rw [isCGIterate_iff PosDef.one, one_mulVec, one_mulVec, sub_self]
  exact ⟨self_mem_krylov one_pos, fun v _ ↦ dotProduct_zero _⟩

end TauCeti.Examples.ConjugateGradient
