/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Functions on the positive definite cone in terms of the ordered eigenvalues

A self-adjoint matrix `A` over `ℝ` or `ℂ` is positive definite exactly when its eigenvalues are
positive, and its determinant and trace are their product and sum. So the function
`1_{A > 0} (det A) ^ α * exp (-(θ tr A))`, the density of the matrix Gamma laws up to a constant, is
a product of functions of the single eigenvalues.

## Main results

* `selfAdjoint.indicator_posDef_det_rpow_mul_exp_trace_eq_prod`: the function
  `1_{A > 0} (det A) ^ α * exp (-(θ tr A))` is the product of `1_{t > 0} t ^ α * exp (-θ t)` over
  the ordered eigenvalues `t` of `A`.
-/

public section

open Matrix Real Set
open scoped ComplexOrder

namespace selfAdjoint

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- On the positive definite cone `(det A) ^ α * exp (-(θ tr A))` is the product of the weights
`t ^ α * exp (-θ t)` at the eigenvalues, and `A` is positive definite exactly when all eigenvalues
are positive. -/
theorem indicator_posDef_det_rpow_mul_exp_trace_eq_prod (α θ : ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    {A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) |
      (A : Matrix (Fin n) (Fin n) 𝕜).PosDef}.indicator (fun A ↦
        ENNReal.ofReal (RCLike.re (A : Matrix (Fin n) (Fin n) 𝕜).det ^ α *
          rexp (-(θ * RCLike.re (A : Matrix (Fin n) (Fin n) 𝕜).trace)))) A =
      ENNReal.ofReal (∏ i, (Ioi (0 : ℝ)).indicator (fun t ↦ t ^ α * rexp (-θ * t))
        (orderedEigenvalues A i)) := by
  set g := (Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * rexp (-θ * t) with hg
  have hA := isHermitian_coe A
  rw [← hA.apply_eigenvalues_eq (F := fun d : Fin n → ℝ ↦ ∏ i, g (d i))
    fun σ x ↦ Equiv.prod_comp σ fun i ↦ g (x i)]
  classical
  simp only [hg, indicator_apply, Fintype.prod_ite_zero, mem_ofPred_eq,
    hA.posDef_iff_eigenvalues_pos, mem_Ioi, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
  refine ite_congr rfl (fun h ↦ ?_) fun _ ↦ rfl
  rw [hA.re_det_eq_prod_eigenvalues, hA.re_trace_eq_sum_eigenvalues, Finset.prod_mul_distrib,
    Real.finsetProd_rpow _ _ fun i _ ↦ (h i).le, ← Real.exp_sum, ← Finset.mul_sum, neg_mul]

end selfAdjoint
