/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Covariance of two Gaussian quadratic forms

Let `X` have the multivariate Gaussian law `N(μ, C)` on `EuclideanSpace ℝ ι` with `C` positive
semidefinite (possibly singular), and let `A, B : Matrix ι ι ℝ`. This file computes the covariance
of the two quadratic forms `x ↦ ⟪x, A.toEuclideanLin x⟫` and `x ↦ ⟪x, B.toEuclideanLin x⟫`.

For arbitrary (not necessarily symmetric) real matrices `A` and `B`,
`cov[⟪x, A x⟫, ⟪x, B x⟫; N(μ, C)] = tr(A C B C) + tr(A C Bᵀ C) + ⟪μ, (A + Aᵀ) C (B + Bᵀ) μ⟫`.
When `A` and `B` are symmetric (`Matrix.IsHermitian`), this simplifies to the classical formula
`2 tr(A C B C) + 4 ⟪μ, A C B μ⟫`, and setting `B = A` yields the noncentral variance
`2 tr((A C)²) + 4 ⟪μ, A C A μ⟫`.

The proof shifts `x = μ + y` with `y ~ N(0, C)` and decomposes
`⟪μ + y, A (μ + y)⟫ = ⟪μ, A μ⟫ + ⟪(A + Aᵀ) μ, y⟫ + ⟪y, A y⟫`. In the covariance, the constant terms
drop; the linear–quadratic cross terms vanish because `y ↦ ⟪v, y⟫ * ⟪y, B y⟫` is odd under
negation (`ProbabilityTheory.IsGaussian.integral_comp_sub_eq_zero_of_odd`); the linear–linear term
evaluates via `covMatrix (multivariateGaussian 0 C) = C`; and the quadratic–quadratic term follows
from Isserlis' fourth-moment formula (`integral_mul_mul_mul_multivariateGaussian`).

## Main results

* `TauCeti.Probability.covariance_inner_toEuclideanLin_sub_multivariateGaussian`: centred quadratic
  forms `⟪x - μ, A (x - μ)⟫` and `⟪x - μ, B (x - μ)⟫` have covariance
  `tr(A C B C) + tr(A C Bᵀ C)` for any matrices `A`, `B` and `C.PosSemidef`.
* `TauCeti.Probability.covariance_inner_toEuclideanLin_stdGaussian`: standard Gaussian quadratic
  forms have covariance `tr(A B) + tr(A Bᵀ)` for any matrices `A`, `B`.
* `TauCeti.Probability.covariance_inner_toEuclideanLin_multivariateGaussian'`: general covariance
  formula for arbitrary (possibly non-symmetric) `A`, `B` and arbitrary mean `μ`.
* `TauCeti.Probability.covariance_inner_toEuclideanLin_multivariateGaussian`: for symmetric `A`, `B`
  and positive-semidefinite `C`, `cov(⟪x, A x⟫, ⟪x, B x⟫) = 2 tr(A C B C) + 4 ⟪μ, A C B μ⟫`.
* `TauCeti.Probability.variance_inner_toEuclideanLin_multivariateGaussian'` and
  `TauCeti.Probability.variance_inner_toEuclideanLin_multivariateGaussian`: variance specializations
  for general and symmetric `A`.
* `ProbabilityTheory.HasLaw.covariance_inner_toEuclideanLin_multivariateGaussian'`,
  `ProbabilityTheory.HasLaw.covariance_inner_toEuclideanLin_multivariateGaussian`, and
  `ProbabilityTheory.HasLaw.variance_inner_toEuclideanLin_multivariateGaussian`: transfers to a
  random vector `X` on any probability space with `HasLaw X (multivariateGaussian μ C) P`.

## References

* J. Ogawa and I. Olkin, *A tale of two countries: the Craig–Sakamoto–Matusita theorem*,
  J. Statist. Plann. Inference 138 (2008), 3419–3428, Section 3, eq. (3.1).
* G. A. F. Seber and A. J. Lee, *Linear Regression Analysis*, 2nd ed., Wiley (2003), Theorem 1.6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix MatrixOrder

namespace TauCeti.Probability

section Helpers

/-- The product of two coordinate projections is in `L²` under any Gaussian measure. -/
private theorem memLp_two_mul_coord {ι : Type*} [Finite ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsGaussian ν] (i j : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x i * x j) 2 ν := by
  cases nonempty_fintype ι
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  have hint := IsGaussian.integrable_prod_clm ν (Finset.univ : Finset (Fin 4))
    ![EuclideanSpace.proj i, EuclideanSpace.proj i, EuclideanSpace.proj j, EuclideanSpace.proj j]
    (fun _ ↦ (0 : ℝ))
  refine hint.congr (.of_forall fun x ↦ ?_)
  simp only [Fin.prod_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, EuclideanSpace.coe_proj, add_zero, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
  ring

/-- Four-fold entry sum expansion of `tr(M₁ * M₂ * M₃ * M₄)`. -/
private theorem trace_mul_mul_mul {ι : Type*} [Fintype ι] (M₁ M₂ M₃ M₄ : Matrix ι ι ℝ) :
    (M₁ * M₂ * M₃ * M₄).trace =
      ∑ i, ∑ j, ∑ k, ∑ l, M₁ i j * M₂ j k * M₃ k l * M₄ l i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  trans ∑ k, ∑ j, ∑ l, M₁ i j * M₂ j k * M₃ k l * M₄ l i
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Finset.sum_comm
  · exact Finset.sum_comm

/-- Matrix trace rewrite of the fourth-moment covariance sum for symmetric `C`. -/
private theorem sum_covariance_eq_trace_add_transpose {ι : Type*} [Fintype ι]
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (A B : Matrix ι ι ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (C i k * C j l + C i l * C j k) =
      (A * C * B * C).trace + (A * C * Bᵀ * C).trace := by
  have hsymm (a b : ι) : C a b = C b a := by
    have h := congrFun (congrFun hC.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  rw [trace_mul_mul_mul A C B C, trace_mul_mul_mul A C Bᵀ C]
  have hswap :
      (∑ i, ∑ j, ∑ k, ∑ l, A i j * C j k * Bᵀ k l * C l i) =
        ∑ i, ∑ j, ∑ k, ∑ l, A i j * C j l * Bᵀ l k * C k i :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hswap]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.transpose_apply, hsymm l i, hsymm k i]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate expansion of the quadratic form `⟪x, A x⟫`. -/
private theorem inner_toEuclideanLin_eq_sum (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin x⟫ = ∑ i, ∑ j, A i j * (x i * x j) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Shifted expansion `⟪μ + y, A (μ + y)⟫ = ⟪μ, A μ⟫ + (⟪(A + Aᵀ) μ, y⟫ + ⟪y, A y⟫)`. -/
private theorem inner_toEuclideanLin_add (A : Matrix ι ι ℝ) (μ y : EuclideanSpace ℝ ι) :
    ⟪μ + y, A.toEuclideanLin (μ + y)⟫ =
      ⟪μ, A.toEuclideanLin μ⟫ + (⟪(A + Aᵀ).toEuclideanLin μ, y⟫ + ⟪y, A.toEuclideanLin y⟫) := by
  have hadj : ⟪μ, A.toEuclideanLin y⟫ = ⟪Aᵀ.toEuclideanLin μ, y⟫ := by
    symm
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hadj,
    real_inner_comm (A.toEuclideanLin μ) y]
  have hsum :
      ⟪(A + Aᵀ).toEuclideanLin μ, y⟫ = ⟪A.toEuclideanLin μ, y⟫ + ⟪Aᵀ.toEuclideanLin μ, y⟫ := by
    rw [map_add, LinearMap.add_apply, inner_add_left]
  rw [hsum]
  ring

/-- Adjoint identity `⟪(A + Aᵀ) μ, C ((B + Bᵀ) μ)⟫ = ⟪μ, ((A + Aᵀ) * C * (B + Bᵀ)) μ⟫`. -/
private theorem inner_add_transpose_toEuclideanLin_left (A B C : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) :
    ⟪(A + Aᵀ).toEuclideanLin μ, C.toEuclideanLin ((B + Bᵀ).toEuclideanLin μ)⟫ =
      ⟪μ, ((A + Aᵀ) * C * (B + Bᵀ)).toEuclideanLin μ⟫ := by
  have hsymm : (A + Aᵀ)ᴴ = A + Aᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_transpose, add_comm]
  calc
    ⟪(A + Aᵀ).toEuclideanLin μ, C.toEuclideanLin ((B + Bᵀ).toEuclideanLin μ)⟫
      = ⟪(A + Aᵀ)ᴴ.toEuclideanLin μ, C.toEuclideanLin ((B + Bᵀ).toEuclideanLin μ)⟫ := by
          rw [hsymm]
    _ = ⟪μ, (A + Aᵀ).toEuclideanLin (C.toEuclideanLin ((B + Bᵀ).toEuclideanLin μ))⟫ := by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    _ = ⟪μ, ((A + Aᵀ) * C * (B + Bᵀ)).toEuclideanLin μ⟫ := by
          congr 1
          ext i
          simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
            Matrix.mul_assoc]

/-- Every quadratic form `x ↦ ⟪x, A x⟫` is in `L²` under any Gaussian measure. -/
private theorem memLp_two_inner_toEuclideanLin (ν : Measure (EuclideanSpace ℝ ι)) [IsGaussian ν]
    (A : Matrix ι ι ℝ) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ ⟪x, A.toEuclideanLin x⟫) 2 ν := by
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ ⟪x, A.toEuclideanLin x⟫) =
      fun x ↦ ∑ i, ∑ j, A i j * (x i * x j) :=
    funext (inner_toEuclideanLin_eq_sum A)
  rw [hfun]
  exact memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦
    (memLp_two_mul_coord ν i j).const_mul (A i j)

/-- Second coordinate moment under a centred multivariate Gaussian law. -/
private theorem integral_mul_coord_multivariateGaussian_zero {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (i j : ι) :
    (∫ x : EuclideanSpace ℝ ι, x i * x j ∂multivariateGaussian 0 C) = C i j := by
  have hi : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 (multivariateGaussian 0 C) :=
    IsGaussian.memLp_dual _ (EuclideanSpace.proj i) 2 (by simp)
  have hj : MemLp (fun x : EuclideanSpace ℝ ι ↦ x j) 2 (multivariateGaussian 0 C) :=
    IsGaussian.memLp_dual _ (EuclideanSpace.proj j) 2 (by simp)
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hC i j
  rw [covariance_eq_sub hi hj, Pi.mul_def, integral_eval_multivariateGaussian,
    integral_eval_multivariateGaussian] at hcov
  simpa using hcov

/-- Covariance of two coordinate products under a centred multivariate Gaussian law. -/
private theorem covariance_mul_coord_multivariateGaussian_zero {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (i j k l : ι) :
    cov[fun x : EuclideanSpace ℝ ι ↦ x i * x j, fun x ↦ x k * x l;
        multivariateGaussian 0 C] =
      C i k * C j l + C i l * C j k := by
  rw [covariance_eq_sub (memLp_two_mul_coord _ i j) (memLp_two_mul_coord _ k l), Pi.mul_def,
    integral_mul_coord_multivariateGaussian_zero hC i j,
    integral_mul_coord_multivariateGaussian_zero hC k l]
  have h4 := integral_mul_mul_mul_multivariateGaussian hC i j k l
  have hmul : (fun x : EuclideanSpace ℝ ι ↦ (x i * x j) * (x k * x l)) =
      fun x ↦ x i * x j * x k * x l := funext fun x ↦ by ring
  rw [hmul, h4]
  ring

/-- Covariance of two quadratic forms under a centred multivariate Gaussian law, with no symmetry
assumption on `A` or `B`. -/
private theorem covariance_inner_toEuclideanLin_multivariateGaussian_zero {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (A B : Matrix ι ι ℝ) :
    cov[fun x ↦ ⟪x, A.toEuclideanLin x⟫, fun x ↦ ⟪x, B.toEuclideanLin x⟫;
        multivariateGaussian 0 C] =
      (A * C * B * C).trace + (A * C * Bᵀ * C).trace := by
  have hAfun : (fun x : EuclideanSpace ℝ ι ↦ ⟪x, A.toEuclideanLin x⟫) =
      fun x ↦ ∑ i, ∑ j, A i j * (x i * x j) := funext (inner_toEuclideanLin_eq_sum A)
  have hBfun : (fun x : EuclideanSpace ℝ ι ↦ ⟪x, B.toEuclideanLin x⟫) =
      fun x ↦ ∑ k, ∑ l, B k l * (x k * x l) := funext (inner_toEuclideanLin_eq_sum B)
  have hL2 (M : Matrix ι ι ℝ) (i : ι) :
      MemLp (fun x : EuclideanSpace ℝ ι ↦ ∑ j, M i j * (x i * x j)) 2 (multivariateGaussian 0 C) :=
    memLp_finsetSum _ fun j _ ↦ (memLp_two_mul_coord _ i j).const_mul (M i j)
  rw [hAfun, hBfun, covariance_fun_sum_fun_sum (hL2 A) (hL2 B)]
  trans ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (C i k * C j l + C i l * C j k)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariance_fun_sum_fun_sum (fun j ↦ (memLp_two_mul_coord _ i j).const_mul (A i j))
      (fun l ↦ (memLp_two_mul_coord _ k l).const_mul (B k l))]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_mul_coord_multivariateGaussian_zero hC i j k l]
    ring
  · exact sum_covariance_eq_trace_add_transpose hC.isHermitian A B

/-- Under a centred multivariate Gaussian law, every linear form is uncorrelated with every
quadratic form (since their product is odd under negation). -/
private theorem covariance_inner_inner_toEuclideanLin_multivariateGaussian_zero
    (C B : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    cov[fun y ↦ ⟪u, y⟫, fun y ↦ ⟪y, B.toEuclideanLin y⟫; multivariateGaussian 0 C] = 0 := by
  have hu : MemLp (fun y : EuclideanSpace ℝ ι ↦ ⟪u, y⟫) 2 (multivariateGaussian 0 C) :=
    IsGaussian.memLp_dual _ (innerSL ℝ u) 2 (by simp)
  have hB : MemLp (fun y : EuclideanSpace ℝ ι ↦ ⟪y, B.toEuclideanLin y⟫) 2
      (multivariateGaussian 0 C) :=
    memLp_two_inner_toEuclideanLin _ B
  rw [covariance_eq_sub hu hB, Pi.mul_def]
  have hodd : Function.Odd (fun y : EuclideanSpace ℝ ι ↦ ⟪u, y⟫ * ⟪y, B.toEuclideanLin y⟫) := by
    intro y
    simp only [inner_neg_right, map_neg, inner_neg_left, neg_neg, neg_mul]
  have h3 : (∫ y, ⟪u, y⟫ * ⟪y, B.toEuclideanLin y⟫ ∂multivariateGaussian 0 C) = 0 := by
    simpa only [id_eq, integral_id_multivariateGaussian, sub_zero] using
      IsGaussian.integral_comp_sub_eq_zero_of_odd (multivariateGaussian 0 C) hodd
  have h1 : (∫ y, ⟪u, y⟫ ∂multivariateGaussian 0 C) = 0 := by
    simpa only [id_eq, integral_id_multivariateGaussian, sub_zero] using
      IsGaussian.integral_comp_sub_eq_zero_of_odd (multivariateGaussian 0 C)
        (fun y ↦ inner_neg_right u y)
  rw [h3, h1, zero_mul, sub_zero]

end Helpers

/-! ### Centred and standard Gaussian quadratic forms -/

section CentredAndStd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under `N(μ, C)` with `C` positive semidefinite, the centred quadratic forms
`⟪x - μ, A (x - μ)⟫` and `⟪x - μ, B (x - μ)⟫` of arbitrary real matrices `A` and `B` have
covariance `tr(A C B C) + tr(A C Bᵀ C)`. -/
theorem covariance_inner_toEuclideanLin_sub_multivariateGaussian {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (A B : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    cov[fun x ↦ ⟪x - μ, A.toEuclideanLin (x - μ)⟫,
        fun x ↦ ⟪x - μ, B.toEuclideanLin (x - μ)⟫;
        multivariateGaussian μ C] =
      (A * C * B * C).trace + (A * C * Bᵀ * C).trace := by
  have hmap : (multivariateGaussian 0 C).map (μ + ·) = multivariateGaussian μ C := by
    simpa using map_const_add_multivariateGaussian 0 C μ
  rw [← hmap, covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [add_sub_cancel_left]
  exact covariance_inner_toEuclideanLin_multivariateGaussian_zero hC A B

/-- Under the standard Gaussian law on `EuclideanSpace ℝ ι`, the quadratic forms of arbitrary real
matrices `A` and `B` have covariance `tr(A B) + tr(A Bᵀ)`. -/
theorem covariance_inner_toEuclideanLin_stdGaussian (A B : Matrix ι ι ℝ) :
    cov[fun x ↦ ⟪x, A.toEuclideanLin x⟫, fun x ↦ ⟪x, B.toEuclideanLin x⟫;
        stdGaussian (EuclideanSpace ℝ ι)] =
      (A * B).trace + (A * Bᵀ).trace := by
  rw [← multivariateGaussian_zero_one]
  simpa using covariance_inner_toEuclideanLin_multivariateGaussian_zero Matrix.PosSemidef.one A B

end CentredAndStd

/-! ### Noncentral Gaussian quadratic forms -/

section Noncentral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under `N(μ, C)` with `C` positive semidefinite, the quadratic forms of arbitrary (possibly
non-symmetric) real matrices `A` and `B` have covariance
`tr(A C B C) + tr(A C Bᵀ C) + ⟪μ, (A + Aᵀ) C (B + Bᵀ) μ⟫`. -/
theorem covariance_inner_toEuclideanLin_multivariateGaussian' {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (A B : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    cov[fun x ↦ ⟪x, A.toEuclideanLin x⟫, fun x ↦ ⟪x, B.toEuclideanLin x⟫;
        multivariateGaussian μ C] =
      (A * C * B * C).trace + (A * C * Bᵀ * C).trace +
        ⟪μ, ((A + Aᵀ) * C * (B + Bᵀ)).toEuclideanLin μ⟫ := by
  have hmap : (multivariateGaussian 0 C).map (μ + ·) = multivariateGaussian μ C := by
    simpa using map_const_add_multivariateGaussian 0 C μ
  rw [← hmap, covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
  simp_rw [inner_toEuclideanLin_add]
  let ν := multivariateGaussian 0 C
  let u := (A + Aᵀ).toEuclideanLin μ
  let v := (B + Bᵀ).toEuclideanLin μ
  have hu : MemLp (fun y : EuclideanSpace ℝ ι ↦ ⟪u, y⟫) 2 ν :=
    IsGaussian.memLp_dual ν (innerSL ℝ u) 2 (by simp)
  have hv : MemLp (fun y : EuclideanSpace ℝ ι ↦ ⟪v, y⟫) 2 ν :=
    IsGaussian.memLp_dual ν (innerSL ℝ v) 2 (by simp)
  have hqA : MemLp (fun y : EuclideanSpace ℝ ι ↦ ⟪y, A.toEuclideanLin y⟫) 2 ν :=
    memLp_two_inner_toEuclideanLin ν A
  have hqB : MemLp (fun y : EuclideanSpace ℝ ι ↦ ⟪y, B.toEuclideanLin y⟫) 2 ν :=
    memLp_two_inner_toEuclideanLin ν B
  change cov[fun y ↦ ⟪μ, A.toEuclideanLin μ⟫ +
        ((fun y ↦ ⟪u, y⟫) + (fun y ↦ ⟪y, A.toEuclideanLin y⟫)) y,
      fun y ↦ ⟪μ, B.toEuclideanLin μ⟫ +
        ((fun y ↦ ⟪v, y⟫) + (fun y ↦ ⟪y, B.toEuclideanLin y⟫)) y; ν] = _
  rw [covariance_const_add_left ((hu.add hqA).integrable one_le_two),
    covariance_const_add_right ((hv.add hqB).integrable one_le_two),
    covariance_add_left hu hqA (hv.add hqB), covariance_add_right hu hv hqB,
    covariance_add_right hqA hv hqB]
  have hlin : cov[fun y ↦ ⟪u, y⟫, fun y ↦ ⟪v, y⟫; ν] =
      ⟪μ, ((A + Aᵀ) * C * (B + Bᵀ)).toEuclideanLin μ⟫ := by
    rw [TauCeti.covariance_inner_eq_inner_covMatrix ν IsGaussian.memLp_two_id,
      covMatrix_multivariateGaussian 0 hC]
    exact inner_add_transpose_toEuclideanLin_left A B C μ
  rw [hlin, covariance_inner_inner_toEuclideanLin_multivariateGaussian_zero C B u,
    covariance_comm (X := fun y ↦ ⟪y, A.toEuclideanLin y⟫),
    covariance_inner_inner_toEuclideanLin_multivariateGaussian_zero C A v,
    covariance_inner_toEuclideanLin_multivariateGaussian_zero hC A B]
  ring

/-- **Covariance of two Gaussian quadratic forms.** Under `N(μ, C)` with `C` positive semidefinite
and symmetric `A`, `B`, the quadratic forms `x ↦ ⟪x, A x⟫` and `x ↦ ⟪x, B x⟫` have covariance
`2 tr(A C B C) + 4 ⟪μ, A C B μ⟫`. -/
theorem covariance_inner_toEuclideanLin_multivariateGaussian {C A B : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hA : A.IsHermitian) (hB : B.IsHermitian) (μ : EuclideanSpace ℝ ι) :
    cov[fun x ↦ ⟪x, A.toEuclideanLin x⟫, fun x ↦ ⟪x, B.toEuclideanLin x⟫;
        multivariateGaussian μ C] =
      2 * (A * C * B * C).trace + 4 * ⟪μ, (A * C * B).toEuclideanLin μ⟫ := by
  have hAt : Aᵀ = A := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]
  have hBt : Bᵀ = B := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hB.eq]
  rw [covariance_inner_toEuclideanLin_multivariateGaussian' hC A B μ, hAt, hBt]
  have hmul : (A + A) * C * (B + B) = (4 : ℝ) • (A * C * B) := by
    rw [← two_smul ℝ A, ← two_smul ℝ B, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul]
    norm_num
  rw [hmul, map_smul, LinearMap.smul_apply, real_inner_smul_right]
  ring

/-- Variance of the quadratic form `x ↦ ⟪x, A x⟫` of an arbitrary (possibly non-symmetric) real
matrix `A` under `N(μ, C)` with `C` positive semidefinite. -/
theorem variance_inner_toEuclideanLin_multivariateGaussian' {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (A : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    Var[fun x ↦ ⟪x, A.toEuclideanLin x⟫; multivariateGaussian μ C] =
      ((A * C) ^ 2).trace + (A * C * Aᵀ * C).trace +
        ⟪μ, ((A + Aᵀ) * C * (A + Aᵀ)).toEuclideanLin μ⟫ := by
  rw [← covariance_self (by fun_prop),
    covariance_inner_toEuclideanLin_multivariateGaussian' hC A A μ, pow_two, Matrix.mul_assoc]

/-- **Variance of a Gaussian quadratic form.** Under `N(μ, C)` with `C` positive semidefinite and
symmetric `A`, `Var[⟪x, A x⟫] = 2 tr((A C)²) + 4 ⟪μ, A C A μ⟫`. -/
theorem variance_inner_toEuclideanLin_multivariateGaussian {C A : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hA : A.IsHermitian) (μ : EuclideanSpace ℝ ι) :
    Var[fun x ↦ ⟪x, A.toEuclideanLin x⟫; multivariateGaussian μ C] =
      2 * ((A * C) ^ 2).trace + 4 * ⟪μ, (A * C * A).toEuclideanLin μ⟫ := by
  rw [← covariance_self (by fun_prop),
    covariance_inner_toEuclideanLin_multivariateGaussian hC hA hA μ, pow_two, Matrix.mul_assoc]

end Noncentral

end TauCeti.Probability

/-! ### Random-vector (`HasLaw`) forms -/

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
  {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ}

/-- Covariance of two quadratic forms of a random vector `X` with law `N(μ, C)` (`C` positive
semidefinite), for arbitrary (possibly non-symmetric) real matrices `A` and `B`. -/
theorem covariance_inner_toEuclideanLin_multivariateGaussian'
    (hX : HasLaw X (multivariateGaussian μ C) P) (hC : C.PosSemidef) (A B : Matrix ι ι ℝ) :
    cov[fun ω ↦ ⟪X ω, A.toEuclideanLin (X ω)⟫, fun ω ↦ ⟪X ω, B.toEuclideanLin (X ω)⟫; P] =
      (A * C * B * C).trace + (A * C * Bᵀ * C).trace +
        ⟪μ, ((A + Aᵀ) * C * (B + Bᵀ)).toEuclideanLin μ⟫ := by
  rw [hX.covariance_fun_comp (f := fun x ↦ ⟪x, A.toEuclideanLin x⟫)
    (g := fun x ↦ ⟪x, B.toEuclideanLin x⟫) (by fun_prop) (by fun_prop)]
  exact TauCeti.Probability.covariance_inner_toEuclideanLin_multivariateGaussian' hC A B μ

/-- Covariance of two symmetric quadratic forms of a random vector `X` with law `N(μ, C)` (`C`
positive semidefinite). -/
theorem covariance_inner_toEuclideanLin_multivariateGaussian
    (hX : HasLaw X (multivariateGaussian μ C) P) (hC : C.PosSemidef)
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cov[fun ω ↦ ⟪X ω, A.toEuclideanLin (X ω)⟫, fun ω ↦ ⟪X ω, B.toEuclideanLin (X ω)⟫; P] =
      2 * (A * C * B * C).trace + 4 * ⟪μ, (A * C * B).toEuclideanLin μ⟫ := by
  rw [hX.covariance_fun_comp (f := fun x ↦ ⟪x, A.toEuclideanLin x⟫)
    (g := fun x ↦ ⟪x, B.toEuclideanLin x⟫) (by fun_prop) (by fun_prop)]
  exact TauCeti.Probability.covariance_inner_toEuclideanLin_multivariateGaussian hC hA hB μ

/-- Variance of a symmetric quadratic form of a random vector `X` with law `N(μ, C)` (`C` positive
semidefinite). -/
theorem variance_inner_toEuclideanLin_multivariateGaussian
    (hX : HasLaw X (multivariateGaussian μ C) P) (hC : C.PosSemidef)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Var[fun ω ↦ ⟪X ω, A.toEuclideanLin (X ω)⟫; P] =
      2 * ((A * C) ^ 2).trace + 4 * ⟪μ, (A * C * A).toEuclideanLin μ⟫ := by
  have hmeas : AEMeasurable (fun ω ↦ ⟪X ω, A.toEuclideanLin (X ω)⟫) P :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι ↦ ⟪x, A.toEuclideanLin x⟫).measurable
      |>.comp_aemeasurable hX.aemeasurable
  rw [← covariance_self hmeas, hX.covariance_inner_toEuclideanLin_multivariateGaussian hC hA hA,
    pow_two, Matrix.mul_assoc]

end ProbabilityTheory.HasLaw

/-! ### Concrete checks and sharpness counterexamples -/

section Examples

open TauCeti.Probability

/-- Standard normal check: `X ~ N(0, 1)` gives `Var(X²) = 2`. -/
example :
    Var[fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2;
        multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)] = 2 := by
  have hq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2) =
      fun x ↦ ⟪x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x⟫ := by
    funext x
    rw [PiLp.inner_apply]
    simp [sq]
  rw [hq, variance_inner_toEuclideanLin_multivariateGaussian Matrix.PosSemidef.one
    Matrix.isHermitian_one 0]
  norm_num [Matrix.trace]

/-- Noncentral univariate check: `X ~ N(m, 1)` gives `Var(X²) = 2 + 4 m²`. -/
example (m : ℝ) :
    Var[fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2;
        multivariateGaussian (WithLp.toLp 2 ![m]) (1 : Matrix (Fin 1) (Fin 1) ℝ)] =
      2 + 4 * m ^ 2 := by
  have hq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2) =
      fun x ↦ ⟪x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x⟫ := by
    funext x
    rw [PiLp.inner_apply]
    simp [sq]
  rw [hq, variance_inner_toEuclideanLin_multivariateGaussian Matrix.PosSemidef.one
    Matrix.isHermitian_one]
  rw [PiLp.inner_apply]
  simp [Matrix.trace, sq]

/-- Diagonal `2 × 2` check with general variances and means. -/
example (v₀ v₁ a₀ a₁ b₀ b₁ m₀ m₁ : ℝ) (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) :
    cov[fun x : EuclideanSpace ℝ (Fin 2) ↦
          ⟪x, (Matrix.diagonal ![a₀, a₁]).toEuclideanLin x⟫,
        fun x ↦ ⟪x, (Matrix.diagonal ![b₀, b₁]).toEuclideanLin x⟫;
        multivariateGaussian (WithLp.toLp 2 ![m₀, m₁]) (Matrix.diagonal ![v₀, v₁])] =
      2 * (a₀ * b₀ * v₀ ^ 2 + a₁ * b₁ * v₁ ^ 2) +
        4 * (a₀ * b₀ * v₀ * m₀ ^ 2 + a₁ * b₁ * v₁ * m₁ ^ 2) := by
  have hC : (Matrix.diagonal ![v₀, v₁]).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simpa
  have hA : (Matrix.diagonal ![a₀, a₁]).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    exact IsSelfAdjoint.all _
  have hB : (Matrix.diagonal ![b₀, b₁]).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    exact IsSelfAdjoint.all _
  rw [covariance_inner_toEuclideanLin_multivariateGaussian hC hA hB]
  simp [Matrix.trace, Fin.sum_univ_two, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]
  ring

/-- Nonsingular `2 × 2` numerical check: `C = L Lᵀ` with `L = !![2, 0; 1, 3]`, `μ = (1, -2)`,
`A = !![1, 2; 2, -3]`, `B = !![1 / 2, 1; 1, 4]` gives covariance `-3644`. -/
example :
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 1, 3]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, -3]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1; 1, 4]
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    cov[fun x ↦ ⟪x, A.toEuclideanLin x⟫, fun x ↦ ⟪x, B.toEuclideanLin x⟫;
        multivariateGaussian μ (L * Lᵀ)] = -3644 := by
  intro L A B μ
  have hC : (L * Lᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
  have hLL : L * Lᵀ = !![4, 2; 2, 10] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L, Matrix.mul_apply]
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  rw [covariance_inner_toEuclideanLin_multivariateGaussian hC hA hB, hLL]
  norm_num [A, B, μ, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, PiLp.inner_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Singular `2 × 2` numerical check: `C = L Lᵀ` with rank-1 `L = !![1, 0; 2, 0]`, `μ = (3, 1)`,
`A = !![1, 2; 2, -3]`, `B = !![1 / 2, 1; 1, 4]` gives covariance `603`. -/
example :
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 2, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, -3]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1; 1, 4]
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
    cov[fun x ↦ ⟪x, A.toEuclideanLin x⟫, fun x ↦ ⟪x, B.toEuclideanLin x⟫;
        multivariateGaussian μ (L * Lᵀ)] = 603 := by
  intro L A B μ
  have hC : (L * Lᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
  have hLL : L * Lᵀ = !![1, 2; 2, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L, Matrix.mul_apply]
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  rw [covariance_inner_toEuclideanLin_multivariateGaussian hC hA hB, hLL]
  norm_num [A, B, μ, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, PiLp.inner_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Sharpness of `hA : A.IsHermitian`: for skew-symmetric `A = !![0, 1; -1, 0]`, symmetric
`B = !![0, 1; 1, 0]`, `C = 1`, and `μ = (1, 0)`, the covariance is `0` while
`2 tr(A C B C) + 4 ⟪μ, A C B μ⟫ = 4`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    cov[fun x ↦ ⟪x, A.toEuclideanLin x⟫, fun x ↦ ⟪x, B.toEuclideanLin x⟫;
        multivariateGaussian μ C] = 0 ∧
      2 * (A * C * B * C).trace + 4 * ⟪μ, (A * C * B).toEuclideanLin μ⟫ = 4 := by
  intro A B C μ
  constructor
  · have hzero : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, A.toEuclideanLin x⟫) = fun _ ↦ 0 := by
      funext x
      simp [A, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, dotProduct]
      ring
    rw [hzero, covariance_const_left]
  · norm_num [A, B, C, μ, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, PiLp.inner_apply,
      Matrix.toLpLin_apply, dotProduct]

/-- Sharpness of `hB : B.IsHermitian`: swapping `A` and `B` gives covariance `0` while
`2 tr(A C B C) + 4 ⟪μ, A C B μ⟫ = -4`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    cov[fun x ↦ ⟪x, A.toEuclideanLin x⟫, fun x ↦ ⟪x, B.toEuclideanLin x⟫;
        multivariateGaussian μ C] = 0 ∧
      2 * (A * C * B * C).trace + 4 * ⟪μ, (A * C * B).toEuclideanLin μ⟫ = -4 := by
  intro A B C μ
  constructor
  · have hzero : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, B.toEuclideanLin x⟫) = fun _ ↦ 0 := by
      funext x
      simp [B, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, dotProduct]
      ring
    rw [hzero, covariance_const_right]
  · norm_num [A, B, C, μ, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, PiLp.inner_apply,
      Matrix.toLpLin_apply, dotProduct]

/-- Sharpness of `hA : A.IsHermitian` for the variance formula even when `μ = 0`: for the
nilpotent matrix `A = !![0, 1; 0, 0]` and `C = 1`, `Var(x₀ x₁) = 1` (matched by the general
formula), whereas `2 tr((A C)²) + 4 ⟪0, A C A 0⟫ = 0`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    Var[fun x ↦ ⟪x, A.toEuclideanLin x⟫; multivariateGaussian 0 C] = 1 ∧
      2 * ((A * C) ^ 2).trace + 4 * ⟪(0 : EuclideanSpace ℝ (Fin 2)),
        (A * C * A).toEuclideanLin 0⟫ = 0 := by
  intro A C
  have hAt : Aᵀ = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  constructor
  · rw [variance_inner_toEuclideanLin_multivariateGaussian' Matrix.PosSemidef.one A 0, hAt]
    norm_num [A, C, pow_two, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  · norm_num [A, C, pow_two, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]

/-- Sharpness of `hC : C.PosSemidef`: for `C = -1` on `Fin 1`, `N(0, -1)` is the Dirac mass at `0`
so the covariance is `0`, while the trace formula gives `2`. -/
example :
    let C : Matrix (Fin 1) (Fin 1) ℝ := -1
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    cov[fun x ↦ ⟪x, A.toEuclideanLin x⟫, fun x ↦ ⟪x, A.toEuclideanLin x⟫;
        multivariateGaussian 0 C] = 0 ∧
      2 * (A * C * A * C).trace + 4 * ⟪(0 : EuclideanSpace ℝ (Fin 1)),
        (A * C * A).toEuclideanLin 0⟫ = 2 := by
  intro C A
  constructor
  · have hdirac : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) C = Measure.dirac 0 :=
      multivariateGaussian_neg_right 0 Matrix.PosSemidef.one
    rw [hdirac]
    simp [covariance]
  · norm_num [C, A, Matrix.trace]

end Examples
