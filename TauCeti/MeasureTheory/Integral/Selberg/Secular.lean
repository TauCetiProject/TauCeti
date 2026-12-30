/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.LinearAlgebra.Lagrange.Secular
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.LinearAlgebra.Matrix.Determinant.Cauchy
import TauCeti.Order.Fin.Interlacing

/-!
# The change of variables to the coefficients of a secular function

Fix poles `x₀ > ⋯ > xₙ₋₁`. The points `y₀ > x₀ > y₁ > ⋯ > xₙ₋₁ > yₙ` that the poles strictly
interlace are determined by the coefficients `(a, c₀, …, cₙ₋₁) = Lagrange.secularCoeff x y` of

`∏ⱼ (X - yⱼ) / ∏ᵢ (X - xᵢ) = X - a - ∑ᵢ cᵢ / (X - xᵢ)`.

This file computes the Jacobian determinant of `y ↦ (a, c₀, …, cₙ₋₁)`, which has absolute value
`∏_{i<j} |yᵢ - yⱼ| / ∏_{i<j} |xᵢ - xⱼ|` because the Jacobian matrix is, up to a scaling of its rows,
a Cauchy matrix bordered by a row of ones. For the bordered matrix with corner `a`, border entries
`√cᵢ` and block `diag(x)`, this is the change of variables from the entries to the eigenvalues.

## Main results

* `TauCeti.measurable_secularCoeff`: joint measurability in the poles and the points.
* `TauCeti.lintegral_image_secularCoeff`: the change of variables.
* `TauCeti.exp_mul_prod_rpow_secularCoeff`: it turns a Gaussian weight in `a` and Gamma weights with
  a common shape `s` in the `cᵢ` into the weight
  `exp (-(r / 2) ∑ⱼ yⱼ²) ∏_{i<j} |yᵢ - yⱼ| ∏_{i<j} |xᵢ - xⱼ| ∏ᵢ ∏ⱼ |xᵢ - yⱼ| ^ (s - 1)`, whose
  integral over the `xᵢ` is the Dixon–Anderson integral.

## References

* P. J. Forrester, E. M. Rains, *Interpretations of some parameter dependent generalizations of
  classical matrix ensembles*, Probab. Theory Related Fields 131 (2005), 1–61, §4.
-/

public section

noncomputable section

open Finset Lagrange MeasureTheory Matrix
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {x : Fin n → ℝ} {y : Fin (n + 1) → ℝ}

/-- The secular coefficients are jointly measurable in the poles and the points. -/
@[fun_prop]
theorem measurable_secularCoeff :
    Measurable fun z : (Fin n → ℝ) × (Fin (n + 1) → ℝ) ↦ secularCoeff z.1 z.2 := by
  refine measurable_pi_iff.2 (Fin.cases ?_ fun i ↦ ?_)
  · simp only [secularCoeff_zero]
    fun_prop
  · simp only [secularCoeff_succ, nodalWeight, eval_nodal]
    fun_prop

/-- The product of the nodal weights is the inverse square of the Vandermonde determinant. -/
private theorem prod_abs_nodalWeight (x : Fin n → ℝ) :
    ∏ i, |nodalWeight univ x i| = (|(vandermonde x).det| ^ 2)⁻¹ := by
  simp only [nodalWeight, abs_prod, abs_inv, prod_inv_distrib, det_vandermonde, ← compl_singleton]
  rw [← prod_prod_Ioi_mul_eq_prod_prod_off_diag fun j i ↦ |x i - x j|, sq, ← prod_mul_distrib]
  simp only [← prod_mul_distrib, abs_sub_comm (x _) (x _)]

private theorem prod_abs_secularCoeff_succ (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    ∏ i : Fin n, |secularCoeff x y i.succ| =
      (∏ i, ∏ j, |x i - y j|) / |(vandermonde x).det| ^ 2 := by
  simp only [secularCoeff_succ, abs_neg, abs_mul, prod_mul_distrib, prod_abs_nodalWeight,
    eval_nodal, abs_prod]
  rw [inv_mul_eq_div]

/-- The Jacobian matrix of the secular coefficients as functions of the points. -/
private def secularJacobian (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  of fun j k ↦ (Fin.cons 1 fun i ↦ -secularCoeff x y i.succ : Fin (n + 1) → ℝ) j *
    (of fun k ↦ (Fin.cons 1 fun i ↦ (x i + -y k)⁻¹ : Fin (n + 1) → ℝ))ᵀ j k

private theorem hasFDerivAt_secularCoeff (h : ∀ i j, y j ≠ x i) :
    HasFDerivAt (secularCoeff x) (secularJacobian x y).mulVecLin.toContinuousLinearMap y := by
  refine hasFDerivAt_pi'' (Fin.cases ?_ fun i ↦ ?_)
  · simp only [secularCoeff_zero]
    refine ((HasFDerivAt.fun_sum fun j _ ↦ hasFDerivAt_apply j y).sub_const _).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [secularJacobian, mulVec, dotProduct]
  · simp only [secularCoeff_succ, eval_nodal]
    refine (((HasFDerivAt.finsetProd (u := univ) (x := y) (g := fun j y ↦ x i - y j)
      (g' := fun j ↦ -(ContinuousLinearMap.proj j : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)) fun j _ ↦
        (hasFDerivAt_apply j y).const_sub (x i)).const_mul _).neg).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [secularJacobian, mulVec, dotProduct, of_apply, transpose_apply, Fin.cons_succ,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply,
      _root_.neg_apply, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, mul_sum, ← sum_neg_distrib, secularCoeff_succ, eval_nodal, neg_neg]
    refine sum_congr rfl fun j _ ↦ ?_
    have hne : x i - y j ≠ 0 := sub_ne_zero.2 (h i j).symm
    rw [← mul_prod_erase _ _ (mem_univ j), ← sub_eq_add_neg]
    field_simp

private theorem abs_det_secularJacobian (h : ∀ i j, y j ≠ x i) :
    |(secularJacobian x y).det| = |(vandermonde y).det| / |(vandermonde x).det| := by
  have hne (i j) : x i + -y j ≠ 0 := by simpa [← sub_eq_add_neg, sub_eq_zero] using (h i j).symm
  have hP : ∏ i, ∏ j, |x i - y j| ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ prod_ne_zero_iff.2
    fun j _ ↦ abs_ne_zero.2 (sub_ne_zero.2 (h i j).symm)
  have hV : ∏ i, ∏ j ∈ Ioi i, |-y j - -y i| = |(vandermonde y).det| := by
    simp only [det_vandermonde, abs_prod, neg_sub_neg, abs_sub_comm (y _) (y _)]
  rw [secularJacobian, det_mul_column, det_transpose, det_cons_one_cauchy _ _ hne, abs_mul,
    abs_div, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, abs_mul, abs_prod, abs_neg, abs_pow, abs_one,
    one_pow, prod_abs_secularCoeff_succ, hV, ← sub_eq_add_neg]
  have hW : ∏ i, ∏ j ∈ Ioi i, |x j - x i| = |(vandermonde x).det| := by
    simp only [det_vandermonde, abs_prod]
  rw [hW]
  field_simp

/-- **The change of variables to the secular coefficients.** For fixed poles `x`, it maps the points
that the poles strictly interlace injectively, with a Jacobian determinant of absolute value
`∏_{i<j} |yᵢ - yⱼ| / ∏_{i<j} |xᵢ - xⱼ|`. -/
theorem lintegral_image_secularCoeff (x : Fin n → ℝ) (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ z in secularCoeff x '' {y | ∀ i, y i.succ < x i ∧ x i < y i.castSucc}, f z =
      ∫⁻ y in {y : Fin (n + 1) → ℝ | ∀ i, y i.succ < x i ∧ x i < y i.castSucc},
        ENNReal.ofReal (|(vandermonde y).det| / |(vandermonde x).det|) * f (secularCoeff x y) := by
  have hD : MeasurableSet {y : Fin (n + 1) → ℝ | ∀ i, y i.succ < x i ∧ x i < y i.castSucc} := by
    measurability
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD
    (fun y hy ↦ (hasFDerivAt_secularCoeff (ne_of_strictInterlacing hy)).hasFDerivWithinAt)
    fun y hy z hz hyz ↦ injOn_secularCoeff (strictAnti_left_of_strictInterlacing hy).injective
      (strictAnti_right_of_strictInterlacing hy).antitone
      (strictAnti_right_of_strictInterlacing hz).antitone hyz]
  refine setLIntegral_congr_fun hD fun y hy ↦ ?_
  rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, det_mulVecLin,
    abs_det_secularJacobian (ne_of_strictInterlacing hy)]

/-- The Gaussian weight of the corner coefficient and Gamma weights of common shape `s` of the other
secular coefficients, times the Jacobian determinant and the weight
`exp (-(r / 2) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ| ^ (2 s)` of the poles, in terms of the poles and the
points. -/
theorem exp_mul_prod_rpow_secularCoeff (h : ∀ i : Fin n, y i.succ < x i ∧ x i < y i.castSucc)
    (r s : ℝ) :
    Real.exp (-(r / 2) * ∑ i, x i ^ 2) * |(vandermonde x).det| ^ (2 * s) *
        (|(vandermonde y).det| / |(vandermonde x).det| *
          (Real.exp (-(r / 2) * secularCoeff x y 0 ^ 2) *
            ∏ i : Fin n, (secularCoeff x y i.succ ^ (s - 1) *
              Real.exp (-(r * secularCoeff x y i.succ))))) =
      Real.exp (-(r / 2) * ∑ j, y j ^ 2) * |(vandermonde y).det| *
        (|(vandermonde x).det| * ∏ i, ∏ j, |x i - y j| ^ (s - 1)) := by
  have hx := (strictAnti_left_of_strictInterlacing h).injective
  have hV : 0 < |(vandermonde x).det| := abs_pos.2 (det_vandermonde_ne_zero_iff.2 hx)
  have hprod : ∏ i : Fin n, secularCoeff x y i.succ ^ (s - 1) =
      (∏ i, ∏ j, |x i - y j| ^ (s - 1)) / (|(vandermonde x).det| ^ 2) ^ (s - 1) := by
    simp only [Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _]
    rw [Real.finsetProd_rpow _ _ fun i _ ↦ (secularCoeff_succ_pos h i).le,
      Real.finsetProd_rpow _ _ fun i _ ↦ prod_nonneg fun j _ ↦ abs_nonneg _,
      ← Real.div_rpow (prod_nonneg fun i _ ↦ prod_nonneg fun j _ ↦ abs_nonneg _) (sq_nonneg _),
      ← prod_abs_secularCoeff_succ]
    simp only [abs_of_pos (secularCoeff_succ_pos h _)]
  have hexp : Real.exp (-(r / 2) * ∑ j, y j ^ 2) = Real.exp (-(r / 2) * ∑ i, x i ^ 2) *
      (Real.exp (-(r / 2) * secularCoeff x y 0 ^ 2) *
        ∏ i : Fin n, Real.exp (-(r * secularCoeff x y i.succ))) := by
    rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, sum_sq_eq_secularCoeff hx, sum_neg_distrib,
      ← mul_sum]
    ring_nf
  have hpow : |(vandermonde x).det| ^ (2 * s) =
      |(vandermonde x).det| ^ 2 * (|(vandermonde x).det| ^ 2) ^ (s - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV.le, ← Real.rpow_add hV]
    congr 1
    push_cast
    ring
  have hne : (|(vandermonde x).det| ^ 2) ^ (s - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [prod_mul_distrib, hprod, hexp, hpow]
  field_simp

end TauCeti
