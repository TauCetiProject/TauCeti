/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.LinearAlgebra.Lagrange.Secular
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.LinearAlgebra.Matrix.Determinant.Cauchy
import TauCeti.MeasureTheory.Polynomial.Lagrange
import TauCeti.Order.Fin.Interlacing

/-!
# The change of variables to the coefficients of a secular function

Fix poles `x₀ > ⋯ > xₙ₋₁`. The points `y₀ > x₀ > y₁ > ⋯ > xₙ₋₁ > yₙ` that the poles strictly
interlace are determined by the coefficients `(a, c₀, …, cₙ₋₁) = Lagrange.secularCoeff x y` of

`∏ⱼ (X - yⱼ) / ∏ᵢ (X - xᵢ) = X - a - ∑ᵢ cᵢ / (X - xᵢ)`.

This file computes the Jacobian determinant of `y ↦ (a, c₀, …, cₙ₋₁)`, which has absolute value
`∏_{i<j} |yᵢ - yⱼ| / ∏_{i<j} |xᵢ - xⱼ|` because the Jacobian matrix is, up to a scaling of its rows,
a Cauchy matrix bordered by a row of ones. For the symmetric matrix with corner `a`, border entries
`√cᵢ` and block `diag(x)`, this is the change of variables from the corner entry and the squares of
the border entries to the eigenvalues.

## Main results

* `TauCeti.measurable_secularCoeff`: joint measurability in the poles and the points.
* `TauCeti.measurableSet_image_secularCoeff`, `TauCeti.exists_measurable_secularCoeff_eq`: the
  coefficients of the points that the poles strictly interlace form a measurable set, and measurable
  functions of the poles and these points are measurable functions of the poles and the
  coefficients.
* `TauCeti.contDiff_secularCoeff`, `TauCeti.abs_det_fderiv_secularCoeff`: the secular coefficients
  are smooth functions of the points, and the absolute value of their Jacobian determinant.
* `TauCeti.lintegral_image_secularCoeff`: the change of variables.
* `TauCeti.exp_mul_prod_rpow_secularCoeff`: it turns the product of the weight
  `exp (-(r / 2) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ| ^ (2 s)` of the poles, a Gaussian weight in `a` and Gamma
  weights with a common shape `s` in the `cᵢ` into the weight
  `exp (-(r / 2) ∑ⱼ yⱼ²) ∏_{i<j} |yᵢ - yⱼ| ∏_{i<j} |xᵢ - xⱼ| ∏ᵢ ∏ⱼ |xᵢ - yⱼ| ^ (s - 1)`, whose
  integral over the `xᵢ` is a multiple of the Dixon–Anderson integral.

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
theorem measurable_secularCoeff {K : Type*} [Field K] [MeasurableSpace K] [MeasurableAdd₂ K]
    [MeasurableSub₂ K] [MeasurableMul₂ K] [MeasurableInv K] [MeasurableNeg K] :
    Measurable fun z : (Fin n → K) × (Fin (n + 1) → K) ↦ secularCoeff z.1 z.2 := by
  refine measurable_pi_iff.2 (Fin.cases ?_ fun i ↦ ?_)
  · simp only [secularCoeff_zero]
    fun_prop
  · simp only [secularCoeff_succ]
    exact ((measurable_pi_apply i).comp (measurable_nodalWeight_mul_eval_nodal univ univ)).neg

/-! ### The strictly interlacing pairs -/

/-- The pairs `(x, y)` such that `x₀, …, xₙ₋₁` strictly interlaces `y₀, …, yₙ` in decreasing order:
`yᵢ₊₁ < xᵢ < yᵢ` for every `i`. -/
def strictInterlacingPairs (n : ℕ) : Set ((Fin n → ℝ) × (Fin (n + 1) → ℝ)) :=
  {z | ∀ i, z.2 i.succ < z.1 i ∧ z.1 i < z.2 i.castSucc}

@[simp]
theorem mem_strictInterlacingPairs_iff {z : (Fin n → ℝ) × (Fin (n + 1) → ℝ)} :
    z ∈ strictInterlacingPairs n ↔ ∀ i, z.2 i.succ < z.1 i ∧ z.1 i < z.2 i.castSucc :=
  Iff.rfl

/-- The set of strictly interlacing pairs is measurable. -/
theorem measurableSet_strictInterlacingPairs (n : ℕ) :
    MeasurableSet (strictInterlacingPairs n) := by
  simp only [strictInterlacingPairs, Set.ofPred_forall, Set.ofPred_and]
  exact .iInter fun i ↦ (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

/-- The secular coefficients of the points that the poles `x` strictly interlace form a measurable
set, the domain of integration in `TauCeti.lintegral_image_secularCoeff`. -/
theorem measurableSet_image_secularCoeff (x : Fin n → ℝ) :
    MeasurableSet (secularCoeff x '' {y | ∀ i, y i.succ < x i ∧ x i < y i.castSucc}) :=
  MeasurableSet.image_of_measurable_injOn
    (measurable_prodMk_left (measurableSet_strictInterlacingPairs n))
    (measurable_secularCoeff.comp measurable_prodMk_left)
    (injOn_secularCoeff_of_strictInterlacing x)

/-- **Functions of an interlacing pair in secular coordinates.** A measurable function of a strictly
interlacing pair `(x, y)` is a measurable function of `(x, Lagrange.secularCoeff x y)`, which can be
chosen to vanish off the image of the strictly interlacing pairs. -/
theorem exists_measurable_secularCoeff_eq {M : Type*} [MeasurableSpace M] [Zero M]
    {H : (Fin n → ℝ) × (Fin (n + 1) → ℝ) → M} (hH : Measurable H) :
    ∃ G : (Fin n → ℝ) × (Fin (n + 1) → ℝ) → M, Measurable G ∧
      (∀ x y, (∀ i, y i.succ < x i ∧ x i < y i.castSucc) → G (x, secularCoeff x y) = H (x, y)) ∧
      ∀ x, ∀ z ∉ secularCoeff x '' {y | ∀ i, y i.succ < x i ∧ x i < y i.castSucc},
        G (x, z) = 0 := by
  have := (measurableSet_strictInterlacingPairs n).standardBorel
  set e : strictInterlacingPairs n → (Fin n → ℝ) × (Fin (n + 1) → ℝ) :=
    fun z ↦ (z.val.1, secularCoeff z.val.1 z.val.2)
  have hinj : Function.Injective e := by
    rintro ⟨⟨x, y⟩, hy⟩ ⟨⟨x', y'⟩, hy'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exact Subtype.ext (congrArg (Prod.mk x) (injOn_secularCoeff_of_strictInterlacing x hy hy' h))
  have he : MeasurableEmbedding e :=
    ((measurable_fst.prodMk measurable_secularCoeff).comp measurable_subtypeVal).measurableEmbedding
      hinj
  refine ⟨Function.extend e (fun z ↦ H z) 0,
    he.measurable_extend (hH.comp measurable_subtypeVal) measurable_zero, fun x y hy ↦
      hinj.extend_apply (fun z ↦ H z) 0 ⟨(x, y), hy⟩, fun x z hz ↦ ?_⟩
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨⟨⟨x', y⟩, hy⟩, h⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact hz ⟨y, hy, rfl⟩

/-! ### The change of variables -/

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

/-- For fixed poles in a nontrivially normed field, the secular coefficients are smooth functions of
the points. -/
theorem contDiff_secularCoeff {K : Type*} [NontriviallyNormedField K] (x : Fin n → K)
    {k : WithTop ℕ∞} : ContDiff K k (secularCoeff x) := by
  refine contDiff_pi.2 (Fin.cases ?_ fun i ↦ ?_)
  · simp only [secularCoeff_zero]
    fun_prop
  · simp only [secularCoeff_succ, eval_nodal]
    fun_prop

/-- **The Jacobian determinant of the secular coefficients.** For fixed poles `x`, the derivative of
`y ↦ Lagrange.secularCoeff x y` has a determinant of absolute value
`∏_{i<j} |yᵢ - yⱼ| / ∏_{i<j} |xᵢ - xⱼ|`, also if a point agrees with a pole or with another point.
If two poles agree, both sides are zero. -/
theorem abs_det_fderiv_secularCoeff (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    |(fderiv ℝ (secularCoeff x) y).det| = |(vandermonde y).det| / |(vandermonde x).det| := by
  -- Both sides are continuous in `y`, and the points that avoid the poles are dense.
  have hdense : Dense {y : Fin (n + 1) → ℝ | ∀ i j, y j ≠ x i} := Measure.dense_of_ae (μ := volume)
    (ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      Measure.ae_eval_ne (fun _ ↦ (volume : Measure ℝ)) j (x i))
  have hcont : Continuous fun y ↦ |(fderiv ℝ (secularCoeff x) y).det| :=
    (ContinuousLinearMap.continuous_det.comp
      ((contDiff_secularCoeff x (k := 1)).continuous_fderiv one_ne_zero)).abs
  have hcont' : Continuous fun y : Fin (n + 1) → ℝ ↦
      |(vandermonde y).det| / |(vandermonde x).det| := by
    simp only [det_vandermonde]
    fun_prop
  refine congrFun (hcont.ext_on hdense hcont' fun y hy ↦ ?_) y
  simp only [(hasFDerivAt_secularCoeff hy).fderiv, ContinuousLinearMap.det,
    LinearMap.coe_toContinuousLinearMap, det_mulVecLin, abs_det_secularJacobian hy]

/-- **The change of variables to the secular coefficients.** For fixed poles `x`, it maps the points
that the poles strictly interlace injectively, with a Jacobian determinant of absolute value
`∏_{i<j} |yᵢ - yⱼ| / ∏_{i<j} |xᵢ - xⱼ|`. -/
theorem lintegral_image_secularCoeff (x : Fin n → ℝ) (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ z in secularCoeff x '' {y | ∀ i, y i.succ < x i ∧ x i < y i.castSucc}, f z =
      ∫⁻ y in {y : Fin (n + 1) → ℝ | ∀ i, y i.succ < x i ∧ x i < y i.castSucc},
        ENNReal.ofReal (|(vandermonde y).det| / |(vandermonde x).det|) * f (secularCoeff x y) := by
  have hD : MeasurableSet {y : Fin (n + 1) → ℝ | ∀ i, y i.succ < x i ∧ x i < y i.castSucc} :=
    measurable_prodMk_left (measurableSet_strictInterlacingPairs n)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD
    (fun y _ ↦ ((contDiff_secularCoeff x (k := 1)).differentiable
      one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
    (injOn_secularCoeff_of_strictInterlacing x)]
  simp only [abs_det_fderiv_secularCoeff]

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
