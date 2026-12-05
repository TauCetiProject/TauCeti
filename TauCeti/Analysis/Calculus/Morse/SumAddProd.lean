/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Analysis.Calculus.Morse.Linearization
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Functions `A(x) + B(y) + C(x) D(y)` on the Euclidean plane

For four functions `A`, `B`, `C`, `D` of one real variable, `TauCeti.sumAddProd A B C D` is the
function `(x, y) ↦ A x + B y + C x * D y` on the Euclidean plane. Its gradient and Hessian are
computed from the first and second derivatives of the four functions:

* the gradient is `(A' x + C' x * D y, B' y + C x * D' y)`;
* the Hessian matrix has diagonal entries `A'' x + C'' x * D y` and `B'' y + C x * D'' y`, and
  off-diagonal entry `C' x * D' y`.

So explicit Morse functions on the plane, their critical points, the Lipschitz constant of their
gradient and their Morse indices reduce to one-variable calculus.

## Main definitions

* `TauCeti.sumAddProd A B C D`: the function `(x, y) ↦ A x + B y + C x * D y`.

## Main results

* `TauCeti.gradient_sumAddProd_apply_zero`, `TauCeti.gradient_sumAddProd_apply_one`: the
  coordinates of the gradient; `TauCeti.fderiv_sumAddProd_eq_zero_iff`: the critical points.
* `TauCeti.hessianQuadraticForm_sumAddProd`: the Hessian quadratic form.
* `TauCeti.lipschitzWith_gradient_sumAddProd`: if the diagonal entries of the Hessian matrix are
  bounded by `Ma` and `Md` in absolute value and the off-diagonal entry by `Mb`, the gradient is
  `(max Ma Md + Mb)`-Lipschitz.
* `TauCeti.isNondegenerateCriticalPoint_sumAddProd`: a critical point where the off-diagonal entry
  vanishes and the diagonal entries do not is nondegenerate.
* `TauCeti.morseIndex_sumAddProd_eq_zero`, `TauCeti.morseIndex_sumAddProd_eq_one`,
  `TauCeti.morseIndex_sumAddProd_eq_two`: at such a point the Morse index is `0`, `1` or `2`
  according to whether the diagonal entries are both positive, of opposite signs, or both negative.
-/

public section

open Set Filter Topology InnerProductSpace
open scoped Gradient NNReal RealInnerProductSpace

namespace TauCeti

variable {A B C D : ℝ → ℝ}

/-- The function `(x, y) ↦ A x + B y + C x * D y` on the Euclidean plane. -/
noncomputable def sumAddProd (A B C D : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  A (z 0) + B (z 1) + C (z 0) * D (z 1)

@[simp]
theorem sumAddProd_apply (z : EuclideanSpace ℝ (Fin 2)) :
    sumAddProd A B C D z = A (z 0) + B (z 1) + C (z 0) * D (z 1) :=
  (rfl)

/-- `sumAddProd A B C D` is as smooth as the four functions. -/
theorem contDiff_sumAddProd {n : WithTop ℕ∞} (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B)
    (hC : ContDiff ℝ n C) (hD : ContDiff ℝ n D) : ContDiff ℝ n (sumAddProd A B C D) := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff (n := n)
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff (n := n)
  exact ((hA.comp h0).add (hB.comp h1)).add ((hC.comp h0).mul (hD.comp h1))

/-- The basis vectors of the plane. -/
private noncomputable abbrev e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private noncomputable abbrev e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private theorem smul_e₀_add_smul_e₁_apply_zero (a b : ℝ) : (a • e₀ + b • e₁) 0 = a := by
  simp

private theorem smul_e₀_add_smul_e₁_apply_one (a b : ℝ) : (a • e₀ + b • e₁) 1 = b := by
  simp

/-- The gradient field `(A' x + C' x * D y, B' y + C x * D' y)`. -/
private noncomputable def gradField (A B C D : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (deriv A (z 0) + deriv C (z 0) * D (z 1)) • e₀ +
    (deriv B (z 1) + C (z 0) * deriv D (z 1)) • e₁

@[simp]
private theorem gradField_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    gradField A B C D z 0 = deriv A (z 0) + deriv C (z 0) * D (z 1) := by
  simp [gradField]

@[simp]
private theorem gradField_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    gradField A B C D z 1 = deriv B (z 1) + C (z 0) * deriv D (z 1) := by
  simp [gradField]

private theorem hasGradientAt_sumAddProd (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hC : Differentiable ℝ C) (hD : Differentiable ℝ D) (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (sumAddProd A B C D) (gradField A B C D z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 0
  have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 1
  have a0 := (hA (z 0)).hasDerivAt.comp_hasFDerivAt z hp0
  have b1 := (hB (z 1)).hasDerivAt.comp_hasFDerivAt z hp1
  have c0 := (hC (z 0)).hasDerivAt.comp_hasFDerivAt z hp0
  have d1 := (hD (z 1)).hasDerivAt.comp_hasFDerivAt z hp1
  refine ((a0.add b1).add (c0.mul d1)).congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, PiLp.proj_apply, Function.comp_apply, smul_eq_mul,
    toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, gradField_apply_zero, gradField_apply_one]
  ring

private theorem gradient_sumAddProd (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hC : Differentiable ℝ C) (hD : Differentiable ℝ D) :
    ∇ (sumAddProd A B C D) = gradField A B C D :=
  funext fun z ↦ (hasGradientAt_sumAddProd hA hB hC hD z).gradient

/-- The first coordinate of the gradient of `A x + B y + C x * D y` is `A' x + C' x * D y`. -/
theorem gradient_sumAddProd_apply_zero (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hC : Differentiable ℝ C) (hD : Differentiable ℝ D) (z : EuclideanSpace ℝ (Fin 2)) :
    ∇ (sumAddProd A B C D) z 0 = deriv A (z 0) + deriv C (z 0) * D (z 1) := by
  rw [gradient_sumAddProd hA hB hC hD, gradField_apply_zero]

/-- The second coordinate of the gradient of `A x + B y + C x * D y` is `B' y + C x * D' y`. -/
theorem gradient_sumAddProd_apply_one (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hC : Differentiable ℝ C) (hD : Differentiable ℝ D) (z : EuclideanSpace ℝ (Fin 2)) :
    ∇ (sumAddProd A B C D) z 1 = deriv B (z 1) + C (z 0) * deriv D (z 1) := by
  rw [gradient_sumAddProd hA hB hC hD, gradField_apply_one]

/-- The critical points of `A x + B y + C x * D y` are the common zeros of the two coordinates of
its gradient. -/
theorem fderiv_sumAddProd_eq_zero_iff (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hC : Differentiable ℝ C) (hD : Differentiable ℝ D) {z : EuclideanSpace ℝ (Fin 2)} :
    fderiv ℝ (sumAddProd A B C D) z = 0 ↔
      deriv A (z 0) + deriv C (z 0) * D (z 1) = 0 ∧
        deriv B (z 1) + C (z 0) * deriv D (z 1) = 0 := by
  have h : fderiv ℝ (sumAddProd A B C D) z = 0 ↔ ∇ (sumAddProd A B C D) z = 0 := by
    simp [gradient]
  rw [h, gradient_sumAddProd hA hB hC hD]
  constructor
  · intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [gradField_apply_zero, gradField_apply_one, PiLp.zero_apply] at h0' h1'
    exact ⟨h0', h1'⟩
  · rintro ⟨h0, h1⟩
    exact PiLp.ext <| Fin.forall_fin_two.2 ⟨by simp [h0], by simp [h1]⟩

/-! ### The Hessian -/

/-- The derivative of the gradient field: the matrix with diagonal entries
`A'' x + C'' x * D y` and `B'' y + C x * D'' y`, and off-diagonal entry `C' x * D' y`. -/
private noncomputable def hessField (A B C D : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      (deriv C (z 0) * deriv D (z 1)) •
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight e₀ +
  ((deriv C (z 0) * deriv D (z 1)) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      (deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)) •
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight e₁

private theorem hessField_apply (z u : EuclideanSpace ℝ (Fin 2)) :
    hessField A B C D z u =
      ((deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)) * u 0 +
          deriv C (z 0) * deriv D (z 1) * u 1) • e₀ +
        (deriv C (z 0) * deriv D (z 1) * u 0 +
          (deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)) * u 1) • e₁ := by
  simp [hessField]

private theorem hasFDerivAt_gradField (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hC : ContDiff ℝ 2 C) (hD : ContDiff ℝ 2 D) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (gradField A B C D) (hessField A B C D z) z := by
  have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 0
  have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 1
  have a0 := (hA.differentiable_deriv_two (z 0)).hasDerivAt.comp_hasFDerivAt z hp0
  have b1 := (hB.differentiable_deriv_two (z 1)).hasDerivAt.comp_hasFDerivAt z hp1
  have c0 := ((hC.differentiable two_ne_zero) (z 0)).hasDerivAt.comp_hasFDerivAt z hp0
  have c0' := (hC.differentiable_deriv_two (z 0)).hasDerivAt.comp_hasFDerivAt z hp0
  have d1 := ((hD.differentiable two_ne_zero) (z 1)).hasDerivAt.comp_hasFDerivAt z hp1
  have d1' := (hD.differentiable_deriv_two (z 1)).hasDerivAt.comp_hasFDerivAt z hp1
  have g0 := (a0.add (c0'.mul d1)).smul_const e₀
  have g1 := (b1.add (c0.mul d1')).smul_const e₁
  refine (g0.add g1).congr_fderiv ?_
  rw [hessField]
  congr 2 <;> ext u <;>
    simp only [add_apply, smul_apply, PiLp.proj_apply, Function.comp_apply, smul_eq_mul] <;>
    ring

private theorem hessianOperator_sumAddProd (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hC : ContDiff ℝ 2 C) (hD : ContDiff ℝ 2 D) (z : EuclideanSpace ℝ (Fin 2)) :
    hessianOperator (sumAddProd A B C D) z = hessField A B C D z := by
  rw [← fderiv_gradient, gradient_sumAddProd (hA.differentiable two_ne_zero)
    (hB.differentiable two_ne_zero) (hC.differentiable two_ne_zero)
    (hD.differentiable two_ne_zero)]
  exact (hasFDerivAt_gradField hA hB hC hD z).fderiv

/-- **The Hessian quadratic form of `A x + B y + C x * D y`.** It is
`a u₀² + 2 b u₀ u₁ + d u₁²` with `a = A'' x + C'' x * D y`, `b = C' x * D' y` and
`d = B'' y + C x * D'' y`. -/
theorem hessianQuadraticForm_sumAddProd (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hC : ContDiff ℝ 2 C) (hD : ContDiff ℝ 2 D) (z u : EuclideanSpace ℝ (Fin 2)) :
    hessianQuadraticForm (sumAddProd A B C D) z u =
      (deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)) * u 0 ^ 2 +
        2 * (deriv C (z 0) * deriv D (z 1)) * u 0 * u 1 +
        (deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)) * u 1 ^ 2 := by
  rw [hessianQuadraticForm_apply, ← inner_hessianOperator_left,
    hessianOperator_sumAddProd hA hB hC hD, hessField_apply, PiLp.inner_apply, Fin.sum_univ_two,
    smul_e₀_add_smul_e₁_apply_zero, smul_e₀_add_smul_e₁_apply_one]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The symmetric matrix with diagonal entries `a`, `d` bounded by `m` and off-diagonal entry `b`
bounded by `M` has norm at most `m + M`: it is its diagonal part plus `b` times the swap of the
two coordinates. -/
private theorem add_mul_sq_add_add_mul_sq_le {a b d m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (ha : |a| ≤ m) (hb : |b| ≤ M) (hd : |d| ≤ m) (u v : ℝ) :
    (a * u + b * v) ^ 2 + (b * u + d * v) ^ 2 ≤ (m + M) ^ 2 * (u ^ 2 + v ^ 2) := by
  have ha2 : a ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith [neg_abs_le a]) ((le_abs_self a).trans ha)
  have hd2 : d ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith [neg_abs_le d]) ((le_abs_self d).trans hd)
  have hb2 : b ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [neg_abs_le b]) ((le_abs_self b).trans hb)
  have hcross : |b * (a + d)| ≤ M * (2 * m) := by
    rw [abs_mul]
    exact mul_le_mul hb ((abs_add_le a d).trans (by linarith)) (abs_nonneg _) hM
  have huv : |2 * (u * v)| ≤ u ^ 2 + v ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u + v), sq_nonneg (u - v)]
  have hmixed : b * (a + d) * (2 * (u * v)) ≤ M * (2 * m) * (u ^ 2 + v ^ 2) :=
    (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_mul hcross huv (abs_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right ha2 (sq_nonneg u),
    mul_le_mul_of_nonneg_right hd2 (sq_nonneg v),
    mul_le_mul_of_nonneg_right hb2 (add_nonneg (sq_nonneg u) (sq_nonneg v))]

/-- **A Lipschitz constant for the gradient.** If the diagonal entries of the Hessian matrix of
`A x + B y + C x * D y` are bounded by `Ma` and `Md` in absolute value at every point, and the
off-diagonal entry by `Mb`, its gradient is `(max Ma Md + Mb)`-Lipschitz. -/
theorem lipschitzWith_gradient_sumAddProd (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hC : ContDiff ℝ 2 C) (hD : ContDiff ℝ 2 D) {Ma Mb Md : ℝ≥0}
    (ha : ∀ x y, |deriv (deriv A) x + deriv (deriv C) x * D y| ≤ Ma)
    (hb : ∀ x y, |deriv C x * deriv D y| ≤ Mb)
    (hd : ∀ x y, |deriv (deriv B) y + C x * deriv (deriv D) y| ≤ Md) :
    LipschitzWith (max Ma Md + Mb) (∇ (sumAddProd A B C D)) := by
  rw [gradient_sumAddProd (hA.differentiable two_ne_zero) (hB.differentiable two_ne_zero)
    (hC.differentiable two_ne_zero) (hD.differentiable two_ne_zero)]
  refine lipschitzWith_of_nnNorm_fderiv_le
    (fun z ↦ (hasFDerivAt_gradField hA hB hC hD z).differentiableAt) fun z ↦ ?_
  rw [(hasFDerivAt_gradField hA hB hC hD z).fderiv, ← NNReal.coe_le_coe, coe_nnNorm,
    NNReal.coe_add, NNReal.coe_max]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hu : ‖u‖ = √(u 0 ^ 2 + u 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  have hv : ‖hessField A B C D z u‖ =
      √(((deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)) * u 0 +
          deriv C (z 0) * deriv D (z 1) * u 1) ^ 2 +
        (deriv C (z 0) * deriv D (z 1) * u 0 +
          (deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)) * u 1) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, hessField_apply]
    simp
  have hsum := add_mul_sq_add_add_mul_sq_le (le_max_of_le_left Ma.coe_nonneg) Mb.coe_nonneg
    ((ha (z 0) (z 1)).trans (le_max_left _ (Md : ℝ))) (hb (z 0) (z 1))
    ((hd (z 0) (z 1)).trans (le_max_right (Ma : ℝ) _)) (u 0) (u 1)
  rw [← Real.sq_sqrt (add_nonneg (sq_nonneg (u 0)) (sq_nonneg (u 1))), ← mul_pow] at hsum
  rw [hv, hu]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-! ### Nondegenerate critical points and their index -/

/-- At a critical point where the off-diagonal entry `C' x * D' y` of the Hessian matrix vanishes,
the Hessian quadratic form is the diagonal form with entries `A'' x + C'' x * D y` and
`B'' y + C x * D'' y`. -/
private theorem hessianQuadraticForm_sumAddProd_of_mul_eq_zero (hA : ContDiff ℝ 2 A)
    (hB : ContDiff ℝ 2 B) (hC : ContDiff ℝ 2 C) (hD : ContDiff ℝ 2 D)
    {z : EuclideanSpace ℝ (Fin 2)} (hb : deriv C (z 0) * deriv D (z 1) = 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    hessianQuadraticForm (sumAddProd A B C D) z u =
      ∑ i, ![deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1),
        deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)] i * u i ^ 2 := by
  rw [hessianQuadraticForm_sumAddProd hA hB hC hD, hb, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- The negated Hessian quadratic form at such a critical point. -/
private theorem neg_hessianQuadraticForm_sumAddProd_of_mul_eq_zero (hA : ContDiff ℝ 2 A)
    (hB : ContDiff ℝ 2 B) (hC : ContDiff ℝ 2 C) (hD : ContDiff ℝ 2 D)
    {z : EuclideanSpace ℝ (Fin 2)} (hb : deriv C (z 0) * deriv D (z 1) = 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (-hessianQuadraticForm (sumAddProd A B C D) z) u =
      ∑ i, -![deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1),
        deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)] i * u i ^ 2 := by
  simp only [neg_apply, hessianQuadraticForm_sumAddProd_of_mul_eq_zero hA hB hC hD hb, neg_mul,
    Finset.sum_neg_distrib]

/-- **Nondegenerate critical points of `A x + B y + C x * D y`.** A critical point at which the
off-diagonal entry `C' x * D' y` of the Hessian matrix vanishes and the diagonal entries
`A'' x + C'' x * D y` and `B'' y + C x * D'' y` do not is nondegenerate. -/
theorem isNondegenerateCriticalPoint_sumAddProd (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hC : ContDiff ℝ 2 C) (hD : ContDiff ℝ 2 D) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : fderiv ℝ (sumAddProd A B C D) z = 0) (hb : deriv C (z 0) * deriv D (z 1) = 0)
    (ha : deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1) ≠ 0)
    (hd : deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1) ≠ 0) :
    IsNondegenerateCriticalPoint (sumAddProd A B C D) z := by
  refine isNondegenerateCriticalPoint_iff_separatingLeft.2
    ⟨(contDiff_sumAddProd hA hB hC hD).contDiffAt, hz,
      (ContinuousLinearMap.separatingLeft_toBilinForm_iff_injective _).2 fun v w hvw ↦ ?_⟩
  -- The Hessian bilinear form is `⟪hessField z v, w⟫`, and `hessField z` is injective.
  rw [← sub_eq_zero]
  have hvw' : fderiv ℝ (fderiv ℝ (sumAddProd A B C D)) z (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have hH : hessField A B C D z (v - w) = 0 := by
    have h2 : fderiv ℝ (fderiv ℝ (sumAddProd A B C D)) z (v - w)
        (hessField A B C D z (v - w)) = 0 := by
      simp [hvw']
    rw [← inner_hessianOperator_left, hessianOperator_sumAddProd hA hB hC hD] at h2
    exact inner_self_eq_zero.1 h2
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hH
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hH
  simp only [hessField_apply, hb] at h0 h1
  exact PiLp.ext <| Fin.forall_fin_two.2 ⟨by simpa [ha] using h0, by simpa [hd] using h1⟩

/-- **Saddles of `A x + B y + C x * D y`.** A critical point at which the off-diagonal entry of the
Hessian matrix vanishes and the diagonal entries have opposite signs has Morse index `1`. -/
theorem morseIndex_sumAddProd_eq_one (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hC : ContDiff ℝ 2 C) (hD : ContDiff ℝ 2 D) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : fderiv ℝ (sumAddProd A B C D) z = 0) (hb : deriv C (z 0) * deriv D (z 1) = 0)
    (had : (deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)) *
      (deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)) < 0) :
    morseIndex (sumAddProd A B C D) z = 1 := by
  have ha : deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1) ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at had
    exact lt_irrefl _ had
  have hd : deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1) ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at had
    exact lt_irrefl _ had
  have hnd := isNondegenerateCriticalPoint_sumAddProd hA hB hC hD hz hb ha hd
  have h0 : morseIndex (sumAddProd A B C D) z ≠ 0 := fun h ↦ by
    obtain ⟨ha, hd⟩ : 0 < deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1) ∧
        0 < deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1) := by
      simpa [Fin.forall_fin_two] using (EuclideanSpace.posDef_iff_of_forall_eq_sum_mul_sq
        (hessianQuadraticForm_sumAddProd_of_mul_eq_zero hA hB hC hD hb)).1
          (hnd.hessianQuadraticForm_posDef_iff_morseIndex_eq_zero.2 h)
    linarith [mul_pos ha hd]
  have h2 : morseIndex (sumAddProd A B C D) z ≠ 2 := fun h ↦ by
    obtain ⟨ha, hd⟩ : deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1) < 0 ∧
        deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1) < 0 := by
      simpa [Fin.forall_fin_two] using (EuclideanSpace.posDef_iff_of_forall_eq_sum_mul_sq
        (neg_hessianQuadraticForm_sumAddProd_of_mul_eq_zero hA hB hC hD hb)).1
          ((neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank
            (f := sumAddProd A B C D) (x := z)).2 (by rw [h, finrank_euclideanSpace_fin]))
    linarith [mul_pos_of_neg_of_neg ha hd]
  have hle : morseIndex (sumAddProd A B C D) z ≤ 2 := by
    simpa using morseIndex_le_finrank (f := sumAddProd A B C D) (x := z)
  omega

/-- **Minima of `A x + B y + C x * D y`.** A critical point at which the off-diagonal entry of the
Hessian matrix vanishes and the diagonal entries are positive has Morse index `0`. -/
theorem morseIndex_sumAddProd_eq_zero (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hC : ContDiff ℝ 2 C) (hD : ContDiff ℝ 2 D) {z : EuclideanSpace ℝ (Fin 2)}
    (hb : deriv C (z 0) * deriv D (z 1) = 0)
    (ha : 0 < deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1))
    (hd : 0 < deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)) :
    morseIndex (sumAddProd A B C D) z = 0 :=
  morseIndex_eq_zero_of_posDef
    ((EuclideanSpace.posDef_iff_of_forall_eq_sum_mul_sq
      (hessianQuadraticForm_sumAddProd_of_mul_eq_zero hA hB hC hD hb)).2
        (by simp [Fin.forall_fin_two, ha, hd]))

/-- **Maxima of `A x + B y + C x * D y`.** A critical point at which the off-diagonal entry of the
Hessian matrix vanishes and the diagonal entries are negative has Morse index `2`. -/
theorem morseIndex_sumAddProd_eq_two (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hC : ContDiff ℝ 2 C) (hD : ContDiff ℝ 2 D) {z : EuclideanSpace ℝ (Fin 2)}
    (hb : deriv C (z 0) * deriv D (z 1) = 0)
    (ha : deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1) < 0)
    (hd : deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1) < 0) :
    morseIndex (sumAddProd A B C D) z = 2 := by
  have hpd : (-hessianQuadraticForm (sumAddProd A B C D) z).PosDef :=
    (EuclideanSpace.posDef_iff_of_forall_eq_sum_mul_sq
      (neg_hessianQuadraticForm_sumAddProd_of_mul_eq_zero hA hB hC hD hb)).2
        (by simp [Fin.forall_fin_two, ha, hd])
  simpa using neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank.1 hpd

end TauCeti
