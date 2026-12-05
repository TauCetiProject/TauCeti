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
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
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
* `TauCeti.isNondegenerateCriticalPoint_sumAddProd_iff`: a point is a nondegenerate critical point
  exactly when it is critical and the determinant of the Hessian matrix does not vanish;
  `TauCeti.isNondegenerateCriticalPoint_sumAddProd`, its case of a vanishing off-diagonal entry.
* `TauCeti.morseIndex_sumAddProd`: at a point where the off-diagonal entry vanishes, the Morse
  index is the number of negative diagonal entries (Sylvester's count).
* `TauCeti.morseIndex_sumAddProd_eq_zero`, `TauCeti.morseIndex_sumAddProd_eq_one` and
  `TauCeti.morseIndex_sumAddProd_eq_two`: the Morse index is `0` where the Hessian matrix is
  positive definite, `1` where its determinant is negative, and `2` where it is negative definite.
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

/-- `sumAddProd A B C D` is `C^n` at `z` when the four functions are `C^n` at the coordinates of
`z`. -/
theorem contDiffAt_sumAddProd {n : WithTop ℕ∞} {z : EuclideanSpace ℝ (Fin 2)}
    (hA : ContDiffAt ℝ n A (z 0)) (hB : ContDiffAt ℝ n B (z 1)) (hC : ContDiffAt ℝ n C (z 0))
    (hD : ContDiffAt ℝ n D (z 1)) : ContDiffAt ℝ n (sumAddProd A B C D) z := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    (n := n) |>.contDiffAt (x := z)
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    (n := n) |>.contDiffAt (x := z)
  exact ((hA.comp z h0).add (hB.comp z h1)).add ((hC.comp z h0).mul (hD.comp z h1))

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

private theorem hasGradientAt_sumAddProd {z : EuclideanSpace ℝ (Fin 2)}
    (hA : DifferentiableAt ℝ A (z 0)) (hB : DifferentiableAt ℝ B (z 1))
    (hC : DifferentiableAt ℝ C (z 0)) (hD : DifferentiableAt ℝ D (z 1)) :
    HasGradientAt (sumAddProd A B C D) (gradField A B C D z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 0
  have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 1
  have a0 := hA.hasDerivAt.comp_hasFDerivAt z hp0
  have b1 := hB.hasDerivAt.comp_hasFDerivAt z hp1
  have c0 := hC.hasDerivAt.comp_hasFDerivAt z hp0
  have d1 := hD.hasDerivAt.comp_hasFDerivAt z hp1
  refine ((a0.add b1).add (c0.mul d1)).congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, PiLp.proj_apply, Function.comp_apply, smul_eq_mul,
    toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, gradField_apply_zero, gradField_apply_one]
  ring

private theorem gradient_sumAddProd (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hC : Differentiable ℝ C) (hD : Differentiable ℝ D) :
    ∇ (sumAddProd A B C D) = gradField A B C D :=
  funext fun _ ↦ (hasGradientAt_sumAddProd (hA _) (hB _) (hC _) (hD _)).gradient

/-- The first coordinate of the gradient of `A x + B y + C x * D y` is `A' x + C' x * D y`. -/
theorem gradient_sumAddProd_apply_zero (z : EuclideanSpace ℝ (Fin 2))
    (hA : DifferentiableAt ℝ A (z 0)) (hB : DifferentiableAt ℝ B (z 1))
    (hC : DifferentiableAt ℝ C (z 0)) (hD : DifferentiableAt ℝ D (z 1)) :
    ∇ (sumAddProd A B C D) z 0 = deriv A (z 0) + deriv C (z 0) * D (z 1) := by
  rw [(hasGradientAt_sumAddProd hA hB hC hD).gradient, gradField_apply_zero]

/-- The second coordinate of the gradient of `A x + B y + C x * D y` is `B' y + C x * D' y`. -/
theorem gradient_sumAddProd_apply_one (z : EuclideanSpace ℝ (Fin 2))
    (hA : DifferentiableAt ℝ A (z 0)) (hB : DifferentiableAt ℝ B (z 1))
    (hC : DifferentiableAt ℝ C (z 0)) (hD : DifferentiableAt ℝ D (z 1)) :
    ∇ (sumAddProd A B C D) z 1 = deriv B (z 1) + C (z 0) * deriv D (z 1) := by
  rw [(hasGradientAt_sumAddProd hA hB hC hD).gradient, gradField_apply_one]

/-- The critical points of `A x + B y + C x * D y` are the common zeros of the two coordinates of
its gradient. -/
theorem fderiv_sumAddProd_eq_zero_iff (z : EuclideanSpace ℝ (Fin 2))
    (hA : DifferentiableAt ℝ A (z 0)) (hB : DifferentiableAt ℝ B (z 1))
    (hC : DifferentiableAt ℝ C (z 0)) (hD : DifferentiableAt ℝ D (z 1)) :
    fderiv ℝ (sumAddProd A B C D) z = 0 ↔
      deriv A (z 0) + deriv C (z 0) * D (z 1) = 0 ∧
        deriv B (z 1) + C (z 0) * deriv D (z 1) = 0 := by
  have h : fderiv ℝ (sumAddProd A B C D) z = 0 ↔ ∇ (sumAddProd A B C D) z = 0 := by
    simp [gradient]
  rw [h, (hasGradientAt_sumAddProd hA hB hC hD).gradient]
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

private theorem hasFDerivAt_gradField {z : EuclideanSpace ℝ (Fin 2)}
    (hA : ContDiffAt ℝ 2 A (z 0)) (hB : ContDiffAt ℝ 2 B (z 1))
    (hC : ContDiffAt ℝ 2 C (z 0)) (hD : ContDiffAt ℝ 2 D (z 1)) :
    HasFDerivAt (gradField A B C D) (hessField A B C D z) z := by
  have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 0
  have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 1
  have a0 := hA.differentiableAt_deriv_two.hasDerivAt.comp_hasFDerivAt z hp0
  have b1 := hB.differentiableAt_deriv_two.hasDerivAt.comp_hasFDerivAt z hp1
  have c0 := (hC.differentiableAt two_ne_zero).hasDerivAt.comp_hasFDerivAt z hp0
  have c0' := hC.differentiableAt_deriv_two.hasDerivAt.comp_hasFDerivAt z hp0
  have d1 := (hD.differentiableAt two_ne_zero).hasDerivAt.comp_hasFDerivAt z hp1
  have d1' := hD.differentiableAt_deriv_two.hasDerivAt.comp_hasFDerivAt z hp1
  have g0 := (a0.add (c0'.mul d1)).smul_const e₀
  have g1 := (b1.add (c0.mul d1')).smul_const e₁
  refine (g0.add g1).congr_fderiv ?_
  rw [hessField]
  congr 2 <;> ext u <;>
    simp only [add_apply, smul_apply, PiLp.proj_apply, Function.comp_apply, smul_eq_mul] <;>
    ring

/-- Near a point where the four functions are `C²` at the coordinates, the gradient is the
gradient field. -/
private theorem gradient_sumAddProd_eventuallyEq {z : EuclideanSpace ℝ (Fin 2)}
    (hA : ContDiffAt ℝ 2 A (z 0)) (hB : ContDiffAt ℝ 2 B (z 1))
    (hC : ContDiffAt ℝ 2 C (z 0)) (hD : ContDiffAt ℝ 2 D (z 1)) :
    ∇ (sumAddProd A B C D) =ᶠ[𝓝 z] gradField A B C D := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    |>.continuousAt (x := z) |>.tendsto
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    |>.continuousAt (x := z) |>.tendsto
  filter_upwards [h0.eventually (hA.eventually (by simp)), h1.eventually (hB.eventually (by simp)),
    h0.eventually (hC.eventually (by simp)), h1.eventually (hD.eventually (by simp))]
    with w ha hb hc hd
  exact (hasGradientAt_sumAddProd (ha.differentiableAt two_ne_zero)
    (hb.differentiableAt two_ne_zero) (hc.differentiableAt two_ne_zero)
    (hd.differentiableAt two_ne_zero)).gradient

private theorem hessianOperator_sumAddProd {z : EuclideanSpace ℝ (Fin 2)}
    (hA : ContDiffAt ℝ 2 A (z 0)) (hB : ContDiffAt ℝ 2 B (z 1))
    (hC : ContDiffAt ℝ 2 C (z 0)) (hD : ContDiffAt ℝ 2 D (z 1)) :
    hessianOperator (sumAddProd A B C D) z = hessField A B C D z := by
  rw [← fderiv_gradient, (gradient_sumAddProd_eventuallyEq hA hB hC hD).fderiv_eq]
  exact (hasFDerivAt_gradField hA hB hC hD).fderiv

/-- **The Hessian quadratic form of `A x + B y + C x * D y`.** It is
`a u₀² + 2 b u₀ u₁ + d u₁²` with `a = A'' x + C'' x * D y`, `b = C' x * D' y` and
`d = B'' y + C x * D'' y`. -/
theorem hessianQuadraticForm_sumAddProd (z : EuclideanSpace ℝ (Fin 2))
    (hA : ContDiffAt ℝ 2 A (z 0)) (hB : ContDiffAt ℝ 2 B (z 1))
    (hC : ContDiffAt ℝ 2 C (z 0)) (hD : ContDiffAt ℝ 2 D (z 1))
    (u : EuclideanSpace ℝ (Fin 2)) :
    hessianQuadraticForm (sumAddProd A B C D) z u =
      (deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)) * u 0 ^ 2 +
        2 * (deriv C (z 0) * deriv D (z 1)) * u 0 * u 1 +
        (deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)) * u 1 ^ 2 := by
  rw [hessianQuadraticForm_apply, ← inner_hessianOperator_left,
    hessianOperator_sumAddProd hA hB hC hD, hessField_apply, PiLp.inner_apply, Fin.sum_univ_two,
    smul_e₀_add_smul_e₁_apply_zero, smul_e₀_add_smul_e₁_apply_one]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- **A Lipschitz constant for the gradient.** If the diagonal entries of the Hessian matrix of
`A x + B y + C x * D y` are bounded by `Ma` and `Md` in absolute value at every point, and the
off-diagonal entry by `Mb`, its gradient is `(max Ma Md + Mb)`-Lipschitz. -/
theorem lipschitzWith_gradient_sumAddProd (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hC : ContDiff ℝ 2 C) (hD : ContDiff ℝ 2 D) {Ma Mb Md : ℝ≥0}
    (ha : ∀ x y, |deriv (deriv A) x + deriv (deriv C) x * D y| ≤ Ma)
    (hb : ∀ x y, |deriv C x * deriv D y| ≤ Mb)
    (hd : ∀ x y, |deriv (deriv B) y + C x * deriv (deriv D) y| ≤ Md) :
    LipschitzWith (max Ma Md + Mb) (∇ (sumAddProd A B C D)) := by
  have hG (z : EuclideanSpace ℝ (Fin 2)) := hasFDerivAt_gradField (z := z) hA.contDiffAt
    hB.contDiffAt hC.contDiffAt hD.contDiffAt
  rw [gradient_sumAddProd (hA.differentiable two_ne_zero) (hB.differentiable two_ne_zero)
    (hC.differentiable two_ne_zero) (hD.differentiable two_ne_zero)]
  refine lipschitzWith_of_nnNorm_fderiv_le (fun z ↦ (hG z).differentiableAt) fun z ↦ ?_
  rw [(hG z).fderiv, ← NNReal.coe_le_coe, coe_nnNorm,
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
  have hsum := add_mul_sq_add_add_mul_sq_le
    ((ha (z 0) (z 1)).trans (le_max_left _ (Md : ℝ))) (hb (z 0) (z 1))
    ((hd (z 0) (z 1)).trans (le_max_right (Ma : ℝ) _)) (u 0) (u 1)
  rw [← Real.sq_sqrt (add_nonneg (sq_nonneg (u 0)) (sq_nonneg (u 1))), ← mul_pow] at hsum
  rw [hv, hu]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-! ### Nondegenerate critical points and their index -/

/-- At a point where the off-diagonal entry `C' x * D' y` of the Hessian matrix vanishes,
the Hessian quadratic form is the diagonal form with entries `A'' x + C'' x * D y` and
`B'' y + C x * D'' y`. -/
private theorem hessianQuadraticForm_sumAddProd_of_mul_eq_zero {z : EuclideanSpace ℝ (Fin 2)}
    (hA : ContDiffAt ℝ 2 A (z 0)) (hB : ContDiffAt ℝ 2 B (z 1))
    (hC : ContDiffAt ℝ 2 C (z 0)) (hD : ContDiffAt ℝ 2 D (z 1))
    (hb : deriv C (z 0) * deriv D (z 1) = 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    hessianQuadraticForm (sumAddProd A B C D) z u =
      ∑ i, ![deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1),
        deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)] i * u i ^ 2 := by
  rw [hessianQuadraticForm_sumAddProd z hA hB hC hD, hb, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- At a point where the off-diagonal entry vanishes, the Hessian quadratic form is the weighted sum
of squares with the two diagonal entries as weights, read through the coordinates of the plane. -/
private theorem hessianQuadraticForm_sumAddProd_eq_comp {z : EuclideanSpace ℝ (Fin 2)}
    (hA : ContDiffAt ℝ 2 A (z 0)) (hB : ContDiffAt ℝ 2 B (z 1))
    (hC : ContDiffAt ℝ 2 C (z 0)) (hD : ContDiffAt ℝ 2 D (z 1))
    (hb : deriv C (z 0) * deriv D (z 1) = 0) :
    hessianQuadraticForm (sumAddProd A B C D) z =
      (QuadraticMap.weightedSumSquares ℝ ![deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1),
        deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)]).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap := by
  ext u
  rw [hessianQuadraticForm_sumAddProd_of_mul_eq_zero hA hB hC hD hb u]
  simp [QuadraticMap.weightedSumSquares_apply, sq]

/-- The derivative of the gradient field is injective exactly when the determinant
`a d - b²` of the Hessian matrix does not vanish. -/
private theorem injective_hessField_iff {z : EuclideanSpace ℝ (Fin 2)} :
    Function.Injective (hessField A B C D z) ↔
      (deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)) *
          (deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)) -
        (deriv C (z 0) * deriv D (z 1)) ^ 2 ≠ 0 := by
  have hv (v : EuclideanSpace ℝ (Fin 2)) : hessField A B C D z v = 0 ↔
      (deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)) * v 0 +
          deriv C (z 0) * deriv D (z 1) * v 1 = 0 ∧
        deriv C (z 0) * deriv D (z 1) * v 0 +
          (deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)) * v 1 = 0 := by
    rw [hessField_apply]
    refine ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩,
      fun ⟨h0, h1⟩ ↦ PiLp.ext <| Fin.forall_fin_two.2 ⟨by simp [h0], by simp [h1]⟩⟩
  rw [injective_iff_map_eq_zero]
  set a := deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)
  set b := deriv C (z 0) * deriv D (z 1)
  set d := deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)
  refine ⟨fun h hdet ↦ ?_, fun hdet v hv0 ↦ ?_⟩
  · -- A nonzero vector in the kernel: `(1, 0)` if `a = b = 0`, and `(b, -a)` otherwise.
    by_cases hab : a = 0 ∧ b = 0
    · have := h (EuclideanSpace.single 0 1) ((hv _).2 (by simp [hab.1, hab.2]))
      simp at this
    · have := h !₂[b, -a] ((hv _).2 ⟨by simp; ring, by simp; linear_combination -hdet⟩)
      exact hab ⟨by simpa using congrArg (· 1) this, by simpa using congrArg (· 0) this⟩
  · obtain ⟨h0, h1⟩ := (hv v).1 hv0
    have e0 : (a * d - b ^ 2) * v 0 = 0 := by linear_combination d * h0 - b * h1
    have e1 : (a * d - b ^ 2) * v 1 = 0 := by linear_combination a * h1 - b * h0
    exact PiLp.ext <| Fin.forall_fin_two.2
      ⟨by simpa using (mul_eq_zero.1 e0).resolve_left hdet,
        by simpa using (mul_eq_zero.1 e1).resolve_left hdet⟩

/-- **Nondegenerate critical points of `A x + B y + C x * D y`.** A point is a nondegenerate
critical point exactly when it is critical and the determinant `a d - b²` of the Hessian matrix,
with `a = A'' x + C'' x * D y`, `b = C' x * D' y` and `d = B'' y + C x * D'' y`, does not
vanish. -/
theorem isNondegenerateCriticalPoint_sumAddProd_iff {z : EuclideanSpace ℝ (Fin 2)}
    (hA : ContDiffAt ℝ 2 A (z 0)) (hB : ContDiffAt ℝ 2 B (z 1))
    (hC : ContDiffAt ℝ 2 C (z 0)) (hD : ContDiffAt ℝ 2 D (z 1)) :
    IsNondegenerateCriticalPoint (sumAddProd A B C D) z ↔
      fderiv ℝ (sumAddProd A B C D) z = 0 ∧
        (deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)) *
            (deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)) -
          (deriv C (z 0) * deriv D (z 1)) ^ 2 ≠ 0 := by
  -- The Hessian bilinear form is `⟪hessField z v, w⟫`, so it is injective exactly when
  -- `hessField z` is.
  have key (v w : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fderiv ℝ (sumAddProd A B C D)) z v w = ⟪hessField A B C D z v, w⟫ := by
    rw [← inner_hessianOperator_left, hessianOperator_sumAddProd hA hB hC hD]
  rw [isNondegenerateCriticalPoint_iff_separatingLeft,
    ContinuousLinearMap.separatingLeft_toBilinForm_iff_injective, ← injective_hessField_iff,
    injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  simp only [contDiffAt_sumAddProd hA hB hC hD, true_and]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ h v ?_, fun h v hv ↦ h v ?_⟩
  · ext w
    rw [key, hv, inner_zero_left, zero_apply]
  · have := key v (hessField A B C D z v)
    rw [hv, zero_apply, eq_comm] at this
    exact inner_self_eq_zero.1 this

/-- **Nondegenerate critical points with diagonal Hessian.** A critical point at which the
off-diagonal entry `C' x * D' y` of the Hessian matrix vanishes and the diagonal entries
`A'' x + C'' x * D y` and `B'' y + C x * D'' y` do not is nondegenerate. -/
theorem isNondegenerateCriticalPoint_sumAddProd {z : EuclideanSpace ℝ (Fin 2)}
    (hA : ContDiffAt ℝ 2 A (z 0)) (hB : ContDiffAt ℝ 2 B (z 1))
    (hC : ContDiffAt ℝ 2 C (z 0)) (hD : ContDiffAt ℝ 2 D (z 1))
    (hz : fderiv ℝ (sumAddProd A B C D) z = 0) (hb : deriv C (z 0) * deriv D (z 1) = 0)
    (ha : deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1) ≠ 0)
    (hd : deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1) ≠ 0) :
    IsNondegenerateCriticalPoint (sumAddProd A B C D) z :=
  (isNondegenerateCriticalPoint_sumAddProd_iff hA hB hC hD).2
    ⟨hz, by rw [hb]; simpa using mul_ne_zero ha hd⟩

/-- **The Morse index of `A x + B y + C x * D y`** at a point where the off-diagonal entry
`C' x * D' y` of the Hessian matrix vanishes is the number of negative diagonal entries
`A'' x + C'' x * D y` and `B'' y + C x * D'' y`. -/
theorem morseIndex_sumAddProd {z : EuclideanSpace ℝ (Fin 2)}
    (hA : ContDiffAt ℝ 2 A (z 0)) (hB : ContDiffAt ℝ 2 B (z 1))
    (hC : ContDiffAt ℝ 2 C (z 0)) (hD : ContDiffAt ℝ 2 D (z 1))
    (hb : deriv C (z 0) * deriv D (z 1) = 0) :
    morseIndex (sumAddProd A B C D) z =
      {i | ![deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1),
        deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)] i < 0}.ncard := by
  rw [morseIndex_def, hessianQuadraticForm_sumAddProd_eq_comp hA hB hC hD hb,
    QuadraticForm.sigNeg_comp_of_surjective _ (LinearEquiv.surjective _),
    QuadraticForm.sigNeg_weightedSumSquares]

private theorem ne_zero_or_ne_zero_of_ne_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    u 0 ≠ 0 ∨ u 1 ≠ 0 := by
  by_contra! h
  exact hu (PiLp.ext <| Fin.forall_fin_two.2 ⟨by simp [h.1], by simp [h.2]⟩)

/-- **The Morse index of `A x + B y + C x * D y` with positive definite Hessian.** At a point where
the Hessian matrix has positive entry `a = A'' x + C'' x * D y` and positive determinant `a d - b²`,
with `b = C' x * D' y` and `d = B'' y + C x * D'' y`, the Morse index is `0`. -/
theorem morseIndex_sumAddProd_eq_zero {z : EuclideanSpace ℝ (Fin 2)}
    (hA : ContDiffAt ℝ 2 A (z 0)) (hB : ContDiffAt ℝ 2 B (z 1))
    (hC : ContDiffAt ℝ 2 C (z 0)) (hD : ContDiffAt ℝ 2 D (z 1))
    (ha : 0 < deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1))
    (hdet : 0 < (deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)) *
        (deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)) -
      (deriv C (z 0) * deriv D (z 1)) ^ 2) :
    morseIndex (sumAddProd A B C D) z = 0 := by
  rw [morseIndex_def, ← QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero]
  intro u
  rw [hessianQuadraticForm_sumAddProd z hA hB hC hD]
  exact nonneg_of_discrim_le_zero ha (by rw [discrim]; linarith) _ _

/-- **The Morse index of `A x + B y + C x * D y` when the Hessian determinant is negative.** At a
point where the determinant `a d - b²` of the Hessian matrix is negative, with
`a = A'' x + C'' x * D y`, `b = C' x * D' y` and `d = B'' y + C x * D'' y`, the Morse index is
`1`. -/
theorem morseIndex_sumAddProd_eq_one {z : EuclideanSpace ℝ (Fin 2)}
    (hA : ContDiffAt ℝ 2 A (z 0)) (hB : ContDiffAt ℝ 2 B (z 1))
    (hC : ContDiffAt ℝ 2 C (z 0)) (hD : ContDiffAt ℝ 2 D (z 1))
    (hdet : (deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)) *
        (deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)) -
      (deriv C (z 0) * deriv D (z 1)) ^ 2 < 0) :
    morseIndex (sumAddProd A B C D) z = 1 := by
  set a := deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)
  set b := deriv C (z 0) * deriv D (z 1)
  set d := deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)
  set Q := hessianQuadraticForm (sumAddProd A B C D) z
  have hQ (u v : ℝ) : Q !₂[u, v] = a * u ^ 2 + 2 * b * u * v + d * v ^ 2 := by
    simp [Q, a, b, d, hessianQuadraticForm_sumAddProd z hA hB hC hD]
  rw [morseIndex_def]
  -- The form takes a negative value, so its negative index is at least `1`, and a positive value
  -- `Q p`, so it is positive definite on the line through `p` and its negative index is at most
  -- the codimension `1` of that line.
  have hdisc : 0 < discrim a (2 * b) d := by rw [discrim]; linarith
  obtain ⟨u, v, hneg⟩ := exists_neg_of_discrim_pos hdisc
  obtain ⟨u', v', hpos⟩ := exists_neg_of_discrim_pos (by rwa [← discrim_neg] at hdisc)
  rw [← hQ] at hneg
  replace hpos : 0 < Q !₂[u', v'] := by rw [hQ]; linarith
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h ↦
    ((QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q).2 h _).not_gt hneg)
  have hp : !₂[u', v'] ≠ 0 := fun h ↦ by simp [h] at hpos
  have := QuadraticForm.sigNeg_le_sigNeg_restrict_add Q (ℝ ∙ !₂[u', v'])
  rwa [QuadraticForm.sigNeg_eq_zero_of_posDef (QuadraticMap.posDef_restrict_span_singleton hpos),
    finrank_span_singleton hp, finrank_euclideanSpace_fin] at this

/-- **The Morse index of `A x + B y + C x * D y` with negative definite Hessian.** At a point where
the Hessian matrix has negative entry `a = A'' x + C'' x * D y` and positive determinant `a d - b²`,
with `b = C' x * D' y` and `d = B'' y + C x * D'' y`, the Morse index is `2`. -/
theorem morseIndex_sumAddProd_eq_two {z : EuclideanSpace ℝ (Fin 2)}
    (hA : ContDiffAt ℝ 2 A (z 0)) (hB : ContDiffAt ℝ 2 B (z 1))
    (hC : ContDiffAt ℝ 2 C (z 0)) (hD : ContDiffAt ℝ 2 D (z 1))
    (ha : deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1) < 0)
    (hdet : 0 < (deriv (deriv A) (z 0) + deriv (deriv C) (z 0) * D (z 1)) *
        (deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)) -
      (deriv C (z 0) * deriv D (z 1)) ^ 2) :
    morseIndex (sumAddProd A B C D) z = 2 := by
  -- The negated Hessian form is positive definite, so its positive index is the dimension `2`.
  rw [morseIndex_def, ← sigPos_neg, QuadraticForm.sigPos_eq_finrank_of_posDef,
    finrank_euclideanSpace_fin]
  intro u hu
  rw [neg_apply, hessianQuadraticForm_sumAddProd z hA hB hC hD]
  have := pos_of_discrim_lt_zero (neg_pos.2 ha) (b := -(2 * (deriv C (z 0) * deriv D (z 1))))
    (c := -(deriv (deriv B) (z 1) + C (z 0) * deriv (deriv D) (z 1)))
    (by rw [discrim]; linarith) (ne_zero_or_ne_zero_of_ne_zero hu)
  linarith

end TauCeti
