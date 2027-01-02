/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import TauCeti.Analysis.Calculus.ImplicitFunction.Contracting
public import TauCeti.Analysis.Optimization.GradientDescent.Basic
public import TauCeti.Analysis.Optimization.LipschitzSmooth
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# DARTS' approximations of the architecture gradient on its scalar example

Differentiable architecture search (DARTS) replaces the architecture gradient, the derivative of
the validation loss `E (α, w (α))` along the trained weights `w (α)`, by one of two cheaper
quantities evaluated at the current weights: the *first-order gradient* `∂_α E (α, w)`, and the
*one-step gradient*, the derivative at `α` of `α' ↦ E (α', w - ξ ∇_w g (α', w))`, which
differentiates through a single gradient step of size `ξ` on the training loss `g`.

These examples compute everything on the scalar example of Figure 2 of DARTS,
`E (α, w) = α w - 2 α + 1` and `g (α, w) = w² - 2 α w + α²`, with the inner problem written
as the fixed point of the gradient step `Φ (α, w) = w - ξ ∇_w g (α, w)`.

* The slices of `g` are `2`-strongly convex and `2`-smooth, with minimizer `w (α) = α`, which is
  also the fixed point of `Φ (α, ·)`. For `0 < ξ < 1` these slices are contractions with
  constant `q = |1 - 2 ξ|`, the constant `max |1 - ξ μ| |1 - ξ K|` for `μ = K = 2`.
* The formula `∂_α E + ∂_w E ∘ (1 - ∂_w Φ)⁻¹ ∘ ∂_α Φ` of
  `TauCeti.hasFDerivAt_comp_fixedPointMap` gives the architecture gradient `2 α - 2`.
* The one-step gradient at weights `w` is `4 α ξ - 2 w ξ + w - 2` (DARTS, display (6)), which is
  its chain-rule expansion `∂_α E (α, w') - ξ ∂²_{α w} g (α, w) ∂_w E (α, w')` at the stepped
  weights `w' = Φ (α, w)` (DARTS, display (7)). At the optimum `w = α` it is
  `(1 + 2 ξ) α - 2`, while the first-order gradient is `α - 2`: they differ by `2 ξ α`, which is
  not zero when `ξ ≠ 0` and `α ≠ 0`, although the stepped weights `w'` equal `w`. The three
  gradients vanish at `α = 2` (first order), `α = 2 / (1 + 2 ξ)` (one step) and `α = 1` (the true
  optimum).
* For `0 < ξ ≤ 1 / 2` the errors of the two approximations are exactly
  `‖∂_w E‖ ‖∂_α Φ‖ / (1 - q)` and `‖∂_w E‖ q ‖∂_α Φ‖ / (1 - q)`, all partial derivatives taken at
  `(α, w (α))`: here `‖∂_w E‖ = |α|` and `‖∂_α Φ‖ = 2 ξ`. For any family of `q`-contractions
  these two quantities bound the errors of the two approximations, so on this example the bounds
  are attained. For `ξ = 3 / 4`, where `q = 1 / 2`, at `α = 3` the errors are `3` and `3 / 2`,
  against `9` and `9 / 2`.

## References

* H. Liu, K. Simonyan, Y. Yang, *DARTS: Differentiable architecture search*, ICLR 2019,
  arXiv:1806.09055, §2.3, displays (5)–(7) and Figure 2.
* R. Grazzi, L. Franceschi, M. Pontil, S. Salzo, *On the iteration complexity of hypergradient
  computation*, ICML 2020, arXiv:2006.16218, equations (4) and (5), proved as Theorem A.1, for the
  hypergradient of a fixed point.
-/

public section

open scoped NNReal Gradient
open ContinuousLinearMap TauCeti

namespace TauCeti.Examples.DartsFigureTwo

/-! ### The validation loss, the training loss and the gradient step -/

/-- The validation loss `E (α, w) = α w - 2 α + 1` of DARTS' Figure 2, with the architecture
`α` first and the weight `w` second. -/
def validationLoss (p : ℝ × ℝ) : ℝ :=
  p.1 * p.2 - 2 * p.1 + 1

/-- The training loss `g (α, w) = w² - 2 α w + α²` of DARTS' Figure 2. -/
def trainingLoss (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 - 2 * p.1 * p.2 + p.1 ^ 2

/-- The inner iteration of DARTS' Figure 2: a gradient step of size `ξ` on the training loss in
the weight, `Φ (α, w) = w - ξ ∇_w g (α, w)`. -/
noncomputable def innerStep (ξ : ℝ) (p : ℝ × ℝ) : ℝ :=
  gradientStep (fun v ↦ trainingLoss (p.1, v)) ξ p.2

/-- The validation loss at `(α, w)` is `α w - 2 α + 1`. -/
@[simp]
theorem validationLoss_apply (l w : ℝ) : validationLoss (l, w) = l * w - 2 * l + 1 :=
  (rfl)

/-- The slices of the training loss are the squares `(w - α)²`. -/
@[simp]
theorem trainingLoss_apply (l w : ℝ) : trainingLoss (l, w) = (w - l) ^ 2 := by
  rw [trainingLoss]
  ring

/-- The derivative of the training loss in the weight is `2 (w - α)`. -/
theorem hasDerivAt_trainingLoss (l w : ℝ) :
    HasDerivAt (fun v ↦ trainingLoss (l, v)) (2 * (w - l)) w := by
  have h := (hasGradientAt_norm_sq_sub l w).hasDerivAt'
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at h
  simpa only [trainingLoss_apply] using h

/-- The gradient of the training loss in the weight is `2 (w - α)`. -/
theorem gradient_trainingLoss (l w : ℝ) : ∇ (fun v ↦ trainingLoss (l, v)) w = 2 * (w - l) := by
  rw [gradient_eq_deriv', (hasDerivAt_trainingLoss l w).deriv]

/-- The inner iteration is a gradient step of size `ξ` on the training loss in the weight. -/
theorem innerStep_def (ξ : ℝ) (p : ℝ × ℝ) :
    innerStep ξ p = gradientStep (fun v ↦ trainingLoss (p.1, v)) ξ p.2 :=
  (rfl)

/-- The gradient step on the training loss is the affine map `w ↦ (1 - 2 ξ) w + 2 ξ α`. -/
@[simp]
theorem innerStep_apply (ξ l w : ℝ) : innerStep ξ (l, w) = (1 - 2 * ξ) * w + 2 * ξ * l := by
  rw [innerStep_def, gradientStep_def, gradient_trainingLoss, smul_eq_mul]
  ring

/-- The slices of the training loss are `2`-strongly convex. -/
theorem strongConvexOn_trainingLoss (l : ℝ) :
    StrongConvexOn Set.univ 2 fun v ↦ trainingLoss (l, v) := by
  rw [strongConvexOn_iff_convex]
  have h : (fun v : ℝ ↦ trainingLoss (l, v) - 2 / 2 * ‖v‖ ^ 2) =
      fun v ↦ LinearMap.mulLeft ℝ (-2 * l) v + l ^ 2 := by
    ext v
    rw [trainingLoss_apply, Real.norm_eq_abs, sq_abs, LinearMap.mulLeft_apply]
    ring
  rw [h]
  exact ((LinearMap.mulLeft ℝ (-2 * l)).convexOn convex_univ).add_const _

/-- The slices of the training loss are `2`-smooth: their gradient `2 (w - α)` is
`2`-Lipschitz. -/
theorem lipschitzSmoothWith_trainingLoss (l : ℝ) :
    LipschitzSmoothWith ℝ 2 fun v ↦ trainingLoss (l, v) := by
  refine .of_lipschitzWith_gradient (fun w ↦ (hasDerivAt_trainingLoss l w).differentiableAt) ?_
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  rw [gradient_trainingLoss, gradient_trainingLoss, Real.dist_eq, Real.dist_eq, ← mul_sub,
    abs_mul, sub_sub_sub_cancel_right]
  norm_num

/-- The weight `w (α) = α` minimizes the training loss. -/
theorem isMinOn_trainingLoss (l : ℝ) : IsMinOn (fun v ↦ trainingLoss (l, v)) Set.univ l :=
  isMinOn_univ_iff.mpr fun v ↦ by
    rw [trainingLoss_apply, trainingLoss_apply, sub_self, sq, zero_mul]
    positivity

/-- For `0 < ξ < 1` the gradient steps are contractions with constant `q = |1 - 2 ξ|`, which is
`max |1 - ξ μ| |1 - ξ K|` for the strong convexity and smoothness constants `μ = K = 2`. -/
theorem contractingWith_innerStep {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1) (l : ℝ) :
    ContractingWith ‖1 - 2 * ξ‖₊ fun v ↦ innerStep ξ (l, v) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  · rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one, abs_lt]
    constructor <;> linarith
  · rw [innerStep_apply, innerStep_apply, Real.dist_eq, Real.dist_eq, coe_nnNorm,
      Real.norm_eq_abs, add_sub_add_right_eq_sub, ← mul_sub, abs_mul]

/-- If the gradient steps are contractions with some constant, then `0 < ξ < 1`: the slope
`1 - 2 ξ` of the affine slices has absolute value below `1`. -/
theorem pos_and_lt_one_of_contractingWith_innerStep {ξ : ℝ} {q : ℝ≥0} {l : ℝ}
    (hc : ContractingWith q fun v ↦ innerStep ξ (l, v)) : 0 < ξ ∧ ξ < 1 := by
  have h := hc.2.dist_le_mul 1 0
  rw [innerStep_apply, innerStep_apply, Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub,
    ← mul_sub, sub_zero, mul_one, abs_one, mul_one] at h
  have h' := abs_lt.mp (h.trans_lt (by exact_mod_cast hc.1 : (q : ℝ) < 1))
  constructor <;> linarith [h'.1, h'.2]

/-! ### Partial derivatives -/

/-- The derivative of the validation loss at `(α, w)` is `(a, v) ↦ (w - 2) a + α v`. -/
theorem hasFDerivAt_validationLoss (l w : ℝ) :
    HasFDerivAt validationLoss ((w - 2) • fst ℝ ℝ ℝ + l • snd ℝ ℝ ℝ) (l, w) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (fst ℝ ℝ ℝ) (l, w) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (snd ℝ ℝ ℝ) (l, w) := hasFDerivAt_snd
  have h := ((hfst.mul hsnd).sub (hfst.const_mul (2 : ℝ))).add_const (1 : ℝ)
  rw [show validationLoss = fun p ↦ p.1 * p.2 - 2 * p.1 + 1 from
    funext fun p ↦ validationLoss_apply p.1 p.2]
  refine h.congr_fderiv ?_
  ext <;> simp

/-- The derivative of the gradient step at `(α, w)` is `(a, v) ↦ 2 ξ a + (1 - 2 ξ) v`. -/
theorem hasFDerivAt_innerStep (ξ l w : ℝ) :
    HasFDerivAt (innerStep ξ) ((2 * ξ) • fst ℝ ℝ ℝ + (1 - 2 * ξ) • snd ℝ ℝ ℝ) (l, w) := by
  have h : innerStep ξ = fun p ↦ (1 - 2 * ξ) * p.2 + 2 * ξ * p.1 := by
    ext ⟨l, w⟩
    exact innerStep_apply ξ l w
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (fst ℝ ℝ ℝ) (l, w) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (snd ℝ ℝ ℝ) (l, w) := hasFDerivAt_snd
  rw [h]
  refine ((hsnd.const_mul (1 - 2 * ξ)).add (hfst.const_mul (2 * ξ))).congr_fderiv ?_
  ext <;> simp

/-- The partial derivative `∂_α E (α, w)` is multiplication by `w - 2`. -/
theorem fderiv_validationLoss_comp_inl (l w : ℝ) :
    fderiv ℝ validationLoss (l, w) ∘L .inl ℝ ℝ ℝ = toSpanSingleton ℝ (w - 2) := by
  rw [(hasFDerivAt_validationLoss l w).fderiv]
  ext
  simp

/-- The partial derivative `∂_w E (α, w)` is multiplication by `α`. -/
theorem spatialFDeriv_validationLoss (l w : ℝ) :
    spatialFDeriv (𝕜 := ℝ) validationLoss w l = toSpanSingleton ℝ l := by
  rw [spatialFDeriv_def, (hasFDerivAt_validationLoss l w).fderiv]
  ext
  simp

/-- The partial derivative `∂_α Φ (α, w)` is multiplication by `2 ξ`. -/
theorem fderiv_innerStep_comp_inl (ξ l w : ℝ) :
    fderiv ℝ (innerStep ξ) (l, w) ∘L .inl ℝ ℝ ℝ = toSpanSingleton ℝ (2 * ξ) := by
  rw [(hasFDerivAt_innerStep ξ l w).fderiv]
  ext
  simp

/-- The partial derivative `∂_w Φ (α, w)` is multiplication by `1 - 2 ξ`. -/
theorem spatialFDeriv_innerStep (ξ l w : ℝ) :
    spatialFDeriv (𝕜 := ℝ) (innerStep ξ) w l = toSpanSingleton ℝ (1 - 2 * ξ) := by
  rw [spatialFDeriv_def, (hasFDerivAt_innerStep ξ l w).fderiv]
  ext
  simp

/-- The inverse of `1 - ∂_w Φ (α, w)`, which is multiplication by `2 ξ`, is multiplication by
`(2 ξ)⁻¹`. For `ξ = 0` the operator is not invertible, and both sides are `0` by convention. -/
theorem inverse_one_sub_spatialFDeriv_innerStep (ξ l w : ℝ) :
    (1 - spatialFDeriv (𝕜 := ℝ) (innerStep ξ) w l).inverse = toSpanSingleton ℝ (2 * ξ)⁻¹ := by
  have h : 1 - spatialFDeriv (𝕜 := ℝ) (innerStep ξ) w l = (2 * ξ) • .id ℝ ℝ := by
    rw [spatialFDeriv_innerStep]
    ext
    simp
  rw [h, inverse_smul, inverse_id]
  ext
  simp

/-- The mixed second derivative `∂²_{α w} g` of the training loss is `-2`. -/
theorem hasDerivAt_deriv_trainingLoss (l w : ℝ) :
    HasDerivAt (fun x ↦ deriv (fun v ↦ trainingLoss (x, v)) w) (-2) l := by
  simp_rw [(hasDerivAt_trainingLoss _ w).deriv]
  simpa using ((hasDerivAt_id l).const_sub w).const_mul (2 : ℝ)

/-! ### The one-step gradient -/

/-- **The one-step gradient.** The derivative at `α` of `α' ↦ E (α', Φ (α', w))`, which
differentiates through one gradient step from the weight `w`, is `4 α ξ - 2 w ξ + w - 2`
(DARTS, display (6)). -/
theorem hasDerivAt_validationLoss_comp_innerStep (ξ l w : ℝ) :
    HasDerivAt (fun x ↦ validationLoss (x, innerStep ξ (x, w)))
      (4 * l * ξ - 2 * w * ξ + w - 2) l := by
  have h := (((hasDerivAt_id l).mul (((hasDerivAt_id l).const_mul (2 * ξ)).const_add
    ((1 - 2 * ξ) * w))).sub ((hasDerivAt_id l).const_mul (2 : ℝ))).add_const (1 : ℝ)
  refine (h.congr_deriv (by simp; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp

/-- The one-step gradient is the chain-rule expansion
`∂_α E (α, w') - ξ ∂²_{α w} g (α, w) ∂_w E (α, w')` at the stepped weight `w' = Φ (α, w)`
(DARTS, display (7)). -/
example (ξ l w : ℝ) :
    deriv (fun x ↦ validationLoss (x, innerStep ξ (x, w))) l =
      (fderiv ℝ validationLoss (l, innerStep ξ (l, w)) ∘L .inl ℝ ℝ ℝ) 1 -
        ξ * deriv (fun x ↦ deriv (fun v ↦ trainingLoss (x, v)) w) l *
          spatialFDeriv (𝕜 := ℝ) validationLoss (innerStep ξ (l, w)) l 1 := by
  rw [(hasDerivAt_validationLoss_comp_innerStep ξ l w).deriv, fderiv_validationLoss_comp_inl,
    spatialFDeriv_validationLoss, (hasDerivAt_deriv_trainingLoss l w).deriv, innerStep_apply]
  simp
  ring

/-! ### The architecture gradient -/

section ArchitectureGradient

variable {ξ : ℝ} {q : ℝ≥0} (hc : ∀ l, ContractingWith q fun v ↦ innerStep ξ (l, v))
include hc

/-- The fixed point of the gradient step is the minimizer `w (α) = α` of the training loss. -/
@[simp]
theorem fixedPointMap_innerStep (l : ℝ) : fixedPointMap (innerStep ξ) hc l = l := by
  refine ((eq_fixedPointMap_iff (innerStep ξ) hc).mpr ?_).symm
  rw [innerStep_apply]
  ring

/-- **The architecture gradient.** The formula `∂_α E + ∂_w E ∘ (1 - ∂_w Φ)⁻¹ ∘ ∂_α Φ` of
`TauCeti.hasFDerivAt_comp_fixedPointMap` gives the derivative `2 α - 2` of the validation loss
along the trained weights. -/
theorem hasDerivAt_validationLoss_comp_fixedPointMap (l : ℝ) :
    HasDerivAt (fun x ↦ validationLoss (x, fixedPointMap (innerStep ξ) hc x)) (2 * l - 2) l := by
  have hξ := (pos_and_lt_one_of_contractingWith_innerStep (hc l)).1.ne'
  have h := hasFDerivAt_comp_fixedPointMap hc
    (hasFDerivAt_innerStep ξ l (fixedPointMap (innerStep ξ) hc l)).differentiableAt
    (hasFDerivAt_validationLoss l (fixedPointMap (innerStep ξ) hc l)).differentiableAt
  rw [fderiv_validationLoss_comp_inl, spatialFDeriv_validationLoss,
    inverse_one_sub_spatialFDeriv_innerStep, fderiv_innerStep_comp_inl,
    fixedPointMap_innerStep hc] at h
  refine hasDerivAt_iff_hasFDerivAt.mpr (h.congr_fderiv ?_)
  ext
  simp only [add_apply, comp_apply, toSpanSingleton_apply, smul_eq_mul]
  field_simp
  ring

/-- At the optimum the gradient step leaves the weight unchanged, `Φ (α, w (α)) = w (α)`, and the
one-step gradient is `(1 + 2 ξ) α - 2`, while the first-order gradient `∂_α E (α, w (α))` is
`α - 2`: the two differ by `2 ξ α`, which is not zero for `α ≠ 0`. -/
example (l : ℝ) :
    innerStep ξ (l, fixedPointMap (innerStep ξ) hc l) = fixedPointMap (innerStep ξ) hc l ∧
      HasDerivAt (fun x ↦ validationLoss (x, innerStep ξ (x, fixedPointMap (innerStep ξ) hc l)))
        ((1 + 2 * ξ) * l - 2) l ∧
      fderiv ℝ validationLoss (l, fixedPointMap (innerStep ξ) hc l) ∘L .inl ℝ ℝ ℝ =
        toSpanSingleton ℝ (l - 2) := by
  refine ⟨apply_fixedPointMap _ hc l, ?_, ?_⟩
  · rw [fixedPointMap_innerStep hc]
    exact (hasDerivAt_validationLoss_comp_innerStep ξ l l).congr_deriv (by ring)
  · rw [fixedPointMap_innerStep hc, fderiv_validationLoss_comp_inl]

/-- The architecture gradient `2 α - 2` vanishes only at the true optimum `α = 1`, the
first-order gradient `α - 2` only at `α = 2`, and the one-step gradient `(1 + 2 ξ) α - 2` only at
`α = 2 / (1 + 2 ξ)`. -/
example (l : ℝ) :
    (deriv (fun x ↦ validationLoss (x, fixedPointMap (innerStep ξ) hc x)) l = 0 ↔ l = 1) ∧
      ((fderiv ℝ validationLoss (l, l) ∘L .inl ℝ ℝ ℝ) 1 = 0 ↔ l = 2) ∧
      (deriv (fun x ↦ validationLoss (x, innerStep ξ (x, l))) l = 0 ↔ l = 2 / (1 + 2 * ξ)) := by
  have hξ := (pos_and_lt_one_of_contractingWith_innerStep (hc l)).1
  rw [(hasDerivAt_validationLoss_comp_fixedPointMap hc l).deriv, fderiv_validationLoss_comp_inl,
    (hasDerivAt_validationLoss_comp_innerStep ξ l l).deriv, toSpanSingleton_apply, one_smul,
    eq_div_iff (by positivity)]
  refine ⟨⟨fun h ↦ by linarith, fun h ↦ by rw [h]; ring⟩, ⟨fun h ↦ by linarith,
    fun h ↦ by rw [h]; ring⟩, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- The first-order gradient is at distance `|α|` from the architecture gradient. -/
theorem norm_fderiv_validationLoss_comp_inl_sub_fderiv_comp_fixedPointMap (l : ℝ) :
    ‖fderiv ℝ validationLoss (l, fixedPointMap (innerStep ξ) hc l) ∘L .inl ℝ ℝ ℝ -
        fderiv ℝ (fun x ↦ validationLoss (x, fixedPointMap (innerStep ξ) hc x)) l‖ = |l| := by
  rw [(hasDerivAt_iff_hasFDerivAt.mp (hasDerivAt_validationLoss_comp_fixedPointMap hc l)).fderiv,
    fixedPointMap_innerStep hc, fderiv_validationLoss_comp_inl, ← toSpanSingleton_sub,
    norm_toSpanSingleton, Real.norm_eq_abs, show l - 2 - (2 * l - 2) = -l by ring, abs_neg]

/-- The one-step gradient is at distance `|1 - 2 ξ| |α|` from the architecture gradient. -/
theorem norm_fderiv_validationLoss_comp_innerStep_sub_fderiv_comp_fixedPointMap (l : ℝ) :
    ‖fderiv ℝ (fun x ↦ validationLoss (x, innerStep ξ (x, fixedPointMap (innerStep ξ) hc l))) l -
        fderiv ℝ (fun x ↦ validationLoss (x, fixedPointMap (innerStep ξ) hc x)) l‖ =
      |1 - 2 * ξ| * |l| := by
  rw [(hasDerivAt_iff_hasFDerivAt.mp (hasDerivAt_validationLoss_comp_fixedPointMap hc l)).fderiv,
    fixedPointMap_innerStep hc,
    (hasDerivAt_iff_hasFDerivAt.mp (hasDerivAt_validationLoss_comp_innerStep ξ l l)).fderiv,
    ← toSpanSingleton_sub, norm_toSpanSingleton, Real.norm_eq_abs, ← abs_mul, ← abs_neg]
  congr 1
  ring

end ArchitectureGradient

/-! ### The error bounds are attained -/

/-- For `0 ≤ ξ ≤ 1 / 2` the norm `2 ξ` of `∂_α Φ (α, w)` is `1 - q` for `q = |1 - 2 ξ|`: this is
what makes the error bounds attained. -/
theorem norm_fderiv_innerStep_comp_inl {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1 / 2) (l w : ℝ) :
    ‖fderiv ℝ (innerStep ξ) (l, w) ∘L .inl ℝ ℝ ℝ‖ = 1 - ‖1 - 2 * ξ‖₊ := by
  rw [fderiv_innerStep_comp_inl, norm_toSpanSingleton, coe_nnNorm, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

section Sharpness

variable {ξ : ℝ} (hc : ∀ l, ContractingWith ‖1 - 2 * ξ‖₊ fun v ↦ innerStep ξ (l, v))
include hc

/-- **The bound on the first-order gradient is attained.** For `ξ ≤ 1 / 2` and the contraction
constant `q = |1 - 2 ξ|`, the first-order gradient is exactly `‖∂_w E‖ ‖∂_α Φ‖ / (1 - q)` away
from the architecture gradient, all partial derivatives being taken at `(α, w (α))`. -/
theorem norm_fderiv_validationLoss_comp_inl_sub_fderiv_comp_fixedPointMap_eq_div_one_sub
    (hξ : ξ ≤ 1 / 2) (l : ℝ) :
    ‖fderiv ℝ validationLoss (l, fixedPointMap (innerStep ξ) hc l) ∘L .inl ℝ ℝ ℝ -
        fderiv ℝ (fun x ↦ validationLoss (x, fixedPointMap (innerStep ξ) hc x)) l‖ =
      ‖spatialFDeriv (𝕜 := ℝ) validationLoss (fixedPointMap (innerStep ξ) hc l) l‖ *
        ‖fderiv ℝ (innerStep ξ) (l, fixedPointMap (innerStep ξ) hc l) ∘L .inl ℝ ℝ ℝ‖ /
          (1 - ‖1 - 2 * ξ‖₊) := by
  have hq : (1 : ℝ) - ‖1 - 2 * ξ‖₊ ≠ 0 := (sub_pos.mpr (by exact_mod_cast (hc l).1)).ne'
  rw [norm_fderiv_validationLoss_comp_inl_sub_fderiv_comp_fixedPointMap hc,
    spatialFDeriv_validationLoss, norm_toSpanSingleton, Real.norm_eq_abs,
    norm_fderiv_innerStep_comp_inl (pos_and_lt_one_of_contractingWith_innerStep (hc l)).1.le hξ,
    mul_div_cancel_right₀ _ hq]

/-- **The bound on the one-step gradient is attained.** For `ξ ≤ 1 / 2` and the contraction
constant `q = |1 - 2 ξ|`, the one-step gradient is exactly `‖∂_w E‖ q ‖∂_α Φ‖ / (1 - q)` away
from the architecture gradient, all partial derivatives being taken at `(α, w (α))`. -/
theorem norm_fderiv_validationLoss_comp_innerStep_sub_fderiv_comp_fixedPointMap_eq_div_one_sub
    (hξ : ξ ≤ 1 / 2) (l : ℝ) :
    ‖fderiv ℝ (fun x ↦ validationLoss (x, innerStep ξ (x, fixedPointMap (innerStep ξ) hc l))) l -
        fderiv ℝ (fun x ↦ validationLoss (x, fixedPointMap (innerStep ξ) hc x)) l‖ =
      ‖spatialFDeriv (𝕜 := ℝ) validationLoss (fixedPointMap (innerStep ξ) hc l) l‖ *
        ‖1 - 2 * ξ‖₊ *
          ‖fderiv ℝ (innerStep ξ) (l, fixedPointMap (innerStep ξ) hc l) ∘L .inl ℝ ℝ ℝ‖ /
            (1 - ‖1 - 2 * ξ‖₊) := by
  have hq : (1 : ℝ) - ‖1 - 2 * ξ‖₊ ≠ 0 := (sub_pos.mpr (by exact_mod_cast (hc l).1)).ne'
  rw [norm_fderiv_validationLoss_comp_innerStep_sub_fderiv_comp_fixedPointMap hc,
    spatialFDeriv_validationLoss, norm_toSpanSingleton,
    norm_fderiv_innerStep_comp_inl (pos_and_lt_one_of_contractingWith_innerStep (hc l)).1.le hξ,
    mul_div_cancel_right₀ _ hq, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]

end Sharpness

/-! ### Numerical values at `α = 3` -/

/-- At `α = 3` and `ξ = 1 / 4`, the first-order error is `3` and the one-step error `3 / 2`. -/
example :
    have hc := contractingWith_innerStep (ξ := 1 / 4) (by norm_num) (by norm_num)
    ‖fderiv ℝ validationLoss (3, fixedPointMap (innerStep (1 / 4)) hc 3) ∘L .inl ℝ ℝ ℝ -
        fderiv ℝ (fun x ↦ validationLoss (x, fixedPointMap (innerStep (1 / 4)) hc x)) 3‖ = 3 ∧
      ‖fderiv ℝ (fun x ↦ validationLoss
          (x, innerStep (1 / 4) (x, fixedPointMap (innerStep (1 / 4)) hc 3))) 3 -
        fderiv ℝ (fun x ↦ validationLoss (x, fixedPointMap (innerStep (1 / 4)) hc x)) 3‖ =
        3 / 2 := by
  intro hc
  rw [norm_fderiv_validationLoss_comp_inl_sub_fderiv_comp_fixedPointMap hc,
    norm_fderiv_validationLoss_comp_innerStep_sub_fderiv_comp_fixedPointMap hc]
  norm_num [abs_of_pos]

/-- At `α = 3` the one-step error is `1` for `ξ = 1 / 3`. -/
example :
    have hc := contractingWith_innerStep (ξ := 1 / 3) (by norm_num) (by norm_num)
    ‖fderiv ℝ (fun x ↦ validationLoss
          (x, innerStep (1 / 3) (x, fixedPointMap (innerStep (1 / 3)) hc 3))) 3 -
        fderiv ℝ (fun x ↦ validationLoss (x, fixedPointMap (innerStep (1 / 3)) hc x)) 3‖ = 1 := by
  intro hc
  rw [norm_fderiv_validationLoss_comp_innerStep_sub_fderiv_comp_fixedPointMap hc]
  norm_num [abs_of_pos]

/-- At `α = 3` the one-step error is `0` for `ξ = 1 / 2`, where a single gradient step reaches
the minimizer and `q = 0`. -/
example :
    have hc := contractingWith_innerStep (ξ := 1 / 2) (by norm_num) (by norm_num)
    ‖fderiv ℝ (fun x ↦ validationLoss
          (x, innerStep (1 / 2) (x, fixedPointMap (innerStep (1 / 2)) hc 3))) 3 -
        fderiv ℝ (fun x ↦ validationLoss (x, fixedPointMap (innerStep (1 / 2)) hc x)) 3‖ = 0 := by
  intro hc
  rw [norm_fderiv_validationLoss_comp_innerStep_sub_fderiv_comp_fixedPointMap hc]
  norm_num

/-- For `ξ = 3 / 4`, where `q = 1 / 2`, the bounds are not attained: at `α = 3` the first-order
and one-step errors are `3` and `3 / 2`, while the bounds `‖∂_w E‖ ‖∂_α Φ‖ / (1 - q)` and
`‖∂_w E‖ q ‖∂_α Φ‖ / (1 - q)` are `9` and `9 / 2`. -/
example :
    have hc := contractingWith_innerStep (ξ := 3 / 4) (by norm_num) (by norm_num)
    ‖fderiv ℝ validationLoss (3, fixedPointMap (innerStep (3 / 4)) hc 3) ∘L .inl ℝ ℝ ℝ -
        fderiv ℝ (fun x ↦ validationLoss (x, fixedPointMap (innerStep (3 / 4)) hc x)) 3‖ = 3 ∧
      ‖spatialFDeriv (𝕜 := ℝ) validationLoss (fixedPointMap (innerStep (3 / 4)) hc 3) 3‖ *
          ‖fderiv ℝ (innerStep (3 / 4)) (3, fixedPointMap (innerStep (3 / 4)) hc 3) ∘L
            .inl ℝ ℝ ℝ‖ / (1 - ‖1 - 2 * (3 / 4 : ℝ)‖₊) = 9 ∧
      ‖fderiv ℝ (fun x ↦ validationLoss
          (x, innerStep (3 / 4) (x, fixedPointMap (innerStep (3 / 4)) hc 3))) 3 -
        fderiv ℝ (fun x ↦ validationLoss (x, fixedPointMap (innerStep (3 / 4)) hc x)) 3‖ =
        3 / 2 ∧
      ‖spatialFDeriv (𝕜 := ℝ) validationLoss (fixedPointMap (innerStep (3 / 4)) hc 3) 3‖ *
          ‖1 - 2 * (3 / 4 : ℝ)‖₊ *
          ‖fderiv ℝ (innerStep (3 / 4)) (3, fixedPointMap (innerStep (3 / 4)) hc 3) ∘L
            .inl ℝ ℝ ℝ‖ / (1 - ‖1 - 2 * (3 / 4 : ℝ)‖₊) = 9 / 2 := by
  intro hc
  rw [norm_fderiv_validationLoss_comp_inl_sub_fderiv_comp_fixedPointMap hc,
    norm_fderiv_validationLoss_comp_innerStep_sub_fderiv_comp_fixedPointMap hc,
    spatialFDeriv_validationLoss, fderiv_innerStep_comp_inl, norm_toSpanSingleton,
    norm_toSpanSingleton, coe_nnNorm]
  norm_num [abs_of_pos, abs_of_neg]

end TauCeti.Examples.DartsFigureTwo
