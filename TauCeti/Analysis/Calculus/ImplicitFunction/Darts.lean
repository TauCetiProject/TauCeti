/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ImplicitFunction.Contracting

/-!
# First-order and one-step approximations of the fixed-point hypergradient

Let `Φ : P × X → X` have uniformly `q`-contracting slices on a complete normed space `X`, let
`w = TauCeti.fixedPointMap Φ hc` be its solution map and let `E : P × X → Y` be an outer
objective. The hypergradient, the derivative of `F t = E (t, w t)`, is
`∂₁E + ∂₂E ∘ (1 - A)⁻¹ ∘ B`, where `A = ∂₂Φ` and `B = ∂₁Φ` are taken at `(t, w t)`
(`TauCeti.hasFDerivAt_comp_fixedPointMap`). Differentiable architecture search (DARTS) replaces
it by one of two cheaper quantities, both evaluated at the current weights `w t`:

* the *first-order gradient* `∂₁E (t, w t)`, which ignores how the weights depend on `t`;
* the *one-step gradient*, the derivative at `t` of `s ↦ E (s, Φ (s, w t))`, which
  differentiates through a single step of the inner iteration started at `w t`. By the chain
  rule it equals `∂₁E + ∂₂E ∘ B`.

Their errors are `∂₂E ∘ (1 - A)⁻¹ ∘ B` and, since `(1 - A)⁻¹ - 1 = A ∘ (1 - A)⁻¹`,
`∂₂E ∘ A ∘ (1 - A)⁻¹ ∘ B`. As `‖A‖ ≤ q` and `‖(1 - A)⁻¹‖ ≤ 1 / (1 - q)`, they are at most
`‖∂₂E‖ ‖B‖ / (1 - q)` and `‖∂₂E‖ q ‖B‖ / (1 - q)`. Only derivatives at the single point
`(t, w t)` enter, and differentiability there is all that is assumed.

When `Φ (t, ·)` is a gradient step `v ↦ v - ξ ∇ g (t, ·) v` of a strongly convex smooth training
loss, `w t` is the minimizer of `g (t, ·)` and these are the bounds for DARTS' approximations of
the architecture gradient.

## Main results

* `TauCeti.norm_fderiv_comp_inl_sub_fderiv_comp_fixedPointMap_le`: the first-order gradient is
  within `‖∂₂E‖ ‖∂₁Φ‖ / (1 - q)` of the hypergradient.
* `TauCeti.norm_fderiv_comp_apply_fixedPointMap_sub_fderiv_comp_fixedPointMap_le`: the one-step
  gradient is within `‖∂₂E‖ q ‖∂₁Φ‖ / (1 - q)` of the hypergradient.

## References

* H. Liu, K. Simonyan, Y. Yang, *DARTS: Differentiable architecture search*, ICLR 2019,
  arXiv:1806.09055, §2.3, displays (5)–(7). The paper introduces both approximations and states
  no error bound.
* R. Grazzi, L. Franceschi, M. Pontil, S. Salzo, *On the iteration complexity of hypergradient
  computation*, ICML 2020, arXiv:2006.16218, Lemma 2.2, for the hypergradient formula and the
  bound `1 / (1 - q)` on the inverse.
-/

public section

open scoped NNReal
open ContinuousLinearMap

namespace TauCeti

variable {𝕜 P X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {q : ℝ≥0} {Φ : P × X → X} (hc : ∀ t, ContractingWith q fun x ↦ Φ (t, x))
  {E : P × X → Y} {t : P}

/-- **Error of the first-order gradient.** For a family of `q`-contractions differentiable at
the fixed point, the parameter derivative `∂₁E` of the outer objective, taken at the fixed point,
is within `‖∂₂E‖ ‖∂₁Φ‖ / (1 - q)` of the hypergradient, all partial derivatives being taken at
the fixed point. -/
theorem norm_fderiv_comp_inl_sub_fderiv_comp_fixedPointMap_le
    (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t))
    (hE : DifferentiableAt 𝕜 E (t, fixedPointMap Φ hc t)) :
    ‖fderiv 𝕜 E (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X -
        fderiv 𝕜 (fun x ↦ E (x, fixedPointMap Φ hc x)) t‖ ≤
      ‖spatialFDeriv (𝕜 := 𝕜) E (fixedPointMap Φ hc t) t‖ *
        ‖fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X‖ / (1 - q) := by
  rw [(hasFDerivAt_comp_fixedPointMap hc hΦ hE).fderiv, sub_add_cancel_left, norm_neg,
    ← fderiv_fixedPointMap hc hΦ, mul_div_assoc]
  exact (opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_fderiv_fixedPointMap_le hc hΦ) (norm_nonneg _))

/-- **Error of the one-step gradient.** For a family of `q`-contractions differentiable at the
fixed point `w t`, the derivative at `t` of `s ↦ E (s, Φ (s, w t))`, which differentiates through
one step of the fixed-point iteration started at `w t`, is within `‖∂₂E‖ q ‖∂₁Φ‖ / (1 - q)` of
the hypergradient, all partial derivatives being taken at the fixed point. -/
theorem norm_fderiv_comp_apply_fixedPointMap_sub_fderiv_comp_fixedPointMap_le
    (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t))
    (hE : DifferentiableAt 𝕜 E (t, fixedPointMap Φ hc t)) :
    ‖fderiv 𝕜 (fun x ↦ E (x, Φ (x, fixedPointMap Φ hc t))) t -
        fderiv 𝕜 (fun x ↦ E (x, fixedPointMap Φ hc x)) t‖ ≤
      ‖spatialFDeriv (𝕜 := 𝕜) E (fixedPointMap Φ hc t) t‖ * q *
        ‖fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X‖ / (1 - q) := by
  set w := fixedPointMap Φ hc t
  set A := spatialFDeriv (𝕜 := 𝕜) Φ w t
  set B := fderiv 𝕜 Φ (t, w) ∘L .inl 𝕜 P X
  set D := fderiv 𝕜 (fixedPointMap Φ hc) t
  have hDeq : D = (1 - A).inverse ∘L B := fderiv_fixedPointMap hc hΦ
  -- The one-step gradient is `∂₁E + ∂₂E ∘ B`, since `Φ (t, w) = w`.
  have hstep : HasFDerivAt (fun x ↦ E (x, Φ (x, w)))
      (fderiv 𝕜 E (t, w) ∘L .inl 𝕜 P X + spatialFDeriv (𝕜 := 𝕜) E w t ∘L B) t := by
    have hE' : HasFDerivAt E (fderiv 𝕜 E (t, w)) (t, Φ (t, w)) := by
      rw [apply_fixedPointMap Φ hc t]
      exact hE.hasFDerivAt
    rw [spatialFDeriv_def]
    exact HasFDerivAt.superposition (A := fun x v ↦ E (x, v)) hE'
      (hΦ.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t w))
  -- The derivative of the fixed point solves the linearized equation `D = B + A ∘ D`.
  have hD : B - D = -(A ∘L D) := by
    have hinv : (1 - A).IsInvertible := (hc t).isInvertible_one_sub_spatialFDeriv w
    have h : (1 - A) ∘L D = B := by
      rw [hDeq, ← comp_assoc, hinv.self_comp_inverse, id_comp]
    rw [← h, sub_comp, one_def, id_comp, sub_sub_cancel_left]
  have hA : ‖A‖ ≤ q := (hasFDerivAt_timeSlice hΦ).le_of_lipschitz (hc t).toLipschitzWith
  rw [hstep.fderiv, (hasFDerivAt_comp_fixedPointMap hc hΦ hE).fderiv,
    ← hDeq, add_sub_add_left_eq_sub, ← comp_sub, hD, comp_neg, norm_neg]
  calc ‖spatialFDeriv (𝕜 := 𝕜) E w t ∘L A ∘L D‖
      ≤ ‖spatialFDeriv (𝕜 := 𝕜) E w t‖ * (‖A‖ * ‖D‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖spatialFDeriv (𝕜 := 𝕜) E w t‖ * (q * (‖B‖ / (1 - q))) := by
        gcongr
        exact norm_fderiv_fixedPointMap_le hc hΦ
    _ = _ := by ring

end TauCeti
