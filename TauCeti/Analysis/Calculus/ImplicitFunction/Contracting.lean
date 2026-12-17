/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Analysis.Normed.Operator.Spectrum
public import TauCeti.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Differentiating the fixed point of a family of contractions

Let `Φ : P × X → X` have uniformly contracting slices on a complete normed space `X`.
`TauCeti.fixedPointMap Φ hc` maps each parameter to the fixed point of its slice.
The derivative formula needs only joint differentiability at the point in question.
For smooth local continuation see `TauCeti.Analysis.Calculus.ImplicitFunction.FixedPoint`.

The affine approximation to the fixed point has a residual of smaller order than the
parameter increment. Mathlib's a posteriori estimate
`ContractingWith.dist_fixedPoint_le` then controls the error by this residual.
The formula is that of Grazzi, Franceschi, Pontil and Salzo,
[On the Iteration Complexity of Hypergradient Computation](https://arxiv.org/abs/2006.16218),
Lemma 2.2 and Theorem A.1, here without continuity of the derivative.

## Main results

* `TauCeti.hasFDerivAt_fixedPointMap`: the derivative of the fixed point is
  `(1 - ∂₂Φ)⁻¹ ∘ ∂₁Φ`.
* `TauCeti.norm_fderiv_fixedPointMap_le`: for a contraction of constant `q`, the norm of
  this derivative is at most `‖∂₁Φ‖ / (1 - q)`.
-/

public section

open scoped NNReal
open ContinuousLinearMap

variable {𝕜 P X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {q : ℝ≥0}

/-- The linearization of the residual `x ↦ x - f x` of a contraction is invertible wherever
`f` is differentiable. At other points `fderiv` is zero, so the operator below is the identity. -/
theorem ContractingWith.isInvertible_one_sub_fderiv [HasSummableGeomSeries (X →L[𝕜] X)]
    {f : X → X} (hf : ContractingWith q f) (x : X) : (1 - fderiv 𝕜 f x).IsInvertible :=
  isInvertible_iff_isUnit.mpr <| IsUnit.one_sub_of_norm_lt_one <|
    (norm_fderiv_le_of_lipschitz 𝕜 hf.toLipschitzWith).trans_lt hf.1

namespace TauCeti

variable [CompleteSpace X] {Φ : P × X → X} (hc : ∀ t, ContractingWith q fun x ↦ Φ (t, x))
  {t : P}

/-- At the fixed point, the identity minus the spatial derivative is invertible. -/
theorem isInvertible_one_sub_spatialFDeriv_fixedPointMap
    (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t)) :
    (1 - spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc t) t).IsInvertible := by
  rw [← fderiv_timeSlice hΦ]
  exact (hc t).isInvertible_one_sub_fderiv _

/-- At the fixed point, the inverse of the identity minus the spatial derivative has
norm at most `1 / (1 - q)`. -/
theorem norm_inverse_one_sub_spatialFDeriv_le
    (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t)) :
    ‖(1 - spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc t) t).inverse‖ ≤ (1 - (q : ℝ))⁻¹ :=
  norm_inverse_one_sub_le ((hasFDerivAt_timeSlice hΦ).le_of_lipschitz
    (hc t).toLipschitzWith) (hc t).1

-- The residual argument follows the proof of `hasFDerivAt_fixedPointMap` in
-- https://github.com/TauCetiProject/TauCeti/commit/a8a60292ca3cd94ea854d307f3757bb1cc5c6c3d
/-- **Derivative of a parametrized fixed point.** If the slices are uniformly contracting
and `Φ` is differentiable at the fixed point, then the fixed point depends differentiably
on the parameter. Its derivative solves `D = ∂₁Φ + ∂₂Φ ∘ D`. -/
theorem hasFDerivAt_fixedPointMap (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t)) :
    HasFDerivAt (fixedPointMap Φ hc)
      ((1 - spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc t) t).inverse ∘L
        (fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X)) t := by
  let w := fixedPointMap Φ hc t
  let A := spatialFDeriv (𝕜 := 𝕜) Φ w t
  let B := fderiv 𝕜 Φ (t, w) ∘L .inl 𝕜 P X
  let D := (1 - A).inverse ∘L B
  have hinv : (1 - A).IsInvertible := isInvertible_one_sub_spatialFDeriv_fixedPointMap hc hΦ
  have hD : B + A ∘L D = D := by
    have h : (1 - A) ∘L D = B := by
      rw [← comp_assoc, hinv.self_comp_inverse, id_comp]
    rw [sub_comp, one_def, id_comp] at h
    exact (sub_eq_iff_eq_add.mp h).symm
  -- One step from the affine predictor has the same value and derivative at the base point.
  let u : P → X := fun s ↦ w + D (s - t)
  have hu : HasFDerivAt u D t := by
    simpa only [u, Function.comp_apply, comp_id] using
      (D.hasFDerivAt.comp t (hasFDerivAt_sub_const t)).const_add w
  have hut : u t = w := by simp [u]
  have hstep : HasFDerivAt (fun s ↦ Φ (s, u s)) D t := by
    have h : HasFDerivAt Φ (fderiv 𝕜 Φ (t, w)) (t, u t) := hut.symm ▸ hΦ.hasFDerivAt
    refine (HasFDerivAt.superposition (A := fun s x ↦ Φ (s, x)) h hu).congr_fderiv ?_
    simpa only [A, spatialFDeriv_def] using hD
  -- The contraction estimate transfers the small remainder of this step to the fixed point.
  refine .of_isLittleO (Asymptotics.IsBigO.trans_isLittleO ?_ hstep.isLittleO)
  refine .of_bound (1 - (q : ℝ))⁻¹ (Filter.Eventually.of_forall fun s ↦ ?_)
  have h := (hc s).dist_fixedPoint_le (u s)
  rw [dist_comm, dist_comm (u s)] at h
  simp only [dist_eq_norm, div_eq_inv_mul] at h
  simp only [hut, w, apply_fixedPointMap Φ hc t, ← sub_add_eq_sub_sub,
    fixedPointMap_apply Φ hc s]
  exact h

/-- The fixed point depends differentiably on the parameter wherever the family is
jointly differentiable at the fixed point. -/
theorem differentiableAt_fixedPointMap (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t)) :
    DifferentiableAt 𝕜 (fixedPointMap Φ hc) t :=
  (hasFDerivAt_fixedPointMap hc hΦ).differentiableAt

/-- The derivative of the fixed point is the inverse of the linearized residual
composed with the parameter derivative of the family. -/
theorem fderiv_fixedPointMap (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t)) :
    fderiv 𝕜 (fixedPointMap Φ hc) t =
      (1 - spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc t) t).inverse ∘L
        (fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X) :=
  (hasFDerivAt_fixedPointMap hc hΦ).fderiv

/-- The sensitivity of the fixed point is bounded by the norm of the parameter derivative
of the family times the amplification factor `1 / (1 - q)`. -/
theorem norm_fderiv_fixedPointMap_le (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t)) :
    ‖fderiv 𝕜 (fixedPointMap Φ hc) t‖ ≤
      ‖fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X‖ / (1 - (q : ℝ)) := by
  rw [fderiv_fixedPointMap hc hΦ, div_eq_inv_mul]
  exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
    (norm_inverse_one_sub_spatialFDeriv_le hc hΦ) (norm_nonneg _))

end TauCeti
