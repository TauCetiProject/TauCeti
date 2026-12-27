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
The derivative and hypergradient formulas follow Grazzi, Franceschi, Pontil and Salzo,
[On the Iteration Complexity of Hypergradient Computation](https://arxiv.org/abs/2006.16218),
Lemma 2.2 and Theorem A.1, here without continuity of the derivative.

## Main results

* `TauCeti.hasFDerivAt_fixedPointMap`: the derivative of the fixed point is
  `(1 - ∂₂Φ)⁻¹ ∘ ∂₁Φ`.
* `TauCeti.fderiv_fixedPointMap_eq_add_comp`: this derivative solves `D = ∂₁Φ + ∂₂Φ ∘ D`.
* `TauCeti.norm_fderiv_fixedPointMap_le`: for a contraction of constant `q`, the norm of
  this derivative is at most `‖∂₁Φ‖ / (1 - q)`.
* `TauCeti.fderiv_fixedPointMap_of_contractingWith_zero`: for constant slices the derivative is
  `∂₁Φ`.
* `TauCeti.hasFDerivAt_fixedPointMap_inverse`: for an affine family `Φ (r, v) = r + T v`, the
  fixed point is `(1 - T)⁻¹ r` (`TauCeti.fixedPointMap_eq_inverse_apply`) and its derivative is
  the resolvent `(1 - T)⁻¹`.
* `TauCeti.hasFDerivAt_comp_fixedPointMap` gives the derivative of a possibly vector-valued
  outer objective `t ↦ E (t, fixedPointMap Φ hc t)` as `∂₁E + ∂₂E ∘ (1 - ∂₂Φ)⁻¹ ∘ ∂₁Φ`.
* `TauCeti.hasFDerivAt_comp_fixedPointMap_of_comp_eq` gives the adjoint form. For a scalar
  objective it suffices to solve one equation for a continuous linear functional on `X`.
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

variable {Φ : P × X → X} {t : P}

/-- For a contracting slice, the identity minus the spatial derivative is invertible
at every point. Where joint differentiability fails, the spatial derivative is zero. -/
theorem ContractingWith.isInvertible_one_sub_spatialFDeriv [HasSummableGeomSeries (X →L[𝕜] X)]
    (hc : ContractingWith q fun y ↦ Φ (t, y)) (x : X) :
    (1 - spatialFDeriv (𝕜 := 𝕜) Φ x t).IsInvertible := by
  by_cases hΦ : DifferentiableAt 𝕜 Φ (t, x)
  · rw [← fderiv_timeSlice hΦ]
    exact hc.isInvertible_one_sub_fderiv x
  · simp [spatialFDeriv_def, fderiv_zero_of_not_differentiableAt hΦ, one_def, isInvertible_id]

/-- For a contracting slice, the inverse of the identity minus the spatial derivative
has norm at most `1 / (1 - q)` at every point. -/
theorem ContractingWith.norm_inverse_one_sub_spatialFDeriv_le
    (hc : ContractingWith q fun y ↦ Φ (t, y)) (x : X) :
    ‖(1 - spatialFDeriv (𝕜 := 𝕜) Φ x t).inverse‖ ≤ (1 - (q : ℝ))⁻¹ :=
  norm_inverse_one_sub_le (hc.toLipschitzWith.norm_spatialFDeriv_le x) hc.1

namespace TauCeti

variable [CompleteSpace X] (hc : ∀ t, ContractingWith q fun x ↦ Φ (t, x))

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
  have hinv : (1 - A).IsInvertible := (hc t).isInvertible_one_sub_spatialFDeriv w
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

/-- The derivative of the fixed point solves the linearized fixed-point equation
`D = ∂₁Φ + ∂₂Φ ∘ D`, with both partial derivatives at the fixed point. -/
theorem fderiv_fixedPointMap_eq_add_comp
    (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t)) :
    fderiv 𝕜 (fixedPointMap Φ hc) t =
      fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X +
        spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc t) t ∘L fderiv 𝕜 (fixedPointMap Φ hc) t := by
  have h := HasFDerivAt.superposition (A := fun s x ↦ Φ (s, x)) hΦ.hasFDerivAt
    (differentiableAt_fixedPointMap hc hΦ).hasFDerivAt
  simp only [apply_fixedPointMap] at h
  rw [spatialFDeriv_def]
  exact h.fderiv

/-- The sensitivity of the fixed point is bounded by the norm of the parameter derivative
of the family times the amplification factor `1 / (1 - q)`. -/
theorem norm_fderiv_fixedPointMap_le (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t)) :
    ‖fderiv 𝕜 (fixedPointMap Φ hc) t‖ ≤
      ‖fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X‖ / (1 - (q : ℝ)) := by
  rw [fderiv_fixedPointMap hc hΦ, div_eq_inv_mul]
  exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
    ((hc t).norm_inverse_one_sub_spatialFDeriv_le (fixedPointMap Φ hc t)) (norm_nonneg _))

/-- If the slices are constant (contracting with constant `0`), the derivative of the fixed point
is the parameter derivative of the family. No differentiability is assumed: the family is the
fixed point composed with the first projection, so if it is not differentiable at the solution,
neither is the fixed point, and both sides vanish. -/
theorem fderiv_fixedPointMap_of_contractingWith_zero (hc : ∀ t, ContractingWith 0 fun x ↦ Φ (t, x))
    (t : P) :
    fderiv 𝕜 (fixedPointMap Φ hc) t = fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X := by
  by_cases hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t)
  swap
  · have hw : ¬DifferentiableAt 𝕜 (fixedPointMap Φ hc) t := fun hw ↦ hΦ <|
      (hw.comp _ differentiableAt_fst).congr_of_eventuallyEq <| .of_forall fun p ↦
        (fixedPointMap_eq_apply_of_contractingWith_zero hc p.1 p.2).symm
    rw [fderiv_zero_of_not_differentiableAt hw, fderiv_zero_of_not_differentiableAt hΦ, zero_comp]
  have h0 : spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc t) t = 0 := by
    simpa using (hasFDerivAt_timeSlice hΦ).le_of_lipschitz (hc t).toLipschitzWith
  rw [fderiv_fixedPointMap hc hΦ, h0, sub_zero, one_def, inverse_id, id_comp]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {E : P × X → Y}

/-- **Fixed-point hypergradient.** The derivative of the outer objective along the inner
solution is its parameter derivative plus its weight derivative applied to the sensitivity
of the fixed point. All partial derivatives are evaluated at the solution. -/
theorem hasFDerivAt_comp_fixedPointMap (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t))
    (hE : DifferentiableAt 𝕜 E (t, fixedPointMap Φ hc t)) :
    HasFDerivAt (fun x ↦ E (x, fixedPointMap Φ hc x))
      (fderiv 𝕜 E (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X +
        spatialFDeriv (𝕜 := 𝕜) E (fixedPointMap Φ hc t) t ∘L
          ((1 - spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc t) t).inverse ∘L
            (fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X))) t := by
  rw [spatialFDeriv_def E]
  exact HasFDerivAt.superposition (A := fun x w ↦ E (x, w)) hE.hasFDerivAt
    (hasFDerivAt_fixedPointMap hc hΦ)

/-- **Adjoint form of the fixed-point hypergradient.** Any solution `v` of the equation
`v ∘ (1 - ∂₂Φ) = ∂₂E` yields the hypergradient as `∂₁E + v ∘ ∂₁Φ`. -/
theorem hasFDerivAt_comp_fixedPointMap_of_comp_eq
    (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t))
    (hE : DifferentiableAt 𝕜 E (t, fixedPointMap Φ hc t)) {v : X →L[𝕜] Y}
    (hv : v ∘L (1 - spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc t) t) =
      spatialFDeriv (𝕜 := 𝕜) E (fixedPointMap Φ hc t) t) :
    HasFDerivAt (fun x ↦ E (x, fixedPointMap Φ hc x))
      (fderiv 𝕜 E (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X +
        v ∘L (fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X)) t := by
  refine (hasFDerivAt_comp_fixedPointMap hc hΦ hE).congr_fderiv ?_
  obtain ⟨e, he⟩ := (hc t).isInvertible_one_sub_spatialFDeriv (𝕜 := 𝕜) (fixedPointMap Φ hc t)
  rw [← he] at hv
  rw [← he, inverse_equiv, ← comp_assoc, ← (e.eq_comp_toContinuousLinearMap_symm _ _).mpr hv]

end TauCeti

namespace TauCeti

/-! ### Affine families -/

section Affine

variable {T : X →L[𝕜] X} {Φ : X × X → X}

/-- The joint derivative of the affine family `Φ (r, v) = r + T v`. -/
theorem hasFDerivAt_of_apply_eq_add (hΦ : ∀ r v, Φ (r, v) = r + T v) (p : X × X) :
    HasFDerivAt Φ ((ContinuousLinearMap.id 𝕜 X).coprod T) p := by
  have h : Φ = (ContinuousLinearMap.id 𝕜 X).coprod T := funext fun ⟨r, v⟩ ↦ by simp [hΦ]
  subst h
  exact ((ContinuousLinearMap.id 𝕜 X).coprod T).hasFDerivAt

/-- The derivative of the affine family `Φ (r, v) = r + T v` in the weights is `T`. -/
theorem spatialFDeriv_of_apply_eq_add (hΦ : ∀ r v, Φ (r, v) = r + T v) (r v : X) :
    spatialFDeriv (𝕜 := 𝕜) Φ v r = T := by
  rw [spatialFDeriv_def, (hasFDerivAt_of_apply_eq_add hΦ (r, v)).fderiv, coprod_comp_inr]

/-- The derivative of the affine family `Φ (r, v) = r + T v` in the parameter is the identity. -/
theorem fderiv_comp_inl_of_apply_eq_add (hΦ : ∀ r v, Φ (r, v) = r + T v) (r v : X) :
    fderiv 𝕜 Φ (r, v) ∘L inl 𝕜 X X = .id 𝕜 X := by
  rw [(hasFDerivAt_of_apply_eq_add hΦ (r, v)).fderiv, coprod_comp_inl]

/-- If `‖T‖₊ < 1`, the slices of `Φ (r, v) = r + T v` are contractions with constant `‖T‖₊`. -/
theorem contractingWith_of_apply_eq_add (hΦ : ∀ r v, Φ (r, v) = r + T v) (hT : ‖T‖₊ < 1)
    (r : X) : ContractingWith ‖T‖₊ fun v ↦ Φ (r, v) :=
  ⟨hT, LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [hΦ] using T.dist_le_opNorm x y⟩

/-- If one slice of `Φ (r, v) = r + T v` is a contraction, then `1 - T` is invertible. -/
theorem isInvertible_one_sub_of_apply_eq_add [HasSummableGeomSeries (X →L[𝕜] X)]
    (hΦ : ∀ r v, Φ (r, v) = r + T v) {q : ℝ≥0} {r₀ : X}
    (hc : ContractingWith q fun v ↦ Φ (r₀, v)) : (1 - T).IsInvertible := by
  simpa only [spatialFDeriv_of_apply_eq_add hΦ r₀ 0] using
    hc.isInvertible_one_sub_spatialFDeriv (𝕜 := 𝕜) (0 : X)

variable [CompleteSpace X] {q : ℝ≥0} (hΦ : ∀ r v, Φ (r, v) = r + T v)
  (hc : ∀ r, ContractingWith q fun v ↦ Φ (r, v))
include hΦ hc

/-- The fixed point of the affine family `Φ (r, v) = r + T v` solves `(1 - T) w = r`. -/
theorem one_sub_apply_fixedPointMap (r : X) : (1 - T) (fixedPointMap Φ hc r) = r := by
  have h := apply_fixedPointMap Φ hc r
  rw [hΦ] at h
  rw [sub_apply, one_apply_eq_self, sub_eq_iff_eq_add]
  exact h.symm

/-- The fixed point of the affine family `Φ (r, v) = r + T v` is `(1 - T)⁻¹ r`. -/
theorem fixedPointMap_eq_inverse_apply (r : X) :
    fixedPointMap Φ hc r = (1 - T).inverse r := by
  rw [← (isInvertible_one_sub_of_apply_eq_add hΦ (hc r)).inverse_apply_self
    (fixedPointMap Φ hc r), one_sub_apply_fixedPointMap hΦ hc]

/-- **The derivative of an affine fixed point is the resolvent.** For the affine family
`Φ (r, v) = r + T v`, the formula `(1 - ∂₂Φ)⁻¹ ∘ ∂₁Φ` of `TauCeti.hasFDerivAt_fixedPointMap`
evaluates to `(1 - T)⁻¹`. -/
theorem hasFDerivAt_fixedPointMap_inverse (r : X) :
    HasFDerivAt (fixedPointMap Φ hc) (1 - T).inverse r := by
  have h := hasFDerivAt_fixedPointMap (𝕜 := 𝕜) hc
    (hasFDerivAt_of_apply_eq_add hΦ (r, fixedPointMap Φ hc r)).differentiableAt
  rwa [spatialFDeriv_of_apply_eq_add hΦ, fderiv_comp_inl_of_apply_eq_add hΦ, comp_id] at h

end Affine

end TauCeti
