/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Directional derivative estimates for scalar multiplication

Multiplying a map by a scalar function separates its derivative into a principal part and an
error involving the derivative of the scalar function. For a real scalar function, the estimate
below bounds the sum of the squared derivative norms in two arbitrary directions, as used in
cutoff energy estimates. It requires differentiability only at the point where the estimate is
evaluated.

A product `c • f` of two factors that vanish at a point and are Lipschitz near it, in the sense
of the difference estimate satisfied by strictly differentiable maps, is strictly differentiable
there with derivative zero. Neither factor needs to be differentiable: this applies, for
instance, to a norm, which is Lipschitz but need not be differentiable. As in Mathlib's Leibniz
rule `fderiv_smul`, the scalar factor may take values in a normed ring acting on the codomain,
not only in the base field.

At a zero of a differentiable scalar factor, continuity of the vector factor suffices for
Fréchet differentiability of their product, including scalars in a normed algebra; symmetrically,
at a zero of a differentiable vector factor, continuity of the scalar factor suffices. Applied
coordinatewise, multiplying each coordinate of a finite product by a factor continuous at the
origin has there the derivative multiplying the coordinates by the values of the factors.

The dilation `x ↦ a • x` has derivative `a • id` at every point, hence derivative norm
`‖a‖ ‖id‖` and Jacobian determinant `a ^ n`, where `n` is the dimension.

## Main results

* `HasFDerivWithinAt.smul_of_eq_zero` and `HasFDerivAt.smul_of_eq_zero`: the scalar-multiplication
  rule at a zero of the scalar factor, with only continuity of the vector factor.
* `HasFDerivWithinAt.smul_of_eq_zero_right` and `HasFDerivAt.smul_of_eq_zero_right`: the
  scalar-multiplication rule at a zero of the vector factor, with only continuity of the scalar
  factor.
* `TauCeti.hasFDerivAt_pi_smul_apply`, `TauCeti.det_piMap_lsmul_ne_zero`: multiplying the
  coordinates of a finite product by factors continuous at the origin has, there, the derivative
  multiplying them by the values of the factors, invertible when these are nonzero.
* `TauCeti.fderiv_smul_apply`: the Leibniz rule for the derivative of a scalar multiple, applied to
  a direction.
* `TauCeti.norm_fderiv_fun_smul_le`: the Leibniz estimate for the norm of the derivative of a
  scalar multiple.
* `TauCeti.cutoff_sq_mul_norm_fderiv_sq_le`: the two-direction cutoff derivative estimate.
* `TauCeti.trace_fderiv_smul` and `TauCeti.trace_fderiv_smul_const`: the Leibniz rule
  `div (χ φ) = χ div φ + Dχ φ` for the divergence `tr (D ·)` of a vector field multiplied by a
  scalar function.
* `TauCeti.hasStrictFDerivAt_smul_of_isBigO_sub`: a product of two Lipschitz factors vanishing
  at a point is strictly differentiable there, with derivative zero.
* `TauCeti.fderiv_const_smul_id`, `TauCeti.norm_fderiv_const_smul_id`,
  `TauCeti.det_fderiv_const_smul_id`: the derivative of a dilation, its norm and its determinant.
-/

public section

namespace TauCeti

section Leibniz

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {𝕜' : Type*} [NormedRing 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [Module 𝕜' F] [IsBoundedSMul 𝕜' F] [IsScalarTower 𝕜 𝕜' F]

/-- At a zero of a differentiable scalar factor, the vector factor need only be continuous
within the parameter set to differentiate their scalar multiple. Scalars may take values in a
normed algebra over the base field. -/
theorem _root_.HasFDerivWithinAt.smul_of_eq_zero {c : E → 𝕜'} {c' : E →L[𝕜] 𝕜'} {f : E → F}
    {s : Set E} {x : E} (hc : HasFDerivWithinAt c c' s x)
    (hf : ContinuousWithinAt f s x) (hc0 : c x = 0) :
    HasFDerivWithinAt (fun y ↦ c y • f y) (c'.smulRight (f x)) s x := by
  have hd := HasFDerivWithinAt.clm_apply_of_eq_zero
    (ContinuousAt.comp_continuousWithinAt
      (ContinuousLinearMap.lsmul 𝕜 𝕜' (E := F)).flip.continuous.continuousAt hf)
    hc hc0
  simpa only [Function.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply] using
    hd.congr_fderiv (f' := c'.smulRight (f x)) (by ext v; simp)

/-- At a zero of a differentiable scalar factor, the vector factor need only be continuous
to differentiate their scalar multiple. Scalars may take values in a normed algebra over the
base field. -/
theorem _root_.HasFDerivAt.smul_of_eq_zero {c : E → 𝕜'} {c' : E →L[𝕜] 𝕜'} {f : E → F}
    {x : E} (hc : HasFDerivAt c c' x) (hf : ContinuousAt f x) (hc0 : c x = 0) :
    HasFDerivAt (fun y ↦ c y • f y) (c'.smulRight (f x)) x := by
  rw [← hasFDerivWithinAt_univ]
  exact hc.hasFDerivWithinAt.smul_of_eq_zero hf.continuousWithinAt hc0

/-- At a zero of a vector factor differentiable within the parameter set, the scalar factor need
only be continuous within that set to differentiate their scalar multiple: the derivative is that of
the vector factor, multiplied by the value of the scalar factor. Scalars may take values in a normed
algebra over the base field. -/
theorem _root_.HasFDerivWithinAt.smul_of_eq_zero_right {c : E → 𝕜'} {f : E → F}
    {f' : E →L[𝕜] F} {s : Set E} {x : E} (hc : ContinuousWithinAt c s x)
    (hf : HasFDerivWithinAt f f' s x) (hf0 : f x = 0) :
    HasFDerivWithinAt (fun y ↦ c y • f y) ((ContinuousLinearMap.lsmul 𝕜 𝕜' (c x)).comp f') s x := by
  simpa only [Function.comp_apply, ContinuousLinearMap.lsmul_apply] using
    HasFDerivWithinAt.clm_apply_of_eq_zero
      ((ContinuousLinearMap.lsmul 𝕜 𝕜' (E := F)).continuous.continuousAt.comp_continuousWithinAt
        hc) hf hf0

/-- At a zero of a differentiable vector factor, the scalar factor need only be continuous to
differentiate their scalar multiple: the derivative is that of the vector factor, multiplied by the
value of the scalar factor. Scalars may take values in a normed algebra over the base field. -/
theorem _root_.HasFDerivAt.smul_of_eq_zero_right {c : E → 𝕜'} {f : E → F} {f' : E →L[𝕜] F}
    {x : E} (hc : ContinuousAt c x) (hf : HasFDerivAt f f' x) (hf0 : f x = 0) :
    HasFDerivAt (fun y ↦ c y • f y) ((ContinuousLinearMap.lsmul 𝕜 𝕜' (c x)).comp f') x := by
  rw [← hasFDerivWithinAt_univ] at hf ⊢
  exact hf.smul_of_eq_zero_right hc.continuousWithinAt hf0

/-- **The Leibniz rule for the directional derivative of a scalar multiple.** The derivative of
`c • f` at `x` in the direction `e` is `c x` times that of `f`, plus that of `c` times `f x`. -/
theorem fderiv_smul_apply {c : E → 𝕜'} {f : E → F} {x : E} (hc : DifferentiableAt 𝕜 c x)
    (hf : DifferentiableAt 𝕜 f x) (e : E) :
    fderiv 𝕜 (c • f) x e = c x • fderiv 𝕜 f x e + fderiv 𝕜 c x e • f x := by
  simp [fderiv_smul hc hf]

/-- **The Leibniz estimate.** The derivative of a scalar multiple `c • f` at `x` is bounded by
`‖c x‖ ‖Df(x)‖ + ‖Dc(x)‖ ‖f x‖`. -/
theorem norm_fderiv_fun_smul_le {c : E → 𝕜} {f : E → F} {x : E}
    (hc : DifferentiableAt 𝕜 c x) (hf : DifferentiableAt 𝕜 f x) :
    ‖fderiv 𝕜 (fun y => c y • f y) x‖ ≤ ‖c x‖ * ‖fderiv 𝕜 f x‖ + ‖fderiv 𝕜 c x‖ * ‖f x‖ := by
  rw [fderiv_fun_smul hc hf]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]

end Leibniz

section CoordinatewiseScaling

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {𝕜' : Type*} [NormedRing 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {κ : Type*} [Finite κ] {F : κ → Type*} [∀ k, NormedAddCommGroup (F k)]
  [∀ k, NormedSpace 𝕜 (F k)] [∀ k, Module 𝕜' (F k)] [∀ k, IsBoundedSMul 𝕜' (F k)]
  [∀ k, IsScalarTower 𝕜 𝕜' (F k)]

/-- **Coordinatewise scaling by continuous factors.** Multiplying the `k`-th coordinate of a finite
product by a scalar factor `g k`, merely continuous at the origin, has at the origin the derivative
that multiplies the `k`-th coordinate by `g k 0`. -/
theorem hasFDerivAt_pi_smul_apply {g : κ → (∀ k, F k) → 𝕜'} (hg : ∀ k, ContinuousAt (g k) 0) :
    HasFDerivAt (fun y k ↦ g k y • y k)
      (ContinuousLinearMap.piMap fun k ↦ ContinuousLinearMap.lsmul 𝕜 𝕜' (g k 0)) 0 := by
  have := Fintype.ofFinite κ
  refine hasFDerivAt_pi'' fun k ↦ ?_
  rw [ContinuousLinearMap.piMap, ContinuousLinearMap.proj_pi]
  exact (hasFDerivAt_apply k 0).smul_of_eq_zero_right (hg k) rfl

/-- Multiplying each coordinate of a finite product of finite-dimensional spaces by a nonzero
scalar is a linear map of nonzero determinant. -/
theorem det_piMap_lsmul_ne_zero [∀ k, FiniteDimensional 𝕜 (F k)]
    [IsCancelMulZero 𝕜'] [∀ k, Module.IsTorsionFree 𝕜' (F k)] {a : κ → 𝕜'} (ha : ∀ k, a k ≠ 0) :
    (ContinuousLinearMap.piMap fun k ↦ ContinuousLinearMap.lsmul 𝕜 𝕜' (a k) :
      (∀ k, F k) →L[𝕜] ∀ k, F k).det ≠ 0 := by
  -- The map multiplies the coordinates by nonzero scalars, so it is injective.
  refine ((LinearMap.isUnit_iff_isUnit_det _).1 ((LinearMap.isUnit_iff_ker_eq_bot _).2
    (LinearMap.ker_eq_bot.2 ?_))).ne_zero
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_piMap']
  exact Function.Injective.piMap fun k ↦ smul_right_injective _ (ha k)

end CoordinatewiseScaling

section Dilation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The derivative of the dilation `x ↦ a • x` is `a • id` at every point. -/
theorem fderiv_const_smul_id (a : 𝕜) (x : E) :
    fderiv 𝕜 (fun x : E => a • x) x = a • ContinuousLinearMap.id 𝕜 E := by
  simp only [fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id]

/-- The derivative of the dilation `x ↦ a • x` has norm `‖a‖ ‖id‖` at every point. -/
theorem norm_fderiv_const_smul_id (a : 𝕜) (x : E) :
    ‖fderiv 𝕜 (fun x : E => a • x) x‖ = ‖a‖ * ‖ContinuousLinearMap.id 𝕜 E‖ := by
  rw [fderiv_const_smul_id, norm_smul]

/-- The Jacobian determinant of the dilation `x ↦ a • x` is `a ^ n` at every point, where `n` is
the dimension. -/
theorem det_fderiv_const_smul_id (a : 𝕜) (x : E) :
    (fderiv 𝕜 (fun x : E => a • x) x).det = a ^ Module.finrank 𝕜 E := by
  simp [fderiv_const_smul_id, ContinuousLinearMap.det, LinearMap.det_smul]

end Dilation

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The squared derivative energy in two directions, weighted by a real scalar function, is
bounded by the energy of the scalar multiple and the scalar derivative error. No compact support
or normalization of the directions is needed. -/
theorem cutoff_sq_mul_norm_fderiv_sq_le {u : E → V} {χ : E → ℝ} {z : E}
    (hu : DifferentiableAt ℝ u z) (hχ : DifferentiableAt ℝ χ z) (e₁ e₂ : E) :
    χ z ^ 2 * (‖fderiv ℝ u z e₁‖ ^ 2 + ‖fderiv ℝ u z e₂‖ ^ 2) ≤
      2 * (‖fderiv ℝ (χ • u) z e₁‖ ^ 2 + ‖fderiv ℝ (χ • u) z e₂‖ ^ 2) +
      2 * (fderiv ℝ χ z e₁ ^ 2 + fderiv ℝ χ z e₂ ^ 2) * ‖u z‖ ^ 2 := by
  have hdir (e : E) :
      χ z ^ 2 * ‖fderiv ℝ u z e‖ ^ 2 ≤
        2 * ‖fderiv ℝ (χ • u) z e‖ ^ 2 + 2 * fderiv ℝ χ z e ^ 2 * ‖u z‖ ^ 2 := by
    have heq : χ z • fderiv ℝ u z e =
        fderiv ℝ (χ • u) z e - fderiv ℝ χ z e • u z := by
      rw [fderiv_smul_apply hχ hu, add_sub_cancel_right]
    have hnorm := norm_sub_le (fderiv ℝ (χ • u) z e) (fderiv ℝ χ z e • u z)
    rw [← heq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    have hsq := mul_self_le_mul_self (by positivity) hnorm
    nlinarith only [hsq, sq_abs (χ z), sq_abs (fderiv ℝ χ z e),
      add_sq_le (a := ‖fderiv ℝ (χ • u) z e‖) (b := |fderiv ℝ χ z e| * ‖u z‖)]
  nlinarith only [hdir e₁, hdir e₂]

section Divergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Leibniz rule for the divergence**: `div (χ φ) = χ div φ + Dχ φ`, where the divergence of a
vector field is the trace of its Fréchet derivative. -/
theorem trace_fderiv_smul {χ : E → ℝ} {φ : E → E} {x : E} (hχ : DifferentiableAt ℝ χ x)
    (hφ : DifferentiableAt ℝ φ x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y => χ y • φ y) x : E →ₗ[ℝ] E) =
      χ x * LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) + fderiv ℝ χ x (φ x) := by
  simp [fderiv_fun_smul hχ hφ, LinearMap.trace_smulRight]

/-- **Divergence of a scalar function times a constant vector**: `div (χ v) = Dχ v`. -/
theorem trace_fderiv_smul_const {χ : E → ℝ} {x : E} (hχ : DifferentiableAt ℝ χ x) (v : E) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y => χ y • v) x : E →ₗ[ℝ] E) = fderiv ℝ χ x v := by
  simpa using trace_fderiv_smul hχ (differentiableAt_const v)

end Divergence

section Strict

open Asymptotics Filter Topology

/-- The difference estimate `u y - u y' = O(y - y')` near `(x, x)` of a strictly differentiable
map gives continuity at `x`: fixing `y' = x` leaves `dist (u y) (u x) = O(dist y x)`. -/
private theorem continuousAt_of_isBigO_sub_sub {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {u : X → Y} {x : X}
    (hu : (fun p : X × X ↦ u p.1 - u p.2) =O[𝓝 (x, x)] fun p ↦ p.1 - p.2) :
    ContinuousAt u x :=
  continuousAt_of_isBigO_dist <| by
    simpa only [dist_eq_norm_sub, Function.comp_apply, id] using
      (hu.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)).norm_norm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {R : Type*} [NormedRing R]
  [Module R F] [IsBoundedSMul R F]

/-- A product `c • f` of two factors that vanish at `x` and satisfy the difference estimate of a
strictly differentiable map near `x` is strictly differentiable at `x`, with derivative zero.
Neither factor needs to be differentiable, and the scalar factor `c` may take values in any normed
ring acting boundedly on the codomain of `f`. -/
theorem hasStrictFDerivAt_smul_of_isBigO_sub {c : E → R} {f : E → F} {x : E}
    (hc : (fun p : E × E ↦ c p.1 - c p.2) =O[𝓝 (x, x)] fun p ↦ p.1 - p.2)
    (hf : (fun p : E × E ↦ f p.1 - f p.2) =O[𝓝 (x, x)] fun p ↦ p.1 - p.2)
    (hcx : c x = 0) (hfx : f x = 0) :
    HasStrictFDerivAt (fun y ↦ c y • f y) (0 : E →L[𝕜] F) x := by
  rw [hasStrictFDerivAt_iff_isLittleO]
  -- Split `c y • f y - c y' • f y'` into `c y • (f y - f y') + (c y - c y') • f y'`; in each
  -- term one factor tends to zero and the other is controlled by `y - y'`.
  have h₁ : (fun p : E × E ↦ c p.1 • (f p.1 - f p.2)) =o[𝓝 (x, x)] fun p ↦ p.1 - p.2 := by
    have hc₁ : Tendsto (fun p : E × E ↦ c p.1) (𝓝 (x, x)) (𝓝 0) := by
      have h := (continuousAt_of_isBigO_sub_sub hc).tendsto.comp (continuous_fst.tendsto (x, x))
      rwa [hcx] at h
    simpa using ((isLittleO_one_iff 𝕜).2 hc₁).smul_isBigO hf
  have h₂ : (fun p : E × E ↦ (c p.1 - c p.2) • f p.2) =o[𝓝 (x, x)] fun p ↦ p.1 - p.2 := by
    have hf₂ : Tendsto (fun p : E × E ↦ f p.2) (𝓝 (x, x)) (𝓝 0) := by
      have h := (continuousAt_of_isBigO_sub_sub hf).tendsto.comp (continuous_snd.tendsto (x, x))
      rwa [hfx] at h
    have h := hc.norm_right.smul_isLittleO ((isLittleO_one_iff ℝ).2 hf₂)
    simp only [smul_eq_mul, mul_one] at h
    exact h.of_norm_right
  refine (h₁.add h₂).congr_left fun p ↦ ?_
  simp only [smul_sub, sub_smul, zero_apply, sub_zero]
  abel

end Strict

end TauCeti

end
