/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Convex.Differentiability
public import TauCeti.Analysis.Convex.Strong
public import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.Positive.Trace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Hessians and convexity

Let `f : E → EReal` be convex (convex real epigraph, never `⊥`) on a real inner product space,
with real representative `F x = (f x).toReal` and `D` the interior of the effective domain
`{x | f x ≠ ⊤}`. At a point of `D` near which `F` is differentiable, the gradient `∇ F` is a
subgradient of `f`, so it is a monotone map. This file records what monotonicity says about the
derivative `H` of `∇ F` at a point where it exists, the Hessian of `F` represented as an
endomorphism of `E`.

`H` is a positive operator: it is symmetric by Schwarz's theorem, and `⟪H v, v⟫ ≥ 0` because
`t ↦ ⟪∇ F (x + t • v), v⟫` is nondecreasing. In particular `det H ≥ 0`.

Conversely, a real function on a convex set whose gradient has a derivative `H x` with
`m * ‖v‖ ^ 2 ≤ ⟪H x v, v⟫` at every point is `m`-strongly convex: along each segment it has second
derivative at least `m` times the squared length
(`Convex.strongConvexOn_of_hasFDerivWithinAt`, through the Riesz isomorphism). The set need not
be open, so this applies to a convex sublevel set on which the Hessian is bounded below, as in the
global convergence theory of quasi-Newton methods; `m = 0` gives convexity. On an open convex set
the positivity criterion and `ConvexOn.isPositive_of_hasFDerivAt_gradient` are converses.

## Main statements

* `TauCeti.isPositive_of_hasFDerivAt_gradient` and
  `ConvexOn.isPositive_of_hasFDerivAt_gradient` — the Hessian of a convex function, extended-real
  or real-valued, is a positive operator;
* `ConvexOn.isPositive_hessianOperator` — the same for `hessianOperator` at a point near which
  the function is differentiable;
* `StrongConvexOn.isInvertible_hessianOperator` — a positive strong convexity modulus
  gives an invertible Hessian at interior points of twice differentiability;
* `Convex.strongConvexOn_of_hasFDerivAt_gradient` — a function whose Hessian is bounded below by
  `m` on a convex set is `m`-strongly convex there;
* `Convex.convexOn_of_hasFDerivAt_gradient` — a function with positive Hessian on a convex set is
  convex there.
* `ConvexOn.trace_fderiv_gradient_comp_le` — in finite dimension, `tr (D²F(x) ∘ A) ≤ c ΔF(x)`
  for convex `F` whenever `⟪v, A v⟫ ≤ c ‖v‖²` for every `v`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, Theorem 4.5
  (second-order characterisation of convexity) and §24 (monotonicity of the subdifferential).
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, Assumption 6.1
  (Hessian bounds on a convex sublevel set).
-/

public section

namespace TauCeti

open Filter Set InnerProductSpace
open scoped Topology Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → EReal} {H : E →L[ℝ] E}

/-- **The Hessian of a convex function is a positive operator.** Let `f : E → EReal` be convex
and never `⊥`, let `x` be an interior point of its effective domain near which the real
representative `F` is differentiable, and let `H` be the derivative of `∇ F` at `x`. Then `H` is
symmetric and `⟪H v, v⟫ ≥ 0` for every `v`. -/
theorem isPositive_of_hasFDerivAt_gradient (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ x, f x ≠ ⊥) {x : E} (hx : x ∈ interior {x | f x ≠ ⊤})
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun x' => (f x').toReal) y)
    (hH : HasFDerivAt (∇ fun x' => (f x').toReal) H x) : (H : E →ₗ[ℝ] E).IsPositive := by
  refine ⟨isSymmetric_of_hasFDerivAt_gradient hd hH, fun v => ?_⟩
  set F := fun x' => (f x').toReal
  -- `φ t = ⟪v, ∇ F (x + t • v)⟫` has derivative `⟪v, H v⟫` at `0` ...
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hφ : HasDerivAt (fun t : ℝ => ⟪v, ∇ F (x + t • v)⟫_ℝ) ⟪v, H v⟫_ℝ 0 := by
    have := HasFDerivAt.comp_hasDerivAt 0 (innerSL ℝ v).hasFDerivAt
      (HasFDerivAt.comp_hasDerivAt_of_eq 0 hH hline (by simp))
    simpa only [Function.comp_def, innerSL_apply_apply] using this
  -- ... and `φ t ≥ φ 0` for small `t > 0`, by monotonicity of the subdifferential.
  have hmem : ∀ᶠ y in 𝓝 x, ∇ F y ∈ subdifferential (innerₗ E) f y := by
    filter_upwards [hd, isOpen_interior.mem_nhds hx] with y hy hyD
    exact gradient_toReal_mem_subdifferential hf hbot (interior_subset hyD) hy
  have hcont : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ t⁻¹ • (⟪v, ∇ F (x + (0 + t) • v)⟫_ℝ - ⟪v, ∇ F (x + (0 : ℝ) • v)⟫_ℝ) := by
    filter_upwards [hcont.eventually hmem, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    have hmono := apply_le_apply_of_mem_subdifferential (innerₗ E)
      (hmem.self_of_nhds) ht
    simp only [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left] at hmono
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 htpos.le) (by nlinarith)
  simpa [real_inner_comm] using ge_of_tendsto hφ.tendsto_slope_zero_right hslope

/-- **The Hessian of a real convex function is a positive operator.** Let `F : E → ℝ` be convex on
a neighbourhood `s` of `x` and differentiable near `x`, and let `H` be the derivative of `∇ F` at
`x`. Then `H` is symmetric and `⟪H v, v⟫ ≥ 0` for every `v`. -/
theorem _root_.ConvexOn.isPositive_of_hasFDerivAt_gradient {s : Set E} {F : E → ℝ}
    (hF : ConvexOn ℝ s F) {x : E} (hx : s ∈ 𝓝 x) (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y)
    (hH : HasFDerivAt (∇ F) H x) : (H : E →ₗ[ℝ] E).IsPositive := by
  classical
  -- Extend `F` by `⊤` off the interior `U` of `s`; near `x` its real representative is `F`.
  set U := interior s
  have hU : ConvexOn ℝ U F := hF.subset interior_subset hF.1.interior
  have hxU : x ∈ U := mem_interior_iff_mem_nhds.2 hx
  have hF' : (fun x' => (if x' ∈ U then (F x' : EReal) else ⊤).toReal) =ᶠ[𝓝 x] F :=
    eventually_of_mem (isOpen_interior.mem_nhds hxU) fun x' (hx' : x' ∈ U) => by
      simp only [hx', ite_true, EReal.toReal_coe]
  refine TauCeti.isPositive_of_hasFDerivAt_gradient (convexOn_iff_convex_epigraph_ite.1 hU)
    ite_ne_bot ?_ ?_ (hH.congr_of_eventuallyEq hF'.gradient)
  · rwa [setOf_ite_ne_top, isOpen_interior.interior_eq]
  · filter_upwards [hd, hF'.eventuallyEq_nhds] with y hy hFy
    exact hy.congr_of_eventuallyEq hFy

/-- The Hessian operator of a real convex function is positive at every interior point of the domain
near which the function is differentiable. Where the gradient is not differentiable, the totalized
Hessian operator is zero. -/
theorem _root_.ConvexOn.isPositive_hessianOperator {s : Set E} {F : E → ℝ} (hF : ConvexOn ℝ s F)
    {x : E} (hx : s ∈ 𝓝 x) (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y) :
    (hessianOperator F x : E →ₗ[ℝ] E).IsPositive := by
  rw [← fderiv_gradient]
  by_cases hd₂ : DifferentiableAt ℝ (∇ F) x
  · exact hF.isPositive_of_hasFDerivAt_gradient hx hd hd₂.hasFDerivAt
  · simp [fderiv_zero_of_not_differentiableAt hd₂]

/-- At an interior point where the derivative is differentiable, the Hessian operator of a
strongly convex function with positive modulus is invertible, even in infinite dimension. -/
theorem _root_.StrongConvexOn.isInvertible_hessianOperator {s : Set E} {F : E → ℝ} {θ : ℝ}
    (hF : StrongConvexOn s θ F) (hθ : 0 < θ) {x : E} (hx : s ∈ 𝓝 x)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y)
    (hd' : DifferentiableAt ℝ (fderiv ℝ F) x) :
    (hessianOperator F x).IsInvertible := by
  refine ContinuousLinearMap.isInvertible_of_coercive _ hθ fun v ↦ ?_
  rw [RCLike.re_to_real, inner_hessianOperator_left]
  exact hF.le_fderiv_fderiv_self hx hd hd' v

/-- **A Hessian bounded below gives strong convexity.** Let `s` be a convex set and let
`F : E → ℝ` be differentiable at every point of `s`, with the gradient `∇ F` having derivative
`H x` at each `x ∈ s`. If `m * ‖v‖ ^ 2 ≤ ⟪H x v, v⟫` for every `x ∈ s` and every `v`, then `F` is
`m`-strongly convex on `s`. The set need not be open, and `m` may have any sign. -/
theorem _root_.Convex.strongConvexOn_of_hasFDerivAt_gradient {s : Set E} (hs : Convex ℝ s)
    {F : E → ℝ} {H : E → E →L[ℝ] E} {m : ℝ} (hF : ∀ x ∈ s, DifferentiableAt ℝ F x)
    (hH : ∀ x ∈ s, HasFDerivAt (∇ F) (H x) x) (hm : ∀ x ∈ s, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H x v, v⟫_ℝ) :
    StrongConvexOn s m F := by
  -- Through the Riesz isomorphism `L`, the derivative of `F` is `L ∘ ∇ F`, which has derivative
  -- `L ∘ H x`, whose value on `(v, v)` is `⟪H x v, v⟫`.
  set L : E →L[ℝ] StrongDual ℝ E := (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  refine hs.strongConvexOn_of_hasFDerivWithinAt (D := fun x ↦ L (∇ F x))
    (B := fun x ↦ L ∘L H x) (fun x hx ↦ (hF x hx).hasGradientAt.hasFDerivAt.hasFDerivWithinAt)
    (fun x hx ↦ (L.hasFDerivAt.comp x (hH x hx)).hasFDerivWithinAt) fun x hx v ↦ ?_
  simpa [L] using hm x hx v

/-- **A function with positive Hessian is convex.** Let `s` be a convex set and let `F : E → ℝ` be
differentiable at every point of `s`, with the gradient `∇ F` having derivative `H x` at each
`x ∈ s`. If `⟪H x v, v⟫ ≥ 0` for every `x ∈ s` and every `v`, then `F` is convex on `s`. On an open
convex set this is the converse of `ConvexOn.isPositive_of_hasFDerivAt_gradient`; the sufficient
condition also applies when `s` is not open. -/
theorem _root_.Convex.convexOn_of_hasFDerivAt_gradient {s : Set E} (hs : Convex ℝ s) {F : E → ℝ}
    {H : E → E →L[ℝ] E} (hF : ∀ x ∈ s, DifferentiableAt ℝ F x)
    (hH : ∀ x ∈ s, HasFDerivAt (∇ F) (H x) x) (hpos : ∀ x ∈ s, ∀ v, 0 ≤ ⟪H x v, v⟫_ℝ) :
    ConvexOn ℝ s F :=
  strongConvexOn_zero.1 <| hs.strongConvexOn_of_hasFDerivAt_gradient hF hH fun x hx v ↦ by
    simpa using hpos x hx v

section FiniteDimensional

variable [FiniteDimensional ℝ E]

open Laplacian in
/-- **A trace bound for the Hessian of a convex function.** Let `F : E → ℝ` be convex on a
neighbourhood `s` of `x` and differentiable near `x`, with `∇ F` differentiable at `x`. If
`⟪v, A v⟫ ≤ c ‖v‖²` for every `v`, then `tr (D²F(x) ∘ A) ≤ c ΔF(x)`. Neither symmetry of `A` nor
a lower bound on it is needed. -/
theorem _root_.ConvexOn.trace_fderiv_gradient_comp_le {s : Set E} {F : E → ℝ}
    (hF : ConvexOn ℝ s F) {x : E} (hx : s ∈ 𝓝 x) (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y)
    (hH : DifferentiableAt ℝ (∇ F) x) {A : E →L[ℝ] E} {c : ℝ}
    (hA : ∀ v, ⟪v, A v⟫_ℝ ≤ c * ‖v‖ ^ 2) :
    LinearMap.trace ℝ E ((fderiv ℝ (∇ F) x ∘L A : E →L[ℝ] E) : E →ₗ[ℝ] E) ≤ c * Δ F x := by
  simpa [laplacian_eq_trace_fderiv_gradient] using
    (hF.isPositive_of_hasFDerivAt_gradient hx hd hH.hasFDerivAt).re_trace_comp_le_mul_re_trace
      (B := (A : E →ₗ[ℝ] E)) (c := c) (by simpa using hA)

end FiniteDimensional

end TauCeti
