/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Notation.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.Bochner.MeanZero
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Group.Prod

/-!
# Convolution existence and continuous linear maps

An essentially bounded function convolves with an integrable function at every point of a
measurable additive group with a measure invariant under left translations and negation
(`MeasureTheory.convolutionExists_of_ae_norm_le_of_integrable` and
`MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le`). No topology on the group or
sigma-finiteness of the measure is required. For Hölder conjugate exponents `p` and `q`, the
convolution of `f ∈ Lᵖ` with `g ∈ L^q` is bounded. For two integrable fields and an
essentially bounded function, convolution along compatible bilinear maps is associative at every
point; this associativity statement requires only right-translation invariance and
s-finiteness.

A continuous linear map `L : F →L[𝕜] F'` between Banach spaces commutes with
convolution against a scalar kernel `ρ : G → 𝕜`: `ρ ⋆ (L ∘ f) = L (ρ ⋆ f)` at every point where
`ρ ⋆ f` exists (`ContinuousLinearMap.convolution_lsmul_comp_comm`). This is the convolution form
of `ContinuousLinearMap.integral_comp_comm`. It lets a mollification be moved through a continuous
linear map, for instance to mollify the image of a function in a dual space.

Convolution with a scalar kernel also preserves closed linear constraints: if `f` takes values
almost everywhere in a closed submodule `C`, then `ρ ⋆ f` takes values in `C` everywhere, for every
scalar kernel `ρ` (`MeasureTheory.convolution_mem_of_ae_mem`).

Mollification by a nonnegative real kernel `ρ` of integral `1` supported in `ball 0 R` preserves
one-sided bounds: a lower (upper) bound on `g` over `ball x₀ R` is a lower (upper) bound on
`(ρ ⋆ g) x₀`, and a bound on the norm of a vector-valued `f` over `ball x₀ R` bounds the norm of
`(ρ ⋆ f) x₀`. So as the supports of the kernels shrink, the mollifications of a function lower
(upper) semicontinuous at `x₀` eventually lie almost above (below) its value there, and the minimum
(maximum) of the mollification and the function tends to that value.

A convolution `(f ⋆ g) x` only sees `g` at the points `x - t` with `t` in the support of `f`, so
`g` may be replaced by its indicator on any set containing them. Consequently, pairing a
convolution `ρ ⋆ u` with a continuous compactly supported `ψ` only involves `u` on the compact set
`tsupport ψ - tsupport ρ`, and Fubini moves the kernel outside:
`∫ ψ (ρ ⋆ u) = ∫ ρ(t) (∫ ψ(x) u(x - t) dx) dt` for `u` locally integrable near that set.
Swapping the factors, a locally integrable `K` convolved with an integrable compactly supported
`g` pairs as `∫ ψ (K ⋆ g) = ∫ g(t) (∫ ψ(x) K(x - t) dx) dt`. For integrable `ρ` and `f`, the
same exchange with the indicator of a measurable set `s` gives
`∫_s (ρ ⋆ f) = ∫ ρ(t) (∫_s f (z - t) dz) dt`
(`MeasureTheory.setIntegral_convolution_eq_integral_mul_setIntegral_comp_sub`).
The integral of `f` over `ball x r` is the convolution of `f` with the indicator of `ball 0 r`, so
the same identity exchanges ball integrals:
`∫ φ(x) (∫_{ball x r} g) dx = ∫ g(t) (∫_{ball t r} φ) dt`.

Convolving an essentially bounded `g` with an integrable kernel `K` gives a function bounded
everywhere by `‖K‖₁ ‖g‖_∞`, whose increments `(K ⋆ g) (x + h) - (K ⋆ g) x` are the convolutions of
`g` with the increments of the kernel, hence bounded by `‖K (· + h) - K‖₁ ‖g‖_∞`. For a smooth
kernel this makes `K ⋆ g` Lipschitz, with a constant controlled by the `L¹` norm of the
derivative of `K`.

If a measure-preserving map `φ` carries `f` to `f₀`, the convolution `(f ⋆ g) p` may be integrated
over the initial positions `x` instead of the current positions `φ x`:
`(f ⋆ g) p = ∫ L (f₀ x) (g (p - φ x)) dμ(x)`.

Against a kernel `f` of integral zero supported in `ball 0 R`, the constant `g x₀` convolves to
zero, so `(f ⋆ g) x₀` is bounded by `‖L‖ (∫ ‖f‖)` times the oscillation of `g` on `ball x₀ R`.

For a continuous compactly supported kernel `ψ` and a locally integrable `f`, writing
`f x - (ψ ⋆ f) x` and `(ψ ⋆ f) x - (ψ ⋆ f) y` as single integrals bounds them by `ψ`-weighted
integrals of increments of `f`; when `ψ` has integral `1`, is bounded by `M` and vanishes off
`closedBall 0 t`, the first is at most `M` times the integral of `‖f x - f w‖ₑ` over
`w ∈ closedBall x t`.

On a finite-dimensional real normed space `E` of dimension `n` with an additive Haar measure,
convolving with the dilation `k_ε y = ε⁻ⁿ • k (ε⁻¹ • y)`, `ε > 0`, of a real or complex kernel `k`
averages `f` at scale `ε`: `(k_ε ⋆ f) x = ∫ k z • f (x - ε • z) dz`, and the convolution exists
exactly when this integral does. For an even real kernel `ρ` the substitution `z ↦ -z` turns this
into `(ρ_ε ⋆ f) x = ∫ ρ z • f (x + ε • z) dz`.

## Main declarations

* `MeasureTheory.convolutionExists_of_ae_norm_le_of_integrable`,
  `MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le`: existence of `f ⋆ g` when one
  factor is integrable and the other essentially bounded.
* `MeasureTheory.isBounded_range_convolution_of_memLp`: the convolution of `f ∈ Lᵖ` with
  `g ∈ L^q`, for Hölder conjugate `p` and `q`, is bounded.
* `MeasureTheory.convolution_comp_neg_apply_zero`,
  `MeasureTheory.convolution_lsmul_comp_neg_apply_zero`: convolving with the reflection
  `t ↦ f (-t)` and evaluating at `0` gives the pairing `∫ L (f t) (g t)`, and `∫ f • g` for
  scalar `f`.
* `MeasureTheory.integral_integral_Ioi_comp_add`: the product of two integrals over `(0, ∞)` as an
  iterated integral in the difference of the two variables.
* `MeasureTheory.norm_convolution_le_integral_norm_mul_of_ae_norm_le`,
  `MeasureTheory.norm_convolution_lsmul_le_integral_norm_mul_of_ae_norm_le`,
  `MeasureTheory.norm_convolution_le_integral_norm_mul_norm`,
  `MeasureTheory.norm_convolution_lsmul_le_integral_norm_mul_norm` and
  `MeasureTheory.norm_convolution_lsmul_add_sub_le`: the bound by `‖L‖ ‖f‖₁ M`
  (resp. `‖K‖₁ M` for scalar multiplication) when the second factor is at most `M` almost
  everywhere, the sup bound (along a bilinear map and along scalar multiplication) and the
  increment bound of the convolution of an `L^∞` function with an integrable kernel.
* `MeasureTheory.MeasurePreserving.convolution_eq_integral_comp`: if a measure-preserving map
  `φ` carries `f` to `f₀`, then `(f ⋆ g) p = ∫ L (f₀ x) (g (p - φ x)) dμ(x)`.
* `MeasureTheory.AEStronglyMeasurable.convolution_fst`: the convolution `(x, ω) ↦ (f ⋆ u(·, ω)) x`
  in the first variable of a function on a product is almost everywhere strongly measurable.
* `MeasureTheory.convolution_eq_zero_of_not_completeSpace`: without completeness of the target
  every convolution is the zero function.
* `MeasureTheory.ConvolutionExistsAt.distrib_sub`,
  `MeasureTheory.ConvolutionExists.distrib_sub`: `f ⋆ (g - g') = f ⋆ g - f ⋆ g'`.
* `MeasureTheory.convolution_comp_addEquiv`: `(f ∘ e) ⋆ (g ∘ e) = (f ⋆ g) ∘ e` for a
  measure-preserving additive equivalence `e`.
* `MeasureTheory.convolution_assoc_of_integrable_of_ae_norm_le`: pointwise associativity along
  compatible bilinear maps for two integrable fields and an essentially bounded function.
* `MeasureTheory.convolution_mem_of_ae_mem`: if `f` lies almost everywhere in a closed submodule,
  then `ρ ⋆ f` lies in it everywhere.
* `ContinuousLinearMap.convolution_lsmul_comp_comm`: `ρ ⋆ (L ∘ f) = L (ρ ⋆ f)`.
* `MeasureTheory.le_convolution_lsmul_of_forall_le` and
  `MeasureTheory.convolution_lsmul_le_of_forall_le`: one-sided bounds on a ball pass to the
  mollification at its centre.
* `MeasureTheory.le_convolution_lsmul_of_ae_le` and `MeasureTheory.convolution_lsmul_le_of_ae_le`:
  the same bounds for a translation-invariant measure when they hold only almost everywhere on the
  ball.
* `MeasureTheory.norm_convolution_lsmul_le_of_forall_norm_le`: a norm bound on a ball passes to the
  mollification at its centre.
* `MeasureTheory.eventually_lt_convolution_lsmul_of_lowerSemicontinuousAt` and
  `MeasureTheory.eventually_convolution_lsmul_lt_of_upperSemicontinuousAt`: mollification by
  shrinking kernels at a point of lower (upper) semicontinuity.
* `MeasureTheory.tendsto_min_convolution_lsmul_of_lowerSemicontinuousAt` and
  `MeasureTheory.tendsto_max_convolution_lsmul_of_upperSemicontinuousAt`: the minimum (maximum) of
  the mollification and the function converges to the value at a point of lower (upper)
  semicontinuity.
* `MeasureTheory.convolution_indicator` and `MeasureTheory.convolutionExistsAt_indicator_iff`
  express convolution of two zero extensions and its existence at `x` by integration and
  integrability on the null-measurable set of `y ∈ s` with `x - y ∈ t`.
* `MeasureTheory.convolution_restrict_indicator` gives the same integral for a restricted
  measure and a single zero extension, even when the restricting set is arbitrary.
* `MeasureTheory.convolution_indicator_eq_of_forall_sub_mem`: replacing `g` by its indicator on a
  set containing `x - support f` does not change `(f ⋆ g) x`.
* `HasCompactSupport.exists_convolution_eventuallyEq_indicator_cthickening`: if `g` is locally
  integrable on an open `U` containing `x - tsupport f`, then `g` may be replaced by its locally
  integrable indicator on a closed thickening of `x - tsupport f` without changing `f ⋆ g` near
  `x`.
* `MeasureTheory.support_convolution_subset_cthickening` and
  `MeasureTheory.tsupport_convolution_subset_cthickening`: for a kernel `f` supported in
  `ball 0 δ`, the (topological) support of `f ⋆ g` lies in the closed `δ`-neighbourhood of
  `tsupport g`.
* `MeasureTheory.support_convolution_subset_closedBall`: if `f` is supported in `closedBall 0 s`
  and `g` in `closedBall 0 t`, then `f ⋆ g` is supported in `closedBall 0 (s + t)`.
* `MeasureTheory.support_convolution_subset_ball`: if `f` is supported in `ball 0 s` and `g` in
  `ball 0 t`, then `f ⋆ g` is supported in `ball 0 (s + t)`.
* `MeasureTheory.indicator_convolution_eq_of_forall_sub_mem` and
  `MeasureTheory.convolutionExistsAt_indicator_iff_of_forall_sub_mem`: replacing `f` by its
  indicator on a set containing every `t` with `x - t ∈ support g` changes neither `(f ⋆ g) x` nor
  its existence.
* `MeasureTheory.integral_mul_convolution_eq_integral_mul_integral_comp_sub`: the Fubini identity
  `∫ ψ (ρ ⋆ u) = ∫ ρ(t) (∫ ψ(x) u(x - t) dx) dt` for compactly supported `ψ` and `ρ`.
* `MeasureTheory.integral_mul_convolution_eq_integral_mul_integral_left_comp_sub`: the same
  identity with the pairing moved onto a locally integrable kernel,
  `∫ ψ (K ⋆ g) = ∫ g(t) (∫ ψ(x) K(x - t) dx) dt`.
* `MeasureTheory.integral_mul_convolution_eq_integral_mul_integral_comp_add` and
  `MeasureTheory.integrable_mul_integral_mul_comp_add`: the same identity written with translates
  of `ψ`, `∫ ψ (ρ ⋆ u) = ∫ ρ(t) (∫ ψ(y + t) u(y) dy) dt`, and integrability of its right side.
* `MeasureTheory.setIntegral_ball_eq_convolution`: the integral over `ball x r` is the
  convolution with the indicator of `ball 0 r`, evaluated at `x`.
* `MeasureTheory.integral_mul_setIntegral_ball_eq`: the Fubini identity
  `∫ φ(x) (∫_{ball x r} g) dx = ∫ g(t) (∫_{ball t r} φ) dt`.
* `MeasureTheory.continuous_setIntegral_ball`, `MeasureTheory.hasCompactSupport_setIntegral_ball`
  and `MeasureTheory.integrable_setIntegral_ball`: regularity of the ball integrals as a function
  of the centre.
* `MeasureTheory.norm_convolution_le_mul_integral_norm_mul_norm_of_integral_eq_zero`,
  `MeasureTheory.norm_convolution_lsmul_le_mul_integral_norm_mul_norm_of_integral_eq_zero`:
  if `g` and `t ↦ ‖t‖ ‖g t‖` are integrable, `∫ g = 0` and `‖K (x - t) - K x‖ ≤ Λ * ‖t‖` for
  almost every `t`, then `‖(K ⋆[L, μ] g) x‖ ≤ ‖L‖ * (Λ * ∫ t, ‖t‖ * ‖g t‖ ∂μ)`, without the
  factor `‖L‖` for scalar multiplication.
* `MeasureTheory.norm_convolution_le_of_integral_eq_zero`: convolution with a kernel of integral
  zero is bounded by the oscillation of the other factor.
* `MeasureTheory.enorm_sub_convolution_lsmul_le` and
  `MeasureTheory.enorm_sub_convolution_lsmul_le_mul_lintegral`: the distance from `f x` to
  `(ψ ⋆ f) x` is bounded by a `ψ`-weighted integral of the increments `‖f x - f w‖ₑ`.
* `MeasureTheory.enorm_convolution_lsmul_sub_convolution_lsmul_le`: the increments of `ψ ⋆ f` are
  bounded by a `ψ`-weighted integral of the increments of the translates of `f`.
* `MeasureTheory.convolution_dilation_eq_integral` and
  `MeasureTheory.convolutionExistsAt_dilation_iff`: the convolution of `f` with the dilation
  `k_ε y = ε⁻ⁿ • k (ε⁻¹ • y)` of a kernel `k` is the average `∫ k z • f (x - ε • z) dz`, and exists
  exactly when that integral does.
* `Function.Even.convolution_dilation_eq_integral` and
  `Function.Even.convolutionExistsAt_dilation_iff`: the mollification by the dilation `ρ_ε`
  of an even kernel is the average `∫ ρ z • f (x + ε z) dz`, and exists exactly when that
  integral does.
-/

public section

open MeasureTheory
open scoped Convolution ENNReal

namespace MeasureTheory

section Indicator

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜] [Sub G]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {L : E →L[𝕜] E' →L[𝕜] F}
  {s t : Set G} {f : G → E} {g : G → E'}

private theorem convolution_indicator_integrand (x y : G) :
    L (s.indicator f y) (t.indicator g (x - y)) =
      (s ∩ (fun z ↦ x - z) ⁻¹' t).indicator (fun z ↦ L (f z) (g (x - z))) y := by
  rw [← Set.indicator_comp_right (fun z ↦ x - z),
    Set.inter_indicator_map₂ (op := fun a b ↦ L a b) (by simp) (by simp)]
  rfl

variable [MeasurableSpace G] {μ : Measure G} {x : G}

/-- Convolution of two zero extensions exists at `x` exactly when the bilinear integrand
is integrable on the null-measurable domain where both inputs lie in their respective sets. -/
theorem convolutionExistsAt_indicator_iff
    (hm : NullMeasurableSet (s ∩ (fun y ↦ x - y) ⁻¹' t) μ) :
    ConvolutionExistsAt (s.indicator f) (t.indicator g) x L μ ↔
      IntegrableOn (fun y ↦ L (f y) (g (x - y))) (s ∩ (fun y ↦ x - y) ⁻¹' t) μ := by
  rw [ConvolutionExistsAt, ← integrable_indicator_iff₀ hm]
  simp_rw [convolution_indicator_integrand]

/-- For any measure, convolution of two zero extensions integrates the bilinear integrand
over the null-measurable set of `y ∈ s` with `x - y ∈ t`. -/
theorem convolution_indicator [NormedSpace ℝ F]
    (hm : NullMeasurableSet (s ∩ (fun y ↦ x - y) ⁻¹' t) μ) :
    (s.indicator f ⋆[L, μ] t.indicator g) x =
      ∫ y in s ∩ (fun y ↦ x - y) ⁻¹' t, L (f y) (g (x - y)) ∂μ := by
  rw [convolution_def, ← integral_indicator₀ hm]
  exact integral_congr_ae (.of_forall (convolution_indicator_integrand x))

/-- Restricting the convolution measure to an arbitrary set `s` and extending the second
factor by zero outside `t` restricts integration to the points of `s` with `x - y ∈ t`.
Only the reflected translate of `t` needs to be null-measurable on `s`. -/
theorem convolution_restrict_indicator [NormedSpace ℝ F]
    (ht : NullMeasurableSet ((fun y ↦ x - y) ⁻¹' t) (μ.restrict s)) :
    (f ⋆[L, μ.restrict s] t.indicator g) x =
      ∫ y in s ∩ (fun y ↦ x - y) ⁻¹' t, L (f y) (g (x - y)) ∂μ := by
  rw [convolution_def, Set.inter_comm, ← Measure.restrict_restrict₀ ht, ← integral_indicator₀ ht]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← Set.indicator_comp_right (fun z ↦ x - z), map_indicator]
  rfl

end Indicator

variable {G E E' F : Type*} {f : G → E} {g : G → E'} {M : ℝ}

section NotCompleteSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [Sub G] [MeasurableSpace G] {μ : Measure G} {L : E →L[𝕜] E' →L[𝕜] F}

/-- Without completeness of the target `F`, every Bochner integral valued in `F` is `0`, so every
convolution valued in `F` is the zero function. -/
theorem convolution_eq_zero_of_not_completeSpace (hF : ¬ CompleteSpace F) :
    f ⋆[L, μ] g = 0 :=
  funext fun x => by simp [convolution_def, integral_of_not_completeSpace hF]

end NotCompleteSpace

section Sub

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [Sub G] [MeasurableSpace G] {μ : Measure G} {L : E →L[𝕜] E' →L[𝕜] F}
  {g' : G → E'}

/-- Convolution distributes over subtraction in the second factor, at a point where both
convolutions exist. -/
theorem ConvolutionExistsAt.distrib_sub {x : G} (hfg : ConvolutionExistsAt f g x L μ)
    (hfg' : ConvolutionExistsAt f g' x L μ) :
    (f ⋆[L, μ] (g - g')) x = (f ⋆[L, μ] g) x - (f ⋆[L, μ] g') x := by
  simp only [convolution_def, (L _).map_sub, Pi.sub_apply, integral_sub hfg hfg']

/-- Convolution distributes over subtraction in the second factor. -/
theorem ConvolutionExists.distrib_sub (hfg : ConvolutionExists f g L μ)
    (hfg' : ConvolutionExists f g' L μ) : f ⋆[L, μ] (g - g') = f ⋆[L, μ] g - f ⋆[L, μ] g' :=
  funext fun x ↦ (hfg x).distrib_sub (hfg' x)

end Sub

section AddEquiv

variable {𝕜 G' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [AddGroup G] [AddGroup G'] [MeasurableSpace G] [MeasurableSpace G']
  {μ : Measure G} {ν : Measure G'}

/-- **Convolution commutes with measure-preserving additive equivalences.** If `e : G ≃+ G'`
carries `μ` to `ν` and is a measurable embedding, then convolving the pullbacks of `f` and `g`
along `e` is pulling back their convolution: `(f ∘ e) ⋆ (g ∘ e) = (f ⋆ g) ∘ e`. Linear isometries
of finite-dimensional real inner product spaces are such maps for the volume measures. -/
theorem convolution_comp_addEquiv (L : E →L[𝕜] E' →L[𝕜] F) (e : G ≃+ G')
    (he : MeasurePreserving e μ ν) (he' : MeasurableEmbedding e) (f : G' → E) (g : G' → E') :
    (f ∘ e) ⋆[L, μ] (g ∘ e) = (f ⋆[L, ν] g) ∘ e := by
  ext x
  simp only [convolution_def, Function.comp_apply, map_sub]
  exact he.integral_comp he' fun s ↦ L (f s) (g (e x - s))

end AddEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [AddGroup G] [MeasurableSpace G]
  [MeasurableAdd G] [MeasurableNeg G] {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (L : E →L[𝕜] E' →L[𝕜] F)

/-- An essentially bounded function convolves with an integrable function at every point. -/
theorem convolutionExists_of_ae_norm_le_of_integrable (hf : AEStronglyMeasurable f μ)
    (hfM : ∀ᵐ t ∂μ, ‖f t‖ ≤ M) (hg : Integrable g μ) : ConvolutionExists f g L μ := fun x => by
  simpa only [ConvolutionExistsAt, Function.comp_def] using
    L.integrable_of_bilin_of_bdd_left M hf hfM (hg.comp_sub_left x)

/-- An integrable function convolves with an essentially bounded function at every point. -/
theorem convolutionExists_of_integrable_of_ae_norm_le (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hgM : ∀ᵐ t ∂μ, ‖g t‖ ≤ M) : ConvolutionExists f g L μ :=
  fun x => by
    have hsub := (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
    simpa only [ConvolutionExistsAt, Function.comp_def] using
      L.integrable_of_bilin_of_bdd_right M hf (hg.comp_quasiMeasurePreserving hsub) (hsub.ae hgM)

omit [MeasurableAdd G] in
/-- If `p` and `q` are Hölder conjugate, the convolution `f ⋆[L, μ] g` of `f ∈ Lᵖ` with
`g ∈ L^q` has bounded range. See `MeasureTheory.eNorm_convolution_le` for the pointwise bound. -/
theorem isBounded_range_convolution_of_memLp [NormedSpace ℝ F] [MeasurableAdd₂ G]
    {p q : ENNReal} [p.HolderConjugate q] (hf : MemLp f p μ) (hg : MemLp g q μ) :
    Bornology.IsBounded (Set.range (f ⋆[L, μ] g)) := by
  refine isBounded_iff_forall_norm_le.2 ⟨(‖L‖ₑ * eLpNorm f p μ * eLpNorm g q μ).toReal, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top
    hf.eLpNorm_ne_top) hg.eLpNorm_ne_top) (eNorm_convolution_le L hf.aestronglyMeasurable
      hg.aestronglyMeasurable x)

section Assoc

variable {𝕜 G E E' E'' F F' F'' : Type*} [RCLike 𝕜]
  [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F'] [CompleteSpace F']
  [NormedAddCommGroup F''] [NormedSpace ℝ F''] [NormedSpace 𝕜 F''] [CompleteSpace F'']
  {f : G → E} {g : G → E'} {h : G → E''} {M : ℝ}

/-- Convolution along compatible bilinear maps of two integrable fields with an essentially
bounded function is associative at every point, not just almost everywhere. -/
theorem convolution_assoc_of_integrable_of_ae_norm_le
    (L : E →L[𝕜] E' →L[𝕜] F) (L₂ : F →L[𝕜] E'' →L[𝕜] F')
    (L₃ : E →L[𝕜] F'' →L[𝕜] F') (L₄ : E' →L[𝕜] E'' →L[𝕜] F'')
    (hL : ∀ x y z, L₂ (L x y) z = L₃ x (L₄ y z))
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : AEStronglyMeasurable h μ)
    (hM : ∀ᵐ x ∂μ, ‖h x‖ ≤ M) :
    (f ⋆[L, μ] g) ⋆[L₂, μ] h = f ⋆[L₃, μ] (g ⋆[L₄, μ] h) := by
  have hex {a b : G → ℝ} {C : ℝ} (ha : Integrable a μ)
      (hb : AEStronglyMeasurable b μ) (hC : ∀ᵐ y ∂μ, ‖b y‖ ≤ C) :
      ConvolutionExists a b (ContinuousLinearMap.mul ℝ ℝ) μ := fun x ↦ by
    have hsub := quasiMeasurePreserving_sub_left_of_right_invariant μ x
    exact (ContinuousLinearMap.mul ℝ ℝ).integrable_of_bilin_of_bdd_right C ha
      (hb.comp_quasiMeasurePreserving hsub) (hsub.ae hC)
  have hbdd : ∀ x, ‖((fun y ↦ ‖g y‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ]
      (fun y ↦ ‖h y‖)) x‖ ≤ (∫ y, ‖g y‖ ∂μ) * M := by
    intro x
    rw [convolution_def, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hg.norm.mul_const M) ?_
    filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant μ x).ae hM] with y hy
    simpa only [ContinuousLinearMap.mul_apply', norm_mul, norm_norm] using
      mul_le_mul_of_nonneg_left hy (norm_nonneg (g y))
  ext x
  exact convolution_assoc L L₂ L₃ L₄ hL
    hf.aestronglyMeasurable hg.aestronglyMeasurable hh
    (hf.ae_convolution_exists _ hg)
    (ae_of_all _ (hex hg.norm hh.norm
      (hM.mono fun _ hx ↦ by simpa only [norm_norm] using hx)))
    (hex hf.norm (hg.aestronglyMeasurable.norm.convolution _ hh.norm) (ae_of_all _ hbdd) x)

end Assoc

section Bounded

variable {𝕜 G F : Type*} [NontriviallyNormedField 𝕜] [AddGroup G] [MeasurableSpace G]
  [MeasurableAdd G] [MeasurableNeg G] {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] {K : G → 𝕜}

omit [NormedSpace ℝ F] in
/-- **Convolving a function bounded almost everywhere by `M` with an integrable kernel** along a
bilinear map `L` gives a function bounded everywhere by `‖L‖ ‖f‖₁ * M`. -/
theorem norm_convolution_le_integral_norm_mul_of_ae_norm_le {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedSpace 𝕜 F'] {f : G → E'} (L : E' →L[𝕜] F →L[𝕜] F') (hf : Integrable f μ)
    {g : G → F} {M : ℝ} (hM : ∀ᵐ y ∂μ, ‖g y‖ ≤ M) (x : G) :
    ‖(f ⋆[L, μ] g) x‖ ≤ ‖L‖ * (∫ y, ‖f y‖ ∂μ) * M := by
  have hae : ∀ᵐ t ∂μ, ‖g (x - t)‖ ≤ M :=
    (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hM
  rw [convolution_def, ← integral_const_mul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hf.norm.const_mul _).mul_const _) (hae.mono fun t ht ↦ ?_)
  exact (L.le_opNorm₂ _ _).trans (by gcongr)

omit [NormedSpace ℝ F] in
/-- **Convolving an `L^∞` function with an integrable kernel** along a bilinear map `L` gives a
function bounded everywhere by `‖L‖ ‖f‖₁ ‖g‖_∞`. -/
theorem norm_convolution_le_integral_norm_mul_norm {E' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
    {f : G → E'} (L : E' →L[𝕜] F →L[𝕜] F') (hf : Integrable f μ) (g : Lp F ∞ μ) (x : G) :
    ‖(f ⋆[L, μ] (g : G → F)) x‖ ≤ ‖L‖ * (∫ y, ‖f y‖ ∂μ) * ‖g‖ :=
  norm_convolution_le_integral_norm_mul_of_ae_norm_le L hf (Lp.ae_norm_le_norm_top g) x

/-- **Convolving a function bounded almost everywhere by `M` with an integrable kernel** gives a
function bounded everywhere by `‖K‖₁ * M`. -/
theorem norm_convolution_lsmul_le_integral_norm_mul_of_ae_norm_le (hK : Integrable K μ)
    {f : G → F} {M : ℝ} (hM : ∀ᵐ y ∂μ, ‖f y‖ ≤ M) (x : G) :
    ‖(K ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] f) x‖ ≤ (∫ y, ‖K y‖ ∂μ) * M := by
  rw [convolution_lsmul]
  exact norm_integral_smul_le hK
    ((μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hM)

/-- **Convolving an `L^∞` function with an integrable kernel** gives a function bounded
everywhere by `‖K‖₁ ‖g‖_∞`. Compare Mathlib's `MeasureTheory.eNorm_convolution_le`, the extended
form for Hölder conjugate exponents. -/
theorem norm_convolution_lsmul_le_integral_norm_mul_norm (hK : Integrable K μ) (g : Lp F ∞ μ)
    (x : G) : ‖(K ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] (g : G → F)) x‖ ≤ (∫ y, ‖K y‖ ∂μ) * ‖g‖ :=
  norm_convolution_lsmul_le_integral_norm_mul_of_ae_norm_le hK (Lp.ae_norm_le_norm_top g) x

/-- **Increments of the convolution of an `L^∞` function** are controlled by the `L¹` modulus of
continuity of the kernel: `‖(K ⋆ g) (x + h) - (K ⋆ g) x‖ ≤ ‖K (· + h) - K‖₁ ‖g‖_∞`. -/
theorem norm_convolution_lsmul_add_sub_le [μ.IsAddRightInvariant] (hK : Integrable K μ)
    (g : Lp F ∞ μ) (x h : G) :
    ‖(K ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] (g : G → F)) (x + h) -
        (K ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] (g : G → F)) x‖ ≤
      (∫ y, ‖K (y + h) - K y‖ ∂μ) * ‖g‖ := by
  have hex : ∀ L : G → 𝕜, Integrable L μ →
      ConvolutionExists L (g : G → F) (ContinuousLinearMap.lsmul 𝕜 𝕜) μ := fun L hL ↦
    convolutionExists_of_integrable_of_ae_norm_le _ hL (Lp.aestronglyMeasurable g)
      (Lp.ae_norm_le_norm_top g)
  -- Translating the convolution by `h` translates the kernel by `h`.
  have hshift : (K ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] (g : G → F)) (x + h) =
      ((fun y ↦ K (y + h)) ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] (g : G → F)) x := by
    simp only [convolution_def]
    rw [← integral_add_right_eq_self _ h]
    simp only [add_sub_add_right_eq_sub]
  have hdiff : (K ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] (g : G → F)) (x + h) -
      (K ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] (g : G → F)) x =
      ((fun y ↦ K (y + h) - K y) ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] (g : G → F)) x := by
    rw [hshift, convolution_def, convolution_def, convolution_def,
      ← integral_sub (hex _ (hK.comp_add_right h) x) (hex _ hK x)]
    simp only [ContinuousLinearMap.lsmul_apply, sub_smul]
  rw [hdiff]
  exact norm_convolution_lsmul_le_integral_norm_mul_norm ((hK.comp_add_right h).sub hK) g x

end Bounded

section MeasurePreserving

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedSpace 𝕜 F] [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
  (L : E →L[𝕜] E' →L[𝕜] F)

/-- **A convolution along a measure-preserving map.** Let `φ` preserve `μ` and carry `f` to `f₀`,
in the sense that `f (φ x) = f₀ x` for almost every `x`. Then
`(f ⋆ g) p = ∫ L (f₀ x) (g (p - φ x)) dμ(x)`: the integration variable `z` of the convolution is
replaced by `φ x`. In fluid mechanics this writes the velocity of a transported vorticity in
Lagrangian coordinates. -/
theorem MeasurePreserving.convolution_eq_integral_comp {f f₀ : G → E} {g : G → E'} {φ : G → G}
    (hφ : MeasurePreserving φ μ μ) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (h : f ∘ φ =ᵐ[μ] f₀) (p : G) :
    (f ⋆[L, μ] g) p = ∫ x, L (f₀ x) (g (p - φ x)) ∂μ := by
  have hmap := integral_map (μ := μ) hφ.aemeasurable
    (by rw [hφ.map_eq]; exact hf.convolution_integrand_snd L hg p)
  rw [hφ.map_eq] at hmap
  rw [convolution_def, hmap]
  refine integral_congr_ae (h.mono fun x hx ↦ ?_)
  simp only [Function.comp_apply] at hx
  simp only [hx]

end MeasurePreserving

/-- **Convolution preserves a closed linear constraint.** If a function `f` takes values almost
everywhere in a closed submodule `C`, then its convolution `ρ ⋆ f` with any scalar kernel `ρ` takes
values in `C` at every point. At a point where the convolution integrand is not integrable, or if
`F` is not complete, the convolution is `0`. -/
theorem convolution_mem_of_ae_mem {𝕜 G F : Type*} [RCLike 𝕜] [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] (ρ : G → 𝕜) {C : Submodule 𝕜 F}
    (hC : IsClosed (C : Set F)) {f : G → F} (hfC : ∀ᵐ s ∂μ, f s ∈ C) (t : G) :
    (ρ ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] f) t ∈ C := by
  rw [convolution_def]
  refine integral_mem_of_isClosed hC ?_
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant μ t).ae hfC] with s hs
  exact C.smul_mem (ρ s) hs

end MeasureTheory

/-- A continuous linear map commutes with convolution against a scalar kernel, at every point
where the convolution exists. -/
theorem ContinuousLinearMap.convolution_lsmul_comp_comm {𝕜 G F F' : Type*}
    [NontriviallyNormedField 𝕜] [Sub G] [MeasurableSpace G] {μ : Measure G}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace ℝ F'] [CompleteSpace F']
    (L : F →L[𝕜] F') {ρ : G → 𝕜} {f : G → F} {x : G}
    (h : ConvolutionExistsAt ρ f x (ContinuousLinearMap.lsmul 𝕜 𝕜) μ) :
    (ρ ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] fun y ↦ L (f y)) x =
      L ((ρ ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] f) x) := by
  -- The integral commutes with `L` viewed as a continuous real-linear map.
  simpa only [convolution_lsmul, ContinuousLinearMap.lsmul_apply, map_smul,
    AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass] using
    ((L : F →+ F').toRealLinearMap L.continuous).integral_comp_comm h.integrable

/-- Convolution against a scalar kernel splits `f + L ∘ g` as `ρ ⋆ f + L (ρ ⋆ g)`, at every point
where `ρ ⋆ f` and `ρ ⋆ g` exist. -/
theorem ContinuousLinearMap.convolution_lsmul_add_comp_comm {𝕜 G F F' : Type*}
    [NontriviallyNormedField 𝕜] [AddGroup G] [MeasurableSpace G] {μ : Measure G}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace ℝ F'] [CompleteSpace F']
    (L : F →L[𝕜] F') {ρ : G → 𝕜} {f : G → F'} {g : G → F} {x : G}
    (hf : ConvolutionExistsAt ρ f x (ContinuousLinearMap.lsmul 𝕜 𝕜) μ)
    (hg : ConvolutionExistsAt ρ g x (ContinuousLinearMap.lsmul 𝕜 𝕜) μ) :
    (ρ ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] fun y ↦ f y + L (g y)) x =
      (ρ ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] f) x +
        L ((ρ ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] g) x) := by
  have hLg : ConvolutionExistsAt ρ (fun y ↦ L (g y)) x (ContinuousLinearMap.lsmul 𝕜 𝕜) μ := by
    simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, map_smul] using
      L.integrable_comp hg
  rw [← L.convolution_lsmul_comp_comm hg]
  exact hf.distrib_add hLg

namespace MeasureTheory

open ContinuousLinearMap Filter Metric Topology

section OneSided

variable {G : Type*} [SeminormedAddCommGroup G] [MeasurableSpace G] {μ : Measure G}
  {ρ g : G → ℝ} {x₀ : G} {R c : ℝ}

/-- **Lower bounds survive mollification**, in the form used by the variants below. If `ρ` is a
nonnegative kernel of integral `1` supported in `ball 0 R` and, for `μ`-almost every `y`,
`c ≤ g (x₀ - y)` whenever `x₀ - y ∈ ball x₀ R`, then `c ≤ (ρ ⋆ g) x₀`. -/
theorem le_convolution_lsmul_of_ae_le_sub (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1) (hg : ConvolutionExistsAt ρ g x₀ (lsmul ℝ ℝ) μ)
    (h : ∀ᵐ y ∂μ, x₀ - y ∈ ball x₀ R → c ≤ g (x₀ - y)) : c ≤ (ρ ⋆[lsmul ℝ ℝ, μ] g) x₀ := by
  calc c = ∫ y, ρ y * c ∂μ := by rw [integral_mul_const, hρ1, one_mul]
    _ ≤ (ρ ⋆[lsmul ℝ ℝ, μ] g) x₀ := by
      rw [convolution_def]
      refine integral_mono_ae ((integrable_of_integral_eq_one hρ1).mul_const c) hg.integrable ?_
      filter_upwards [h] with y hy
      by_cases hy0 : ρ y = 0
      · simp [hy0]
      have hy' : y ∈ ball (0 : G) R := hρs hy0
      rw [mem_ball_zero_iff] at hy'
      exact mul_le_mul_of_nonneg_left (hy (by simpa [dist_eq_norm] using hy')) (hρ0 y)

/-- **Upper bounds survive mollification**, in the form used by the variants below. If `ρ` is a
nonnegative kernel of integral `1` supported in `ball 0 R` and, for `μ`-almost every `y`,
`g (x₀ - y) ≤ c` whenever `x₀ - y ∈ ball x₀ R`, then `(ρ ⋆ g) x₀ ≤ c`. -/
theorem convolution_lsmul_le_of_ae_sub_le (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1) (hg : ConvolutionExistsAt ρ g x₀ (lsmul ℝ ℝ) μ)
    (h : ∀ᵐ y ∂μ, x₀ - y ∈ ball x₀ R → g (x₀ - y) ≤ c) : (ρ ⋆[lsmul ℝ ℝ, μ] g) x₀ ≤ c := by
  have hneg : (ρ ⋆[lsmul ℝ ℝ, μ] fun y ↦ -g y) x₀ = -(ρ ⋆[lsmul ℝ ℝ, μ] g) x₀ := by
    simp [convolution_def, integral_neg]
  have := le_convolution_lsmul_of_ae_le_sub (c := -c) (g := fun y ↦ -g y) hρs hρ0 hρ1
    (by simpa [ConvolutionExistsAt] using hg.integrable.neg)
    (h.mono fun y hy hyb ↦ neg_le_neg (hy hyb))
  linarith

/-- **Lower bounds survive mollification.** If `ρ` is a nonnegative kernel of integral `1`
supported in `ball 0 R` and `c ≤ g` on `ball x₀ R`, then `c ≤ (ρ ⋆ g) x₀`. -/
theorem le_convolution_lsmul_of_forall_le (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1) (hg : ConvolutionExistsAt ρ g x₀ (lsmul ℝ ℝ) μ)
    (h : ∀ y ∈ ball x₀ R, c ≤ g y) : c ≤ (ρ ⋆[lsmul ℝ ℝ, μ] g) x₀ :=
  le_convolution_lsmul_of_ae_le_sub hρs hρ0 hρ1 hg (ae_of_all _ fun y ↦ h (x₀ - y))

/-- **Upper bounds survive mollification.** If `ρ` is a nonnegative kernel of integral `1`
supported in `ball 0 R` and `g ≤ c` on `ball x₀ R`, then `(ρ ⋆ g) x₀ ≤ c`. -/
theorem convolution_lsmul_le_of_forall_le (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1) (hg : ConvolutionExistsAt ρ g x₀ (lsmul ℝ ℝ) μ)
    (h : ∀ y ∈ ball x₀ R, g y ≤ c) : (ρ ⋆[lsmul ℝ ℝ, μ] g) x₀ ≤ c :=
  convolution_lsmul_le_of_ae_sub_le hρs hρ0 hρ1 hg (ae_of_all _ fun y ↦ h (x₀ - y))

/-- **Almost-everywhere lower bounds survive mollification.** If `ρ` is a nonnegative kernel of
integral `1` supported in `ball 0 R` and `c ≤ g` almost everywhere on `ball x₀ R`, then
`c ≤ (ρ ⋆ g) x₀`. -/
theorem le_convolution_lsmul_of_ae_le [MeasurableAdd G] [MeasurableNeg G]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1) (hg : ConvolutionExistsAt ρ g x₀ (lsmul ℝ ℝ) μ)
    (h : ∀ᵐ y ∂μ, y ∈ ball x₀ R → c ≤ g y) : c ≤ (ρ ⋆[lsmul ℝ ℝ, μ] g) x₀ :=
  le_convolution_lsmul_of_ae_le_sub hρs hρ0 hρ1 hg
    ((μ.measurePreserving_sub_left x₀).quasiMeasurePreserving.ae h)

/-- **Almost-everywhere upper bounds survive mollification.** If `ρ` is a nonnegative kernel of
integral `1` supported in `ball 0 R` and `g ≤ c` almost everywhere on `ball x₀ R`, then
`(ρ ⋆ g) x₀ ≤ c`. -/
theorem convolution_lsmul_le_of_ae_le [MeasurableAdd G] [MeasurableNeg G]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1) (hg : ConvolutionExistsAt ρ g x₀ (lsmul ℝ ℝ) μ)
    (h : ∀ᵐ y ∂μ, y ∈ ball x₀ R → g y ≤ c) : (ρ ⋆[lsmul ℝ ℝ, μ] g) x₀ ≤ c :=
  convolution_lsmul_le_of_ae_sub_le hρs hρ0 hρ1 hg
    ((μ.measurePreserving_sub_left x₀).quasiMeasurePreserving.ae h)

/-- **Sup-norm bounds survive mollification.** If `ρ` is a nonnegative kernel of integral `1`
supported in `ball 0 R` and `‖f‖ ≤ M` on `ball x₀ R`, then `‖(ρ ⋆ f) x₀‖ ≤ M`. -/
theorem norm_convolution_lsmul_le_of_forall_norm_le {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {f : G → E'} {M : ℝ}
    (hρs : Function.support ρ ⊆ ball 0 R) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1)
    (h : ∀ y ∈ ball x₀ R, ‖f y‖ ≤ M) :
    ‖(ρ ⋆[lsmul ℝ ℝ, μ] f) x₀‖ ≤ M := by
  have hρi : Integrable ρ μ := Integrable.of_integral_ne_zero (by simp [hρ1])
  have hint : Integrable (fun y ↦ ρ y * M) μ := hρi.mul_const M
  have := norm_integral_le_of_norm_le (f := fun y ↦ lsmul ℝ ℝ (ρ y) (f (x₀ - y))) hint
    (Filter.Eventually.of_forall fun y ↦ ?_)
  · simpa [convolution_def, integral_mul_const, hρ1] using this
  · by_cases hy : ρ y = 0
    · simp [hy]
    · have hy' : y ∈ ball (0 : G) R := hρs (Function.mem_support.2 hy)
      rw [mem_ball_zero_iff] at hy'
      have := h (x₀ - y) (by simpa [dist_eq_norm, norm_sub_rev] using hy')
      simpa [norm_smul, abs_of_nonneg (hρ0 y)] using mul_le_mul_of_nonneg_left this (hρ0 y)

variable {ι : Type*} {l : Filter ι} {ρ : ι → G → ℝ}

/-- **Mollification and lower semicontinuity.** Let `ρ i` be nonnegative kernels of integral `1`
whose supports shrink to `0`. If `g` is lower semicontinuous at `x₀`, then every `c < g x₀` is
eventually below `(ρ i ⋆ g) x₀`. -/
theorem eventually_lt_convolution_lsmul_of_lowerSemicontinuousAt
    (hρ0 : ∀ᶠ i in l, ∀ y, 0 ≤ ρ i y) (hρ1 : ∀ᶠ i in l, ∫ y, ρ i y ∂μ = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets)
    (hg : ∀ᶠ i in l, ConvolutionExistsAt (ρ i) g x₀ (lsmul ℝ ℝ) μ)
    (hgx : LowerSemicontinuousAt g x₀) (hc : c < g x₀) :
    ∀ᶠ i in l, c < (ρ i ⋆[lsmul ℝ ℝ, μ] g) x₀ := by
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (hgx c' hc')
  filter_upwards [hρ0, hρ1, hg, tendsto_smallSets_iff.1 hρs _ (ball_mem_nhds 0 hr)]
    with i h0 h1 hgi hsi
  exact hcc'.trans_le (le_convolution_lsmul_of_forall_le hsi h0 h1 hgi fun y hy ↦ (hrs hy).le)

/-- **Mollification and upper semicontinuity.** Let `ρ i` be nonnegative kernels of integral `1`
whose supports shrink to `0`. If `g` is upper semicontinuous at `x₀`, then every `c > g x₀` is
eventually above `(ρ i ⋆ g) x₀`. -/
theorem eventually_convolution_lsmul_lt_of_upperSemicontinuousAt
    (hρ0 : ∀ᶠ i in l, ∀ y, 0 ≤ ρ i y) (hρ1 : ∀ᶠ i in l, ∫ y, ρ i y ∂μ = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets)
    (hg : ∀ᶠ i in l, ConvolutionExistsAt (ρ i) g x₀ (lsmul ℝ ℝ) μ)
    (hgx : UpperSemicontinuousAt g x₀) (hc : g x₀ < c) :
    ∀ᶠ i in l, (ρ i ⋆[lsmul ℝ ℝ, μ] g) x₀ < c := by
  obtain ⟨c', hc', hcc'⟩ := exists_between hc
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (hgx c' hc')
  filter_upwards [hρ0, hρ1, hg, tendsto_smallSets_iff.1 hρs _ (ball_mem_nhds 0 hr)]
    with i h0 h1 hgi hsi
  exact (convolution_lsmul_le_of_forall_le hsi h0 h1 hgi fun y hy ↦ (hrs hy).le).trans_lt hcc'

/-- **Mollification and lower semicontinuity, in the limit.** Let `ρ i` be nonnegative kernels of
integral `1` whose supports shrink to `0`. If `g` is lower semicontinuous at `x₀`, then
`min ((ρ i ⋆ g) x₀) (g x₀)` tends to `g x₀`. -/
theorem tendsto_min_convolution_lsmul_of_lowerSemicontinuousAt
    (hρ0 : ∀ᶠ i in l, ∀ y, 0 ≤ ρ i y) (hρ1 : ∀ᶠ i in l, ∫ y, ρ i y ∂μ = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets)
    (hg : ∀ᶠ i in l, ConvolutionExistsAt (ρ i) g x₀ (lsmul ℝ ℝ) μ)
    (hgx : LowerSemicontinuousAt g x₀) :
    Tendsto (fun i ↦ min ((ρ i ⋆[lsmul ℝ ℝ, μ] g) x₀) (g x₀)) l (𝓝 (g x₀)) :=
  tendsto_order.2 ⟨fun _ hc ↦ (eventually_lt_convolution_lsmul_of_lowerSemicontinuousAt hρ0 hρ1
    hρs hg hgx hc).mono fun _ hi ↦ lt_min hi hc,
    fun _ hc ↦ .of_forall fun _ ↦ (min_le_right _ _).trans_lt hc⟩

/-- **Mollification and upper semicontinuity, in the limit.** Let `ρ i` be nonnegative kernels of
integral `1` whose supports shrink to `0`. If `g` is upper semicontinuous at `x₀`, then
`max ((ρ i ⋆ g) x₀) (g x₀)` tends to `g x₀`. -/
theorem tendsto_max_convolution_lsmul_of_upperSemicontinuousAt
    (hρ0 : ∀ᶠ i in l, ∀ y, 0 ≤ ρ i y) (hρ1 : ∀ᶠ i in l, ∫ y, ρ i y ∂μ = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets)
    (hg : ∀ᶠ i in l, ConvolutionExistsAt (ρ i) g x₀ (lsmul ℝ ℝ) μ)
    (hgx : UpperSemicontinuousAt g x₀) :
    Tendsto (fun i ↦ max ((ρ i ⋆[lsmul ℝ ℝ, μ] g) x₀) (g x₀)) l (𝓝 (g x₀)) :=
  tendsto_order.2 ⟨fun _ hc ↦ .of_forall fun _ ↦ hc.trans_le (le_max_right _ _),
    fun _ hc ↦ (eventually_convolution_lsmul_lt_of_upperSemicontinuousAt hρ0 hρ1 hρs hg hgx
      hc).mono fun _ hi ↦ max_lt hi hc⟩

end OneSided

section Support

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- A convolution at `x` sees `g` only at the points `x - t` with `t` in the support of the
kernel `f`, so `g` may be replaced by its indicator on any set containing all of them. -/
theorem convolution_indicator_eq_of_forall_sub_mem [Sub G] [MeasurableSpace G] {μ : Measure G}
    (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'} {s : Set G} {x : G}
    (h : ∀ t ∈ Function.support f, x - t ∈ s) :
    (f ⋆[L, μ] s.indicator g) x = (f ⋆[L, μ] g) x := by
  simp only [convolution_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : f t = 0
  · simp [ht]
  · simp only [Set.indicator_of_mem (h t ht)]

open Metric Set in
/-- **Cutting off a function locally integrable on an open set.** Let `f` have compact support and
`g` be locally integrable on the open set `U`, with `x - t ∈ U` for every `t` in the support of
`f`. Then for some `δ`, the indicator of `g` on the closed `δ`-neighbourhood `K` of
`x - tsupport f` is locally integrable, and replacing `g` by it changes `f ⋆ g` nowhere near
`x`. -/
theorem _root_.HasCompactSupport.exists_convolution_eventuallyEq_indicator_cthickening
    [NormedAddCommGroup G] [ProperSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ : Measure G} (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'} (hfc : HasCompactSupport f)
    {U : Set G} (hU : IsOpen U) (hg : LocallyIntegrableOn g U μ) {x : G}
    (hx : ∀ t ∈ tsupport f, x - t ∈ U) :
    ∃ δ, LocallyIntegrable ((cthickening δ ((x - ·) '' tsupport f)).indicator g) μ ∧
      f ⋆[L, μ] g =ᶠ[nhds x] f ⋆[L, μ] (cthickening δ ((x - ·) '' tsupport f)).indicator g := by
  -- The reflected translate `x - tsupport f` has a compact neighbourhood in `U`.
  have hK₀ : IsCompact ((x - ·) '' tsupport f) :=
    hfc.isCompact.image (continuous_const.sub continuous_id)
  obtain ⟨δ, hδ, hδU⟩ := hK₀.exists_cthickening_subset_open hU (image_subset_iff.2 hx)
  refine ⟨δ, ((integrable_indicator_iff hK₀.cthickening.measurableSet).2
    (hg.integrableOn_compact_subset hδU hK₀.cthickening)).locallyIntegrable, ?_⟩
  filter_upwards [ball_mem_nhds x hδ] with z hz
  exact (convolution_indicator_eq_of_forall_sub_mem _ fun t ht ↦
    mem_cthickening_of_dist_le (z - t) (x - t) δ ((x - ·) '' tsupport f)
      ⟨t, subset_tsupport _ ht, rfl⟩ (by rw [dist_sub_right]; exact (mem_ball.1 hz).le)).symm

/-- If the kernel `f` is supported in `ball 0 δ`, then `f ⋆ g` is supported in the closed
`δ`-neighbourhood of the support of `g`. -/
theorem support_convolution_subset_cthickening [SeminormedAddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'} {δ : ℝ}
    (hf : Function.support f ⊆ ball 0 δ) :
    Function.support (f ⋆[L, μ] g) ⊆ cthickening δ (tsupport g) := by
  rintro _ hx
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset L hx
  refine mem_cthickening_of_dist_le _ b δ _ (subset_tsupport _ hb) ?_
  simpa [dist_eq_norm] using (mem_ball_zero_iff.1 (hf ha)).le

/-- If the kernel `f` is supported in `ball 0 δ`, then the topological support of `f ⋆ g` lies in
the closed `δ`-neighbourhood of the support of `g`. -/
theorem tsupport_convolution_subset_cthickening [SeminormedAddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'} {δ : ℝ}
    (hf : Function.support f ⊆ ball 0 δ) :
    tsupport (f ⋆[L, μ] g) ⊆ cthickening δ (tsupport g) :=
  closure_minimal (support_convolution_subset_cthickening L hf) isClosed_cthickening

/-- If `f` is supported in `closedBall 0 s` and `g` in `closedBall 0 t`, then `f ⋆ g` is supported
in `closedBall 0 (s + t)`. -/
theorem support_convolution_subset_closedBall [SeminormedAddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'} {s t : ℝ}
    (hf : Function.support f ⊆ closedBall 0 s) (hg : Function.support g ⊆ closedBall 0 t) :
    Function.support (f ⋆[L, μ] g) ⊆ closedBall 0 (s + t) := by
  rintro _ hx
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset L hx
  exact mem_closedBall_zero_iff.2 <| (norm_add_le a b).trans <|
    add_le_add (mem_closedBall_zero_iff.1 (hf ha)) (mem_closedBall_zero_iff.1 (hg hb))

/-- If `f` is supported in `ball 0 s` and `g` in `ball 0 t`, then `f ⋆ g` is supported in
`ball 0 (s + t)`. -/
theorem support_convolution_subset_ball [SeminormedAddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'} {s t : ℝ}
    (hf : Function.support f ⊆ ball 0 s) (hg : Function.support g ⊆ ball 0 t) :
    Function.support (f ⋆[L, μ] g) ⊆ ball 0 (s + t) := by
  rintro _ hx
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset L hx
  exact mem_ball_zero_iff.2 <| (norm_add_le a b).trans_lt <|
    add_lt_add (mem_ball_zero_iff.1 (hf ha)) (mem_ball_zero_iff.1 (hg hb))

section Indicator

variable [Sub G] (L : E →L[𝕜] E' →L[𝕜] F) {K : G → E} {f : G → E'} {s : Set G} {x : G}

omit [NormedSpace ℝ F] in
/-- The integrand of a convolution at `x` sees the kernel `K` only at the points `t` with
`x - t` in the support of `f`, so `K` may be replaced by its indicator on any set containing all
of them. -/
private theorem indicator_convolution_integrand_eq (h : ∀ t, x - t ∈ Function.support f → t ∈ s) :
    (fun t ↦ L (s.indicator K t) (f (x - t))) = fun t ↦ L (K t) (f (x - t)) := by
  funext t
  by_cases ht : f (x - t) = 0
  · simp [ht]
  · rw [Set.indicator_of_mem (h t ht)]

variable [MeasurableSpace G] {μ : Measure G}

/-- A convolution at `x` sees the kernel `K` only at the points `t` with `x - t` in the support of
`f`, so `K` may be replaced by its indicator on any set containing all of them. -/
theorem indicator_convolution_eq_of_forall_sub_mem
    (h : ∀ t, x - t ∈ Function.support f → t ∈ s) :
    (s.indicator K ⋆[L, μ] f) x = (K ⋆[L, μ] f) x := by
  simp only [convolution_def, indicator_convolution_integrand_eq L h]

omit [NormedSpace ℝ F] in
/-- The convolution of `K` and `f` exists at `x` exactly when that of the indicator of `K` on a set
containing every `t` with `x - t` in the support of `f` does. -/
theorem convolutionExistsAt_indicator_iff_of_forall_sub_mem
    (h : ∀ t, x - t ∈ Function.support f → t ∈ s) :
    ConvolutionExistsAt (s.indicator K) f x L μ ↔ ConvolutionExistsAt K f x L μ := by
  simp only [ConvolutionExistsAt, indicator_convolution_integrand_eq L h]

end Indicator

end Support

section Fubini

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] {μ : Measure G}

/-- **Pairing a convolution with a test function.** For a continuous compactly supported `ψ`, an
integrable compactly supported kernel `ρ` and a function `u` locally integrable on a set `s`
containing `tsupport ψ - tsupport ρ`, Fubini gives
`∫ ψ (ρ ⋆ u) = ∫ ρ(t) (∫ ψ(x) u(x - t) dx) dt`. -/
theorem integral_mul_convolution_eq_integral_mul_integral_comp_sub [SFinite μ]
    [μ.IsAddRightInvariant] {ψ ρ u : G → ℝ} {s : Set G} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hρ : Integrable ρ μ) (hρc : HasCompactSupport ρ)
    (hu : LocallyIntegrableOn u s μ) (hs : ∀ t ∈ tsupport ρ, ∀ x ∈ tsupport ψ, x - t ∈ s) :
    ∫ x, ψ x * (ρ ⋆[lsmul ℝ ℝ, μ] u) x ∂μ = ∫ t, ρ t * ∫ x, ψ x * u (x - t) ∂μ ∂μ := by
  -- Only the values of `u` on the compact set `K = tsupport ψ - tsupport ρ ⊆ s` enter either
  -- side, and `u` is integrable there.
  set K := (fun p : G × G ↦ p.1 - p.2) '' (tsupport ψ ×ˢ tsupport ρ)
  have hK : IsCompact K := (hψc.isCompact.prod hρc.isCompact).image (by fun_prop)
  have hKs : K ⊆ s := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact hs t ht x hx
  have hmem {x t : G} (hx : ψ x ≠ 0) (ht : ρ t ≠ 0) : x - t ∈ K :=
    Set.mem_image_of_mem _ (Set.mk_mem_prod (subset_tsupport _ hx) (subset_tsupport _ ht))
  have hw : Integrable (K.indicator u) μ :=
    (hu.integrableOn_compact_subset hKs hK).integrable_indicator hK.measurableSet
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  have hint : Integrable (fun p : G × G ↦ ψ p.1 * (ρ p.2 * K.indicator u (p.1 - p.2)))
      (μ.prod μ) :=
    (hρ.convolution_integrand (lsmul ℝ ℝ) hw).bdd_mul
      (hψ.comp continuous_fst).aestronglyMeasurable (.of_forall fun p ↦ hC p.1)
  calc ∫ x, ψ x * (ρ ⋆[lsmul ℝ ℝ, μ] u) x ∂μ
      = ∫ x, ∫ t, ψ x * (ρ t * K.indicator u (x - t)) ∂μ ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        by_cases hx : ψ x = 0
        · simp [hx]
        rw [← convolution_indicator_eq_of_forall_sub_mem _ fun t ht ↦ hmem hx ht]
        simp only [convolution_lsmul, smul_eq_mul, ← integral_const_mul]
    _ = ∫ t, ∫ x, ψ x * (ρ t * K.indicator u (x - t)) ∂μ ∂μ := integral_integral_swap hint
    _ = ∫ t, ρ t * ∫ x, ψ x * u (x - t) ∂μ ∂μ := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        by_cases hx : ψ x = 0
        · simp [hx]
        by_cases ht : ρ t = 0
        · simp [ht]
        rw [Set.indicator_of_mem (hmem hx ht), mul_left_comm]

/-- **Pairing a convolution with a test function, kernel inside.** For a continuous compactly
supported `ψ`, a locally integrable `K` and an integrable compactly supported `g`, Fubini gives
`∫ ψ (K ⋆ g) = ∫ g(t) (∫ ψ(x) K(x - t) dx) dt`, so the pairing moves onto the locally integrable
factor `K`. -/
theorem integral_mul_convolution_eq_integral_mul_integral_left_comp_sub [SFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant] {ψ K g : G → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hK : LocallyIntegrable K μ)
    (hg : Integrable g μ) (hgc : HasCompactSupport g) :
    ∫ x, ψ x * (K ⋆[lsmul ℝ ℝ, μ] g) x ∂μ = ∫ t, g t * ∫ x, ψ x * K (x - t) ∂μ ∂μ := by
  rw [convolution_symm (lsmul ℝ ℝ) (by ext; simp)]
  exact integral_mul_convolution_eq_integral_mul_integral_comp_sub hψ hψc hg hgc
    (hK.locallyIntegrableOn Set.univ) fun _ _ _ _ ↦ Set.mem_univ _

/-- For a bounded a.e.-strongly measurable `ψ` and integrable `ρ` and `u`, the function
`t ↦ ρ t * ∫ ψ(y + t) u(y) dy` pairing `u` with the translates of `ψ` is integrable. -/
theorem integrable_mul_integral_mul_comp_add [SFinite μ] [μ.IsAddRightInvariant] {ψ ρ u : G → ℝ}
    (hψ : AEStronglyMeasurable ψ μ) {C : ℝ} (hC : ∀ x, ‖ψ x‖ ≤ C) (hρ : Integrable ρ μ)
    (hu : Integrable u μ) :
    Integrable (fun t ↦ ρ t * ∫ y, ψ (y + t) * u y ∂μ) μ := by
  have hprod := (hρ.convolution_integrand (lsmul ℝ ℝ) hu).bdd_mul (hψ.comp_fst (ν := μ))
    (.of_forall fun p ↦ hC p.1)
  refine hprod.integral_prod_right.congr (.of_forall fun t ↦ ?_)
  have htr : ∫ x, ψ x * u (x - t) ∂μ = ∫ y, ψ (y + t) * u y ∂μ := by
    simpa using (integral_add_right_eq_self (μ := μ) (fun x ↦ ψ x * u (x - t)) t).symm
  simp only [lsmul_apply, smul_eq_mul]
  rw [← htr, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

/-- **Pairing a convolution with a test function, by translates.** For a continuous compactly
supported `ψ`, an integrable compactly supported kernel `ρ` and a locally integrable `u`, Fubini
gives `∫ ψ (ρ ⋆ u) = ∫ ρ(t) (∫ ψ(y + t) u(y) dy) dt`: the pairing with the convolution averages the
pairings of `u` with the translates of `ψ`. -/
theorem integral_mul_convolution_eq_integral_mul_integral_comp_add [SFinite μ]
    [μ.IsAddRightInvariant] {ψ ρ u : G → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hρ : Integrable ρ μ) (hρc : HasCompactSupport ρ) (hu : LocallyIntegrable u μ) :
    ∫ x, ψ x * (ρ ⋆[lsmul ℝ ℝ, μ] u) x ∂μ = ∫ t, ρ t * ∫ y, ψ (y + t) * u y ∂μ ∂μ := by
  rw [integral_mul_convolution_eq_integral_mul_integral_comp_sub hψ hψc hρ hρc
    (hu.locallyIntegrableOn Set.univ) fun _ _ _ _ ↦ Set.mem_univ _]
  refine integral_congr_ae (.of_forall fun t ↦ congrArg (ρ t * ·) ?_)
  simpa using (integral_add_right_eq_self (μ := μ) (fun x ↦ ψ x * u (x - t)) t).symm

omit [BorelSpace G] [SecondCountableTopology G] in
/-- The integrand of `ρ ⋆ f` against the indicator of a measurable set `s`, on the product `G × G`.
Its integral over the first factor at `t` is `ρ t` times the integral of `z ↦ f (z - t)` over
`s`. -/
private lemma integral_indicator_prod_convolution_integrand {s : Set G} (hs : MeasurableSet s)
    (ρ f : G → ℝ) (t : G) :
    ∫ z, (s ×ˢ Set.univ).indicator (fun q : G × G ↦ ρ q.2 * f (q.1 - q.2)) (z, t) ∂μ =
      ρ t * ∫ z in s, f (z - t) ∂μ := by
  have h : (fun z ↦ (s ×ˢ Set.univ).indicator (fun q : G × G ↦ ρ q.2 * f (q.1 - q.2))
      (z, t)) = s.indicator fun z ↦ ρ t * f (z - t) := by
    ext z
    by_cases hz : z ∈ s <;> simp [hz]
  rw [h, integral_indicator hs, integral_const_mul]

/-- The integrand of `ρ ⋆ f` against the indicator of a measurable set is integrable on
`G × G`. -/
private lemma integrable_indicator_prod_convolution_integrand [SFinite μ]
    [μ.IsAddRightInvariant] {ρ f : G → ℝ} (hρ : Integrable ρ μ) (hf : Integrable f μ) {s : Set G}
    (hs : MeasurableSet s) :
    Integrable ((s ×ˢ Set.univ).indicator fun q : G × G ↦ ρ q.2 * f (q.1 - q.2)) (μ.prod μ) := by
  simpa only [lsmul_apply, smul_eq_mul] using (hρ.convolution_integrand (lsmul ℝ ℝ) hf).indicator
    (hs.prod MeasurableSet.univ)

/-- For integrable `ρ` and `f` and a measurable set `s`, the function
`t ↦ ρ t * ∫_s f (z - t) dz` is integrable. -/
theorem integrable_mul_setIntegral_comp_sub [SFinite μ] [μ.IsAddRightInvariant] {ρ f : G → ℝ}
    (hρ : Integrable ρ μ) (hf : Integrable f μ) {s : Set G} (hs : MeasurableSet s) :
    Integrable (fun t ↦ ρ t * ∫ z in s, f (z - t) ∂μ) μ :=
  (integrable_indicator_prod_convolution_integrand hρ hf hs).integral_prod_right.congr
    (.of_forall (integral_indicator_prod_convolution_integrand hs ρ f))

/-- **Integrating a convolution over a set.** For integrable `ρ` and `f` and a measurable set `s`,
Fubini gives `∫_s (ρ ⋆ f) = ∫ ρ(t) (∫_s f (z - t) dz) dt`: integrating the convolution over `s`
averages the integrals of the translates of `f` over `s`. -/
theorem setIntegral_convolution_eq_integral_mul_setIntegral_comp_sub [SFinite μ]
    [μ.IsAddRightInvariant] {ρ f : G → ℝ} (hρ : Integrable ρ μ) (hf : Integrable f μ) {s : Set G}
    (hs : MeasurableSet s) :
    ∫ z in s, (ρ ⋆[lsmul ℝ ℝ, μ] f) z ∂μ = ∫ t, ρ t * ∫ z in s, f (z - t) ∂μ ∂μ := by
  have hF := integrable_indicator_prod_convolution_integrand hρ hf hs
  rw [← integral_indicator hs,
    ← funext (integral_indicator_prod_convolution_integrand (μ := μ) hs ρ f),
    ← integral_prod_symm _ hF, integral_prod _ hF]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ s <;> simp [hz, convolution_lsmul]

end Fubini

section BallIntegral

variable {G F : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Set

/-- The integral of `f` over `ball x r` is the convolution of `f` with the indicator of
`ball 0 r`, evaluated at `x`. -/
theorem setIntegral_ball_eq_convolution (f : G → F) (x : G) (r : ℝ) :
    ∫ y in ball x r, f y ∂μ =
      (f ⋆[(lsmul ℝ ℝ).flip, μ] (ball (0 : G) r).indicator fun _ ↦ (1 : ℝ)) x := by
  rw [convolution_def, ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ ball x r
  · have ht' : x - t ∈ ball (0 : G) r := by
      rwa [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
    simp [ht, ht']
  · have ht' : x - t ∉ ball (0 : G) r := by
      rwa [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
    simp [ht, ht']

/-- **Exchanging ball integrals.** Pairing a continuous compactly supported `φ` with the ball
integrals of an integrable compactly supported `g` is pairing `g` with the ball integrals of `φ`:
`∫ φ(x) (∫_{ball x r} g) dx = ∫ g(t) (∫_{ball t r} φ) dt`. -/
theorem integral_mul_setIntegral_ball_eq [SecondCountableTopology G] [IsLocallyFiniteMeasure μ]
    [μ.IsAddRightInvariant] {φ g : G → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hg : Integrable g μ) (hgc : HasCompactSupport g) (r : ℝ) :
    ∫ x, φ x * ∫ y in ball x r, g y ∂μ ∂μ = ∫ t, g t * ∫ x in ball t r, φ x ∂μ ∂μ := by
  set k := (ball (0 : G) r).indicator fun _ ↦ (1 : ℝ)
  have hkloc : LocallyIntegrableOn k univ μ :=
    ((locallyIntegrable_const 1).indicator measurableSet_ball).locallyIntegrableOn _
  -- For real functions, the flipped scalar multiplication is multiplication.
  have hflip : ((lsmul ℝ ℝ).flip : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) = lsmul ℝ ℝ := by
    ext
    simp
  simp only [setIntegral_ball_eq_convolution (μ := μ) g, setIntegral_ball_eq_convolution φ, hflip]
  rw [integral_mul_convolution_eq_integral_mul_integral_comp_sub hφ hφc hg hgc hkloc
    fun _ _ _ _ ↦ mem_univ _]
  -- The indicator of `ball 0 r` is even, so `∫ φ(x) k(x - t) dx = (φ ⋆ k)(t)`.
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [convolution_lsmul, smul_eq_mul, k]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [indicator, mem_ball_zero_iff, norm_sub_rev x t]

/-- The ball integrals of a continuous compactly supported function form a continuous function of
the centre. -/
theorem continuous_setIntegral_ball [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    [IsLocallyFiniteMeasure μ] {φ : G → F} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (r : ℝ) : Continuous fun t ↦ ∫ x in ball t r, φ x ∂μ := by
  simp only [setIntegral_ball_eq_convolution (μ := μ) φ]
  exact hφc.continuous_convolution_left _ hφ
    ((locallyIntegrable_const 1).indicator measurableSet_ball)

/-- The ball integrals of a compactly supported function form a compactly supported function of
the centre. -/
theorem hasCompactSupport_setIntegral_ball [ProperSpace G] {φ : G → F}
    (hφc : HasCompactSupport φ) (r : ℝ) :
    HasCompactSupport fun t ↦ ∫ x in ball t r, φ x ∂μ := by
  have hkc : HasCompactSupport ((ball (0 : G) r).indicator fun _ ↦ (1 : ℝ)) :=
    HasCompactSupport.intro (isCompact_closedBall 0 r)
      fun x hx ↦ indicator_of_notMem (fun h ↦ hx (ball_subset_closedBall h)) _
  simp only [setIntegral_ball_eq_convolution (μ := μ) φ]
  exact hφc.convolution _ hkc

/-- The ball integrals of an integrable function form an integrable function of the centre. -/
theorem integrable_setIntegral_ball [SFinite μ] [μ.IsAddRightInvariant]
    [IsFiniteMeasureOnCompacts μ] [ProperSpace G] {g : G → F} (hg : Integrable g μ) (r : ℝ) :
    Integrable (fun x ↦ ∫ y in ball x r, g y ∂μ) μ := by
  simp only [setIntegral_ball_eq_convolution (μ := μ) g]
  exact hg.integrable_convolution _
    ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)

end BallIntegral

section ZeroIntegral

section MeanZero

variable {𝕜 G F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup G]
  [MeasurableSpace G] [MeasurableAdd G] [MeasurableNeg G] {μ : Measure G}
  [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F]

/-- **Convolution with a function of integral zero**, along a bilinear map `L`. If
`‖K (x - t) - K x‖ ≤ Λ * ‖t‖` for almost every `t`, and if `g` and `t ↦ ‖t‖ ‖g t‖` are integrable
with `∫ g ∂μ = 0`, then `‖(K ⋆[L, μ] g) x‖ ≤ ‖L‖ * (Λ * ∫ t, ‖t‖ * ‖g t‖ ∂μ)`. -/
theorem norm_convolution_le_mul_integral_norm_mul_norm_of_integral_eq_zero {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedSpace 𝕜 E'] [CompleteSpace E'] (L : E →L[𝕜] E' →L[𝕜] F) {K : G → E} {g : G → E'}
    (hg : Integrable g μ) (hg1 : Integrable (fun t ↦ ‖t‖ * ‖g t‖) μ)
    (hg0 : ∫ y, g y ∂μ = 0) {Λ : ℝ} (x : G)
    (hK : ∀ᵐ t ∂μ, ‖K (x - t) - K x‖ ≤ Λ * ‖t‖) :
    ‖(K ⋆[L, μ] g) x‖ ≤ ‖L‖ * (Λ * ∫ t, ‖t‖ * ‖g t‖ ∂μ) := by
  -- Since `∫ g = 0`, subtracting `L (K x) (g t)` from the integrand does not change the integral.
  have h : ∫ t, (L (K (x - t)) (g t) - L (K x) (g t)) ∂μ = ∫ t, L (K (x - t)) (g t) ∂μ := by
    simpa only [AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass] using
      ContinuousLinearMap.integral_sub_comp_of_integral_eq_zero
        ((L (K x) : E' →+ F).toRealLinearMap (L (K x)).continuous) hg hg0
        fun t ↦ L (K (x - t)) (g t)
  rw [convolution_eq_swap, ← h]
  refine (norm_integral_le_of_norm_le ((hg1.const_mul Λ).const_mul ‖L‖)
    (hK.mono fun t ht ↦ ?_)).trans_eq (by simp only [integral_const_mul])
  calc ‖L (K (x - t)) (g t) - L (K x) (g t)‖
      = ‖L (K (x - t) - K x) (g t)‖ := by rw [L.map_sub₂]
    _ ≤ ‖L‖ * ‖K (x - t) - K x‖ * ‖g t‖ := L.le_opNorm₂ _ _
    _ ≤ ‖L‖ * (Λ * ‖t‖) * ‖g t‖ := by gcongr
    _ = ‖L‖ * (Λ * (‖t‖ * ‖g t‖)) := by ring

/-- **Convolution of a scalar kernel with a function of integral zero.** If
`‖K (x - t) - K x‖ ≤ Λ * ‖t‖` for almost every `t`, and if `g` and `t ↦ ‖t‖ ‖g t‖` are integrable
with `∫ g ∂μ = 0`, then `‖(K ⋆ g) x‖ ≤ Λ * ∫ t, ‖t‖ * ‖g t‖ ∂μ`. -/
theorem norm_convolution_lsmul_le_mul_integral_norm_mul_norm_of_integral_eq_zero
    {K : G → 𝕜} {g : G → F}
    (hg : Integrable g μ) (hg1 : Integrable (fun t ↦ ‖t‖ * ‖g t‖) μ)
    (hg0 : ∫ y, g y ∂μ = 0) {Λ : ℝ} (x : G)
    (hK : ∀ᵐ t ∂μ, ‖K (x - t) - K x‖ ≤ Λ * ‖t‖) :
    ‖(K ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] g) x‖ ≤ Λ * ∫ t, ‖t‖ * ‖g t‖ ∂μ := by
  have h0 : 0 ≤ Λ * ∫ t, ‖t‖ * ‖g t‖ ∂μ := by
    rw [← integral_const_mul]
    exact integral_nonneg_of_ae (hK.mono fun t ht ↦
      (mul_nonneg ((norm_nonneg _).trans ht) (norm_nonneg (g t))).trans_eq (mul_assoc _ _ _))
  by_cases hF : CompleteSpace F
  · exact (norm_convolution_le_mul_integral_norm_mul_norm_of_integral_eq_zero _ hg hg1 hg0 x
      hK).trans (mul_le_of_le_one_left h0 ContinuousLinearMap.opNorm_lsmul_le)
  · rwa [convolution_eq_zero_of_not_completeSpace hF, Pi.zero_apply, norm_zero]

end MeanZero

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [SeminormedAddGroup G]
  [MeasurableSpace G] {μ : Measure G}

/-- **Convolution with a kernel of integral zero.** If `f` is integrable with `∫ f = 0` and
supported in `ball 0 R`, and `g` stays within `w` of some `z₀` on `ball x₀ R`, then
`‖(f ⋆ g) x₀‖ ≤ ‖L‖ (∫ ‖f‖) w`. Only the oscillation of `g` near `x₀` enters, not its size:
applied to the derivatives of a mollifier, this bounds the derivatives of a mollification by the
local oscillation of the mollified function. -/
theorem norm_convolution_le_of_integral_eq_zero (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E}
    {g : G → E'} {x₀ : G} {z₀ : E'} {R w : ℝ} (hif : Integrable f μ)
    (hf0 : ∫ t, f t ∂μ = 0) (hf : Function.support f ⊆ Metric.ball 0 R)
    (hg : ∀ x ∈ Metric.ball x₀ R, dist (g x) z₀ ≤ w) :
    ‖(f ⋆[L, μ] g) x₀‖ ≤ (‖L‖ * ∫ t, ‖f t‖ ∂μ) * w := by
  rw [convolution_def]
  rw [← (((L.flip z₀ : E →+ F)).toRealLinearMap
    (L.flip z₀).continuous).integral_sub_comp_of_integral_eq_zero hif hf0
    (fun t ↦ L (f t) (g (x₀ - t)))]
  simp only [AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass,
    ContinuousLinearMap.flip_apply, ← map_sub]
  rw [← integral_const_mul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hif.norm.const_mul _).mul_const _) (.of_forall fun t ↦ ?_)
  by_cases ht : f t = 0
  · simp [ht]
  have hmem : x₀ - t ∈ Metric.ball x₀ R := by
    simpa [dist_comm _ x₀, dist_eq_norm_neg_add, sub_eq_add_neg] using hf ht
  exact L.le_of_opNorm₂_le_of_le le_rfl le_rfl ((dist_eq_norm _ _).symm.trans_le (hg _ hmem))

end ZeroIntegral

section Increments

variable {G F : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ψ : G → ℝ} {f : G → F}

/-- **Mollification moves a function by a weighted average of its increments.** If `ψ` is a
continuous compactly supported kernel of integral `1` and `f` is locally integrable, then
`‖f x - (ψ ⋆ f) x‖ₑ` is at most the `‖ψ (x - ·)‖ₑ`-weighted integral of `‖f x - f w‖ₑ`. -/
theorem enorm_sub_convolution_lsmul_le [CompleteSpace F] (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ x, ψ x ∂μ = 1) (hf : LocallyIntegrable f μ) (x : G) :
    ‖f x - (ψ ⋆[lsmul ℝ ℝ, μ] f) x‖ₑ ≤ ∫⁻ w, ‖ψ (x - w)‖ₑ * ‖f x - f w‖ₑ ∂μ := by
  have hint : Integrable (fun w ↦ ψ (x - w) • f w) μ :=
    (hψc.convolutionExists_left (lsmul ℝ ℝ) hψ hf x).integrable_swap
  have hψint : Integrable (fun w ↦ ψ (x - w)) μ :=
    (integrable_of_integral_eq_one hψ1).comp_sub_left x
  have h1 : ∫ w, ψ (x - w) ∂μ = 1 := by rw [integral_sub_left_eq_self ψ μ x, hψ1]
  have heq : f x - (ψ ⋆[lsmul ℝ ℝ, μ] f) x = ∫ w, ψ (x - w) • (f x - f w) ∂μ := by
    simp only [convolution_eq_swap, lsmul_apply, smul_sub]
    rw [integral_sub (hψint.smul_const (f x)) hint, integral_smul_const, h1, one_smul]
  rw [heq]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun w ↦ ?_))
  rw [eNorm_smul]

/-- **Increments of a mollification.** For a continuous compactly supported kernel `ψ` and a
locally integrable `f`, the increments of `ψ ⋆ f` are bounded by the `‖ψ‖ₑ`-weighted integral of
the increments of the translates of `f`. -/
theorem enorm_convolution_lsmul_sub_convolution_lsmul_le (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hf : LocallyIntegrable f μ) (x y : G) :
    ‖(ψ ⋆[lsmul ℝ ℝ, μ] f) x - (ψ ⋆[lsmul ℝ ℝ, μ] f) y‖ₑ ≤
      ∫⁻ z, ‖ψ z‖ₑ * ‖f (x - z) - f (y - z)‖ₑ ∂μ := by
  rw [convolution_def, convolution_def,
    ← integral_sub (hψc.convolutionExists_left (lsmul ℝ ℝ) hψ hf x)
      (hψc.convolutionExists_left (lsmul ℝ ℝ) hψ hf y)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun z ↦ ?_))
  simp only [lsmul_apply, ← smul_sub, eNorm_smul]

/-- **Mollification by a bounded kernel of small support.** If `ψ` is a continuous kernel of
integral `1` with `‖ψ‖ ≤ M`, vanishing off `closedBall 0 t`, and `f` is locally integrable, then
`‖f x - (ψ ⋆ f) x‖ₑ` is at most `M` times the integral of `‖f x - f w‖ₑ` over
`w ∈ closedBall x t`. -/
theorem enorm_sub_convolution_lsmul_le_mul_lintegral [CompleteSpace F] (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ x, ψ x ∂μ = 1) {t : ℝ}
    (hψt : Function.support ψ ⊆ closedBall 0 t) {M : ℝ} (hψM : ∀ x, ‖ψ x‖ ≤ M)
    (hf : LocallyIntegrable f μ) (x : G) :
    ‖f x - (ψ ⋆[lsmul ℝ ℝ, μ] f) x‖ₑ ≤
      ENNReal.ofReal M * ∫⁻ w in closedBall x t, ‖f x - f w‖ₑ ∂μ := by
  refine (enorm_sub_convolution_lsmul_le hψ hψc hψ1 hf x).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_closedBall]
  refine lintegral_mono fun w ↦ ?_
  by_cases hw : w ∈ closedBall x t
  · rw [Set.indicator_of_mem hw, ← ofReal_norm]
    gcongr
    exact hψM _
  · rw [Set.indicator_of_notMem hw]
    have h0 : ψ (x - w) = 0 := Function.notMem_support.1 fun h ↦ hw <| by
      simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hψt h
    simp [h0]

end Increments

section Reflection

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜] [AddGroup G] [MeasurableSpace G]
  [MeasurableNeg G] {μ : Measure G} [μ.IsNegInvariant] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- Convolving `g` with the reflection `t ↦ f (-t)` and evaluating at `0` gives the pairing
`∫ L (f t) (g t)`. -/
theorem convolution_comp_neg_apply_zero (L : E →L[𝕜] E' →L[𝕜] F) (f : G → E) (g : G → E') :
    ((fun t ↦ f (-t)) ⋆[L, μ] g) 0 = ∫ t, L (f t) (g t) ∂μ := by
  rw [convolution_def]
  simp_rw [zero_sub]
  exact integral_neg_eq_self (fun t ↦ L (f t) (g t)) μ

/-- Convolving `g` with the reflection `t ↦ f (-t)` of a scalar kernel and evaluating at `0`
gives the pairing `∫ f • g`. -/
theorem convolution_lsmul_comp_neg_apply_zero (f : G → 𝕜) (g : G → F) :
    ((fun t ↦ f (-t)) ⋆[lsmul 𝕜 𝕜, μ] g) 0 = ∫ t, f t • g t ∂μ :=
  convolution_comp_neg_apply_zero _ f g

end Reflection

section HalfLine

open Set

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- The product of two integrals over `(0, ∞)`, in the difference `u = s - r` of the two variables:
`∫ u, ∫_{r > 0, u + r > 0} L (f r) (g (u + r)) dr du = L (∫_{r > 0} f r dr) (∫_{s > 0} g s ds)`.
(Compare `MeasureTheory.integral_posConvolution`, which uses the sum `r + s`.) -/
theorem integral_integral_Ioi_comp_add (L : E →L[ℝ] E' →L[ℝ] F) {f : ℝ → E} {g : ℝ → E'}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    ∫ u, ∫ r in Ioi (max 0 (-u)), L (f r) (g (u + r)) =
      L (∫ r in Ioi 0, f r) (∫ s in Ioi 0, g s) := by
  have h := integral_convolution (μ := volume) (ν := volume) L
    ((integrable_indicator_iff measurableSet_Ioi).2 hf).comp_neg
    ((integrable_indicator_iff measurableSet_Ioi).2 hg)
  rw [integral_neg_eq_self fun r ↦ (Ioi (0 : ℝ)).indicator f r,
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi] at h
  rw [← h]
  refine (integral_congr_ae (.of_forall fun u ↦ ?_)).symm
  simp only [convolution_def]
  rw [← integral_neg_eq_self, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  by_cases hr : 0 < r <;> by_cases hu : 0 < u + r <;>
    simp [hr, hu, neg_lt_iff_pos_add']

end HalfLine

section Prod

variable {𝕜 G Ω E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedSpace ℝ F] [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] [MeasurableSpace Ω] {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
  {P : Measure Ω} [SFinite P]

/-- The convolution in the first variable, `(x, ω) ↦ (f ⋆ u(·, ω)) x`, of an almost everywhere
strongly measurable function `u` on a product `μ.prod P` with an almost everywhere strongly
measurable kernel `f` is almost everywhere strongly measurable. -/
theorem AEStronglyMeasurable.convolution_fst (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E}
    (hf : AEStronglyMeasurable f μ) {u : G × Ω → E'} (hu : AEStronglyMeasurable u (μ.prod P)) :
    AEStronglyMeasurable (fun z => (f ⋆[L, μ] fun x => u (x, z.2)) z.1) (μ.prod P) :=
  (L.aestronglyMeasurable_comp₂ hf.comp_snd hu.comp_sub_fst_prod).integral_prod_right'

end Prod

section Dilation

variable {𝕜 E V : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  [IsScalarTower ℝ 𝕜 V]

/-- **Mollifying with a dilated kernel.** For `ε > 0`, the convolution of `f` with the dilation
`y ↦ ε⁻ⁿ • k (ε⁻¹ • y)` of a kernel `k` is the average of `z ↦ f (x - ε • z)` against `k`. -/
theorem convolution_dilation_eq_integral {ε : ℝ} (hε : 0 < ε) (k : E → 𝕜) (f : E → V)
    (x : E) :
    ((fun y ↦ (ε ^ Module.finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x =
      ∫ z, k z • f (x - ε • z) ∂μ := by
  rw [convolution_lsmul]
  exact TauCeti.integral_comp_inv_smul_smul hε k fun y ↦ f (x - y)

/-- **Existence of mollifications by a dilated kernel.** For `ε > 0`, the convolution of `f`
with the dilation `y ↦ ε⁻ⁿ • k (ε⁻¹ • y)` of a kernel `k` exists at `x` exactly when
`z ↦ k z • f (x - ε • z)` is integrable. -/
theorem convolutionExistsAt_dilation_iff {ε : ℝ} (hε : 0 < ε) (k : E → 𝕜) (f : E → V) (x : E) :
    ConvolutionExistsAt (fun y ↦ (ε ^ Module.finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) f x (lsmul 𝕜 𝕜) μ ↔
      Integrable (fun z ↦ k z • f (x - ε • z)) μ := by
  -- Substitute `y = ε • z`.
  rw [ConvolutionExistsAt, ← integrable_comp_smul_iff μ _ hε.ne']
  simp only [lsmul_apply, inv_smul_smul₀ hε.ne', smul_assoc]
  exact integrable_smul_iff (inv_ne_zero (pow_ne_zero _ hε.ne')) _

end Dilation

end MeasureTheory

namespace Function.Even

open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : E → ℝ}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Mollifying with a dilated even kernel.** For `ε > 0`, the convolution of `f` with the
dilation `y ↦ ε⁻ⁿ ρ (ε⁻¹ • y)` of an even kernel `ρ` is the average of `z ↦ f (x + ε • z)`
against `ρ`. This is `MeasureTheory.convolution_dilation_eq_integral` after `z ↦ -z`. -/
theorem convolution_dilation_eq_integral (hρ : ρ.Even) {ε : ℝ} (hε : 0 < ε) (f : E → F)
    (x : E) :
    ((fun y ↦ (ε ^ Module.finrank ℝ E)⁻¹ • ρ (ε⁻¹ • y)) ⋆[lsmul ℝ ℝ, μ] f) x =
      ∫ z, ρ z • f (x + ε • z) ∂μ := by
  rw [MeasureTheory.convolution_dilation_eq_integral hε, ← integral_neg_eq_self]
  simp [hρ _, sub_eq_add_neg]

/-- **Existence of mollifications by a dilated even kernel.** For `ε > 0`, the convolution of `f`
with the dilation `y ↦ ε⁻ⁿ ρ (ε⁻¹ • y)` of an even kernel `ρ` exists at `x` exactly when
`z ↦ ρ z • f (x + ε • z)` is integrable. This is `MeasureTheory.convolutionExistsAt_dilation_iff`
after `z ↦ -z`. -/
theorem convolutionExistsAt_dilation_iff (hρ : ρ.Even) {ε : ℝ} (hε : 0 < ε) (f : E → F)
    (x : E) :
    ConvolutionExistsAt (fun y ↦ (ε ^ Module.finrank ℝ E)⁻¹ • ρ (ε⁻¹ • y)) f x (lsmul ℝ ℝ) μ ↔
      Integrable (fun z ↦ ρ z • f (x + ε • z)) μ := by
  -- Substitute `z ↦ -z` and use that `ρ` is even.
  rw [MeasureTheory.convolutionExistsAt_dilation_iff hε, ← integrable_comp_smul_iff μ _
    (neg_ne_zero.2 one_ne_zero)]
  simp [hρ _, sub_eq_add_neg]

end Function.Even
