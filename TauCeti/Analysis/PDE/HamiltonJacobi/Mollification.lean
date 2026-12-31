/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Calculus.Hadamard.Divergence
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.SpaceTime
import TauCeti.Analysis.Calculus.Gradient

/-!
# Spacetime mollification of semiconcave Hamilton–Jacobi solutions

Let `u : ℝ → E → ℝ` be locally integrable on `ℝ × E`, where `E` is a finite-dimensional real normed
space, and let `uᵋ = φ ⋆ u` be its convolution with a normalized smooth bump `φ` on `ℝ × E` of outer
radius `ε`. For the weak solutions of the Hamilton–Jacobi equation, `u s` is semiconcave with
constant `C (1 + s⁻¹)`, `C ≥ 0`. For `t > 2 ε` the times sampled by the kernel satisfy `s > t / 2`,
so the slice `uᵋ (t, ·)` is semiconcave with constant `2 C (1 + t⁻¹)`, and its second derivative is
at most `2 C (1 + t⁻¹)`. This is estimate (43) in Evans's proof of the uniqueness of semiconcave
weak solutions, bounding the spatial Hessian of the mollified solutions uniformly in `ε`.

For two such solutions `u`, `v` whose slices are also `K`-Lipschitz, and a `C²` Hamiltonian `H`,
convex near the closed ball of radius `K` and with `ΔH ≤ M` there, the field
`bᵋ = ∫₀¹ ∇H(∇vᵋ + r (∇uᵋ - ∇vᵋ)) dr` (Evans's (44)) then has divergence at most
`2 C M (1 + t⁻¹)` (Evans's (46)), by `ConvexOn.trace_fderiv_toDual_symm_hadamardFactor_le`. It
approximates the drift `b = ∫₀¹ ∇H(∇v + r (∇u - ∇v)) dr` of the transport equation satisfied by
`w = u - v`, with the gradients replaced by mollified ones: `w` satisfies the transport equation
with drift `bᵋ` only up to the residual `(bᵋ - b) · ∇w`, which tends to `0` almost everywhere as
`ε → 0`.

The general slicewise transfer lemmas (second differences, constant-modulus semiconcavity,
spatial Hessian bounds, Lipschitz bounds, and the gradient bound (41),
`ContDiffBump.norm_gradient_curry_normed_convolution_le`) live in
`TauCeti.Analysis.Calculus.BumpFunction.SpaceTime`.

## Main statements

* `ContDiffBump.strongConcaveOn_curry_normed_convolution_of_mul_one_add_inv`: Evans's constant
  `2 C (1 + t⁻¹)` for `t > 2 ε`.
* `ContDiffBump.fderiv_fderiv_curry_normed_convolution_le_of_mul_one_add_inv`: the spatial Hessian
  bound (43).
* `ContDiffBump.trace_fderiv_toDual_symm_hadamardFactor_le_of_mul_one_add_inv`: the divergence
  bound (46) for the mollified drift.

## Provenance

Adapted from `HamiltonJacobi.Weak.semiconcavity_factor_le`,
`second_difference_convolution_spatial_le` and `hessian_convolution_spatial_le` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/HamiltonJacobi/Weak/Mollification.lean`, Apache-2.0. Here the functions are families
`u : ℝ → E → ℝ` with time first, semiconcavity is `StrongConcaveOn univ (-C)` and is assumed only
for the times the kernel samples, `uncurry u` is assumed only `LocallyIntegrable`, and the Hessian
bound uses `ContDiffBump.fderiv_fderiv_curry_normed_convolution_le`. The divergence bound is adapted
from `HamiltonJacobi.Weak.exists_trace_fderiv_mollifiedDrift_le`
(`PDE/Hyperbolic/HamiltonJacobi/Weak/Divergence.lean`); it has an explicit constant in terms of a
bound on `ΔH`, writes the drift as the Riesz representative of `hadamardFactor`, and assumes the
semiconcavity and Lipschitz bounds only for the times the kernel samples.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §3.3.3(b), proof of Theorem 7, step 3, (43)–(46).
-/

public section

noncomputable section

open Set Function MeasureTheory ContinuousLinearMap
open scoped Convolution NNReal

/-- For `s ∈ (t - ε, t + ε)` and `t > 2 ε`, we have `C (1 + s⁻¹) ≤ 2 C (1 + t⁻¹)`. -/
private theorem mul_one_add_inv_le {C s ε t : ℝ} (hC : 0 ≤ C) (ht : 2 * ε < t)
    (hs : s ∈ Ioo (t - ε) (t + ε)) :
    C * (1 + s⁻¹) ≤ 2 * C * (1 + t⁻¹) := by
  have ht₀ : 0 < t := by linarith [hs.1, hs.2]
  have hinv : s⁻¹ ≤ 2 * t⁻¹ := by
    rw [inv_le_comm₀ (by linarith [hs.1]) (by positivity), mul_inv, inv_inv]
    linarith [hs.1]
  nlinarith [mul_le_mul_of_nonneg_left hinv hC, inv_pos.2 ht₀]

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure (ℝ × E)} [μ.IsAddHaarMeasure]
  {u : ℝ → E → ℝ} {t : ℝ}

/-- **Evans's semiconcavity constant after mollification.** Let `C ≥ 0` and `t > 2 ε`, where `ε` is
the outer radius of the bump `φ`. If `uncurry u` is locally integrable and every slice `u s` with
`|s - t| < ε` is semiconcave with constant `C (1 + s⁻¹)`, then the slice at time `t` of the
mollification of `u` is semiconcave with constant `2 C (1 + t⁻¹)`. -/
theorem strongConcaveOn_curry_normed_convolution_of_mul_one_add_inv
    (φ : ContDiffBump (0 : ℝ × E)) (hu : LocallyIntegrable (uncurry u) μ) {C : ℝ} (hC : 0 ≤ C)
    (ht : 2 * φ.rOut < t)
    (h : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), StrongConcaveOn univ (-(C * (1 + s⁻¹))) (u s)) :
    StrongConcaveOn univ (-(2 * C * (1 + t⁻¹)))
      (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) t) :=
  φ.strongConcaveOn_curry_normed_convolution hu fun s hs ↦
    (h s hs).mono (neg_le_neg (mul_one_add_inv_le hC ht hs))

/-- **The spatial Hessian bound (43) of Evans.** Under the hypotheses of
`ContDiffBump.strongConcaveOn_curry_normed_convolution_of_mul_one_add_inv`, the second derivative
of the slice at time `t` of the mollification of `u` satisfies
`D²uᵋ (t, x) (v, v) ≤ 2 C (1 + t⁻¹) ‖v‖²`. -/
theorem fderiv_fderiv_curry_normed_convolution_le_of_mul_one_add_inv
    (φ : ContDiffBump (0 : ℝ × E)) (hu : LocallyIntegrable (uncurry u) μ) {C : ℝ} (hC : 0 ≤ C)
    (ht : 2 * φ.rOut < t)
    (h : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), StrongConcaveOn univ (-(C * (1 + s⁻¹))) (u s))
    (x v : E) :
    fderiv ℝ (fderiv ℝ (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) t)) x v v ≤
      2 * C * (1 + t⁻¹) * ‖v‖ ^ 2 :=
  φ.fderiv_fderiv_curry_normed_convolution_le hu
    (fun s hs ↦ (h s hs).mono (neg_le_neg (mul_one_add_inv_le hC ht hs))) x v

end ContDiffBump

namespace ContDiffBump

open InnerProductSpace Laplacian
open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure (ℝ × E)} [μ.IsAddHaarMeasure]

/-- **The divergence bound (46) of Evans for the mollified drift.** Let `H` be `C²`, convex on a
set `U` whose interior contains the closed ball of radius `K`, with `ΔH ≤ M` on that ball, let
`C ≥ 0` and `t > 2 ε`, where `ε` is the outer radius of the bump `φ`, and let `uᵋ`, `vᵋ` be the
mollifications of `u` and `v` by `φ`. If
`uncurry u` and `uncurry v` are continuous and every slice `u s`, `v s` with `|s - t| < ε` is
`K`-Lipschitz and semiconcave with constant `C (1 + s⁻¹)`, then the field
`bᵋ = ∫₀¹ ∇H(∇vᵋ + r (∇uᵋ - ∇vᵋ)) dr` built from the mollified gradients at time `t` satisfies
`div bᵋ ≤ 2 C M (1 + t⁻¹)`. The bound does not depend on `φ`. -/
theorem trace_fderiv_toDual_symm_hadamardFactor_le_of_mul_one_add_inv
    (φ : ContDiffBump (0 : ℝ × E)) {u v : ℝ → E → ℝ} (hu : Continuous (uncurry u))
    (hv : Continuous (uncurry v)) {K : ℝ≥0} {C t : ℝ} (hC : 0 ≤ C) (ht : 2 * φ.rOut < t)
    (huK : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), LipschitzWith K (u s))
    (hvK : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), LipschitzWith K (v s))
    (hus : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), StrongConcaveOn univ (-(C * (1 + s⁻¹))) (u s))
    (hvs : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut), StrongConcaveOn univ (-(C * (1 + s⁻¹))) (v s))
    {H : E → ℝ} {U : Set E} (hconv : ConvexOn ℝ U H)
    (hUK : Metric.closedBall (0 : E) K ⊆ interior U) (hH : ContDiff ℝ 2 H) {M : ℝ}
    (hM : ∀ z ∈ Metric.closedBall (0 : E) K, Δ H z ≤ M) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ (toDual ℝ E).symm (hadamardFactor H
      (∇ (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry v) t) y)
      (∇ (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) t) y))) x : E →ₗ[ℝ] E) ≤
      2 * C * (1 + t⁻¹) * M := by
  have ht₀ : 0 < t := by linarith [φ.rOut_pos]
  -- The two gradients are `C¹`, with one-sided Jacobian bounds and norms at most `K`.
  have hgrad {w : ℝ → E → ℝ} (hw : Continuous (uncurry w))
      (hws : ∀ s ∈ Ioo (t - φ.rOut) (t + φ.rOut),
        StrongConcaveOn univ (-(C * (1 + s⁻¹))) (w s)) :
      DifferentiableAt ℝ (∇ (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry w) t)) x ∧
      ∀ a, ⟪a, fderiv ℝ (∇ (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry w) t)) x a⟫_ℝ ≤
        2 * C * (1 + t⁻¹) * ‖a‖ ^ 2 := by
    have hs : ContDiff ℝ 2 (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry w) t) :=
      (φ.contDiff_normed_convolution hw.locallyIntegrable).comp
        (contDiff_const.prodMk contDiff_id)
    refine ⟨(hs.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x,
      fun a ↦ ?_⟩
    rw [real_inner_comm, TauCeti.inner_fderiv_gradient, iteratedFDeriv_two_apply]
    exact φ.fderiv_fderiv_curry_normed_convolution_le_of_mul_one_add_inv hw.locallyIntegrable hC
      ht hws x a
  obtain ⟨hPd, hPc⟩ := hgrad hu hus
  obtain ⟨hQd, hQc⟩ := hgrad hv hvs
  have hseg : segment ℝ (∇ (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry v) t) x)
      (∇ (curry (φ.normed μ ⋆[lsmul ℝ ℝ, μ] uncurry u) t) x) ⊆ Metric.closedBall 0 K :=
    (convex_closedBall _ _).segment_subset
      (by simpa using φ.norm_gradient_curry_normed_convolution_le hv hvK x)
      (by simpa using φ.norm_gradient_curry_normed_convolution_le hu huK x)
  exact hconv.trace_fderiv_toDual_symm_hadamardFactor_le hH hPd hQd (hseg.trans hUK)
    (by positivity) hPc hQc fun z hz ↦ hM z (hseg hz)

end ContDiffBump
