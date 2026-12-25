/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.SpaceTime

/-!
# Spacetime mollification of semiconcave Hamilton–Jacobi solutions

Let `u : ℝ → E → ℝ` be locally integrable on `ℝ × E`, where `E` is a finite-dimensional real normed
space, and let `uᵋ = φ ⋆ u` be its convolution with a normalized smooth bump `φ` on `ℝ × E` of outer
radius `ε`. For the weak solutions of the Hamilton–Jacobi equation, `u s` is semiconcave with
constant `C (1 + s⁻¹)`, `C ≥ 0`. For `t > 2 ε` the times sampled by the kernel satisfy `s > t / 2`,
so the slice `uᵋ (t, ·)` is semiconcave with constant `2 C (1 + t⁻¹)`, and its second derivative is
at most `2 C (1 + t⁻¹)`. This is estimate (43) in Evans's proof of the uniqueness of semiconcave
weak solutions, bounding the spatial Hessian of the mollified solutions uniformly in `ε`.

The general slicewise transfer lemmas (second differences, constant-modulus semiconcavity,
spatial Hessian bounds, Lipschitz bounds, and the gradient bound (41),
`ContDiffBump.norm_gradient_curry_normed_convolution_le`) live in
`TauCeti.Analysis.Calculus.BumpFunction.SpaceTime`.

## Main statements

* `ContDiffBump.strongConcaveOn_curry_normed_convolution_of_mul_one_add_inv`: Evans's constant
  `2 C (1 + t⁻¹)` for `t > 2 ε`.
* `ContDiffBump.fderiv_fderiv_curry_normed_convolution_le_of_mul_one_add_inv`: the spatial Hessian
  bound (43).

## Provenance

Adapted from `HamiltonJacobi.Weak.semiconcavity_factor_le`,
`second_difference_convolution_spatial_le` and `hessian_convolution_spatial_le` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/HamiltonJacobi/Weak/Mollification.lean`, Apache-2.0. Here the functions are families
`u : ℝ → E → ℝ` with time first, semiconcavity is `StrongConcaveOn univ (-C)` and is assumed only
for the times the kernel samples, `uncurry u` is assumed only `LocallyIntegrable`, and the Hessian
bound uses `ContDiffBump.fderiv_fderiv_curry_normed_convolution_le`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §3.3.3(b), proof of Theorem 7, step 3, (43).
-/

public section

noncomputable section

open Set Function MeasureTheory ContinuousLinearMap
open scoped Convolution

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
