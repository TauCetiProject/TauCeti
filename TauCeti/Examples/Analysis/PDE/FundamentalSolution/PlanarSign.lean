/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.RadialFunction
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# The sign of the planar fundamental solution, on a radial bump

The planar Newtonian kernel `G(z) = -(2π)⁻¹ log ‖z‖` (`TauCeti.planarNewtonianKernel`) is a
fundamental solution of `-Δ`: for every compactly supported `C²` function `φ : ℂ → ℝ`,

`∫ z, Δφ(z) G(z) = -φ(0)`

(`TauCeti.integral_laplacian_mul_planarNewtonianKernel`). This file checks the sign of this
identity on a concrete radial test function. The bump

`φ(z) = ψ(2 - ‖z‖²)`,

with `ψ = Real.smoothTransition` the smooth transition from `0` on `(-∞, 0]` to `1` on `[1, ∞)`,
is smooth, radial, supported in the closed disc of radius `2` and equal to `1` at the origin, and
`∫ Δφ G = -1` (`TauCeti.Examples.PlanarNewtonianKernelSign.integral_laplacian_radialBump_mul`).

A sign error in the kernel is detected by this bump. The kernel with the opposite sign,
`(2π)⁻¹ log ‖z‖ = -G`, gives `+φ(0)` in place of `-φ(0)` for every test function
(`TauCeti.Examples.PlanarNewtonianKernelSign.integral_laplacian_mul_neg_planarNewtonianKernel`), so
it gives `+1` on the bump, and it is not a fundamental solution of `-Δ`, even when only radial
test functions are allowed
(`TauCeti.Examples.PlanarNewtonianKernelSign.not_forall_integral_laplacian_mul_neg_planarNewtonianKernel`).

## Main declarations

All declarations are in the namespace `TauCeti.Examples.PlanarNewtonianKernelSign`.

* `radialBump`: the bump `z ↦ ψ(2 - ‖z‖²)`, with `contDiff_radialBump`,
  `hasCompactSupport_radialBump`, `isRadial_radialBump` and `radialBump_zero`.
* `integral_laplacian_radialBump_mul`: `∫ Δφ G = -1`.
* `integral_laplacian_mul_neg_planarNewtonianKernel`: the sign-reversed kernel gives `+φ(0)`.
* `not_forall_integral_laplacian_mul_neg_planarNewtonianKernel`: the sign-reversed kernel is not
  a fundamental solution of `-Δ` on radial test functions.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.2.1, Theorem 1 (the case `n = 2`).
-/

public section

noncomputable section

namespace TauCeti.Examples.PlanarNewtonianKernelSign

open InnerProductSpace Laplacian MeasureTheory Metric

/-- The radial bump `z ↦ ψ(2 - ‖z‖²)` on `ℂ`, with `ψ = Real.smoothTransition`: it equals `1` on
the closed unit disc and vanishes outside the disc of radius `√2`. -/
def radialBump (z : ℂ) : ℝ :=
  Real.smoothTransition (2 - ‖z‖ ^ 2)

/-- The radial bump is smooth. -/
theorem contDiff_radialBump {n : ℕ∞} : ContDiff ℝ n radialBump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

/-- The radial bump has compact support: it vanishes outside the closed disc of radius `2`. -/
theorem hasCompactSupport_radialBump : HasCompactSupport radialBump := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff, not_le] at hz
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- The radial bump is radial: its value at `z` depends only on `‖z‖`. -/
theorem isRadial_radialBump : radialBump.IsRadial :=
  (Function.isRadial_def _).2 fun h ↦ by simp only [radialBump, h]

/-- The radial bump equals `1` at the origin. -/
@[simp]
theorem radialBump_zero : radialBump 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- **The planar fundamental solution on the radial bump.** For the bump `φ` with `φ(0) = 1`,
`∫ Δφ G = -1`, with `G(z) = -(2π)⁻¹ log ‖z‖` the planar Newtonian kernel. -/
theorem integral_laplacian_radialBump_mul :
    ∫ z, Δ radialBump z * planarNewtonianKernel z = -1 := by
  rw [integral_laplacian_mul_planarNewtonianKernel contDiff_radialBump hasCompactSupport_radialBump,
    radialBump_zero]

/-- **The sign-reversed kernel gives `+φ(0)`.** For the kernel `-G(z) = (2π)⁻¹ log ‖z‖` and every
compactly supported `C²` function `f`, `∫ Δf · (-G) = f(0)`. -/
theorem integral_laplacian_mul_neg_planarNewtonianKernel {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    ∫ z, Δ f z * -planarNewtonianKernel z = f 0 := by
  simp_rw [mul_neg]
  rw [integral_neg, integral_laplacian_mul_planarNewtonianKernel hf hc, neg_neg]

/-- **A sign error in the kernel is detected by a radial bump.** The kernel
`-G(z) = (2π)⁻¹ log ‖z‖` does not satisfy `∫ Δf · (-G) = -f(0)` for every compactly supported,
radial, `C²` function `f`: on `radialBump`, which equals `1` at the origin, the left side is `1`. -/
theorem not_forall_integral_laplacian_mul_neg_planarNewtonianKernel :
    ¬ ∀ f : ℂ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → f.IsRadial →
      ∫ z, Δ f z * -planarNewtonianKernel z = -f 0 := by
  intro h
  have h₁ := h radialBump contDiff_radialBump hasCompactSupport_radialBump isRadial_radialBump
  rw [integral_laplacian_mul_neg_planarNewtonianKernel contDiff_radialBump
    hasCompactSupport_radialBump, radialBump_zero] at h₁
  norm_num at h₁

end TauCeti.Examples.PlanarNewtonianKernelSign
