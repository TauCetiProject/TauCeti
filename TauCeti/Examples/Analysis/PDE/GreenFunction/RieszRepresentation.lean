/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
public import TauCeti.Analysis.PDE.GreenFunction.Disk
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# The Riesz representation formula for fundamental solutions

For a subharmonic `u` on a neighbourhood of the closed ball of centre `a` and radius `R`, the
Riesz representation writes `u` as the Poisson integral of its boundary values minus the Green
potential of its Riesz measure `μ_u = Δu`:

`u(x) = P_{a,R}[u](x) - ∫_{B(a,R)} G_{a,R}(x, y) dμ_u(y)`.

This file checks the formula, and with it the normalization of the Green and Poisson kernels of
Tau Ceti, on the subharmonic functions whose Riesz measure is a point mass: the negatives of the
fundamental solutions of `-Δ`.

* **Every dimension except two.** On the unit ball of `ℝⁿ`, `u = -Φₙ` with `Φₙ` the Newtonian
  kernel has `Δu = δ₀` (`TauCeti.integral_laplacian_mul_newtonianKernel`), and
  `-Φₙ(x) = P[-Φₙ](x) - G(0, x)`
  (`TauCeti.Examples.RieszRepresentation.neg_newtonianKernel_eq_ballPoissonIntegral_sub`).
* **The line.** On `(-1, 1)`, `u = |x|` has `Δu = 2δ₀`
  (`TauCeti.Examples.RieszRepresentation.integral_laplacian_mul_norm_sub`), Poisson integral
  `P[u] = 1` and Green kernel `G(0, x) = (1 - |x|) / 2`, and
  `|x| = 1 - 2 G(0, x)`
  (`TauCeti.Examples.RieszRepresentation.norm_eq_ballPoissonIntegral_sub`). The factor `1 / 2` in
  the Green kernel is forced: the kernel `1 - |x|` would give `2|x| - 1`.
* **The plane.** On a disc `B(c, R)` of `ℂ`, `u = log ‖z - c‖` has `Δu = 2π δ_c`
  (`TauCeti.Examples.RieszRepresentation.integral_laplacian_mul_log_norm_sub`), Poisson integral
  `log R` and Green kernel `G_{c,R}(c, z) = (2π)⁻¹ log (R / ‖z - c‖)`, and
  `log ‖z - c‖ = log R - 2π G_{c,R}(c, z)`
  (`TauCeti.Examples.RieszRepresentation.log_norm_sub_eq_planarPoissonIntegral_sub`).

In each case the distributional identity identifies the Riesz measure as a point mass, and the
representation is stated at every point of the ball other than the pole, where `u` is finite.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.22.
* L. C. Evans, *Partial Differential Equations*, Section 2.2.4.
-/

public section

namespace TauCeti.Examples.RieszRepresentation

open InnerProductSpace Laplacian MeasureTheory Metric

/-! ### Every dimension except two -/

/-- **The Riesz representation of the negative Newtonian kernel.** On the open unit ball of
`ℝⁿ`, `-Φₙ` is the Poisson integral of its boundary values minus the Green potential
`G(0, ·)` of its Riesz measure `δ₀`. In dimensions one and at least three, `Δ(-Φₙ) = δ₀` is
`TauCeti.integral_laplacian_mul_newtonianKernel`; in dimensions zero and two both kernels vanish
identically. -/
theorem neg_newtonianKernel_eq_ballPoissonIntegral_sub {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < 1) :
    -newtonianKernel n x =
      ballPoissonIntegral (fun y ↦ -newtonianKernel n (y : EuclideanSpace ℝ (Fin n))) x -
        ballGreenKernel n 0 x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [newtonianKernel_def, ballGreenKernel_def, ballPoissonIntegral_def]
  have hdata : (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      -newtonianKernel n (y : EuclideanSpace ℝ (Fin n))) = fun _ ↦
        -((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ := by
    funext y
    simp [newtonianKernel_def, norm_eq_of_mem_sphere y]
  rw [hdata, ballPoissonIntegral_const hn hx, ballGreenKernel_def, sub_zero,
    ballGreenCorrector_zero_left]
  ring

/-! ### The line -/

/-- **The Riesz measure of `|x - a|` on the line is `2δₐ`.** For every `C²` function `f` with
compact support on `ℝ`, `∫ f''(x) |x - a| dx = 2 f(a)`. -/
theorem integral_laplacian_mul_norm_sub {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (a : EuclideanSpace ℝ (Fin 1)) :
    ∫ x, Δ f x * ‖x - a‖ = 2 * f a := by
  have h := integral_laplacian_mul_newtonianKernel_sub (by norm_num) (by norm_num) hf hc a
  simp_rw [newtonianKernel_one, mul_div_assoc', mul_neg, neg_div, integral_neg,
    integral_div] at h
  linarith

/-- **The Riesz representation of `|x|` on `(-1, 1)`.** The Poisson integral of the boundary
values of `|x|` is `1`, the Riesz measure is `2δ₀`
(`TauCeti.Examples.RieszRepresentation.integral_laplacian_mul_norm_sub`), and the Green kernel of
the unit interval with pole `0` is `(1 - |x|) / 2`, so `|x| = 1 - 2 G(0, x)`. -/
theorem norm_eq_ballPoissonIntegral_sub {x : EuclideanSpace ℝ (Fin 1)} (hx : ‖x‖ < 1) :
    ‖x‖ = ballPoissonIntegral (fun y ↦ ‖(y : EuclideanSpace ℝ (Fin 1))‖) x -
      2 * ballGreenKernel 1 0 x := by
  have hdata : (fun y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
      ‖(y : EuclideanSpace ℝ (Fin 1))‖) = fun _ ↦ 1 := by
    funext y
    exact norm_eq_of_mem_sphere y
  rw [hdata, ballPoissonIntegral_const one_ne_zero hx, ballGreenKernel_one]
  simp
  ring

/-! ### The plane -/

/-- **The Riesz measure of `log ‖z - c‖` is `2π δ_c`.** For every `C²` function `f` with compact
support on `ℂ`, `∫ Δf(z) log ‖z - c‖ dz = 2π f(c)`. -/
theorem integral_laplacian_mul_log_norm_sub {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (c : ℂ) :
    ∫ z, Δ f z * Real.log ‖z - c‖ = 2 * Real.pi * f c := by
  have h := integral_laplacian_mul_planarNewtonianKernel_sub hf hc c
  simp_rw [planarNewtonianKernel_def, mul_left_comm _ (-(2 * Real.pi)⁻¹),
    integral_const_mul] at h
  field_simp at h
  linarith

/-- **The Riesz representation of `log ‖z - c‖` on a disc.** On `B(c, R)` away from the centre,
`log ‖z - c‖` is the Poisson integral `log R` of its boundary values minus `2π` times the Green
kernel `G_{c,R}(c, z)`, the Green potential of its Riesz measure `2π δ_c`
(`TauCeti.Examples.RieszRepresentation.integral_laplacian_mul_log_norm_sub`). -/
theorem log_norm_sub_eq_planarPoissonIntegral_sub {c z : ℂ} {R : ℝ} (hz : z ∈ ball c R)
    (hzc : z ≠ c) :
    Real.log ‖z - c‖ = planarPoissonIntegral (fun w ↦ Real.log ‖w - c‖) c R z -
      2 * Real.pi * planarGreenKernelDisk c R c z := by
  have hR : 0 < R := pos_of_mem_ball hz
  have hz' : z ∈ ball c |R| := by rwa [abs_of_pos hR]
  have hdata : Set.EqOn (fun w ↦ Real.log ‖w - c‖) (fun _ ↦ Real.log R) (sphere c |R|) := by
    intro w hw
    simp [← dist_eq_norm, mem_sphere.1 hw, abs_of_pos hR]
  rw [planarPoissonIntegral_congr_sphere hdata, planarPoissonIntegral_const hz',
    planarGreenKernelDisk_center_left,
    Real.log_div hR.ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 hzc))]
  field_simp
  ring

end TauCeti.Examples.RieszRepresentation
