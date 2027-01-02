/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Dynamics.HardSphere.Scattering
public import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential.Gaussian
import TauCeti.Dynamics.HardSphere.Scattering.Reflection
import TauCeti.Probability.Distributions.Gaussian.HeatKernel

/-!
# Maxwellians

The **Maxwellian** with inverse temperature `β` and mean velocity `u` is the density
`M(v) = (β / 2π)^(d/2) exp(-β ‖v - u‖² / 2)` of the velocity of a particle of unit mass in thermal
equilibrium, on a real inner product space `E` of dimension `d`
(`TauCeti.HardSphere.maxwellian`). It is defined as the heat kernel at time `1 / (2β)`, translated
to `u`. For `β > 0`, it is on `EuclideanSpace ℝ ι` the density of the Gaussian law with mean `u` and
covariance `β⁻¹ • 1`.

A collision keeps the sum of the two velocities and the sum of their squared norms, so it keeps the
product `M(v) M(w)`.

## Main results

* `TauCeti.HardSphere.integral_maxwellian` and `TauCeti.HardSphere.lintegral_maxwellian`: the
  integral is `1`, for `β > 0`.
* `TauCeti.HardSphere.maxwellian_eq_gaussianPDFReal`: on the line a Maxwellian is the density of
  `N(u, 1 / β)`, for `β > 0`. The formula for the densities holds for `β ≥ 0`.
* `TauCeti.HardSphere.maxwellian_eq_multivariateGaussianPDFReal` and
  `TauCeti.HardSphere.withDensity_maxwellian`: a Maxwellian is the density of
  `multivariateGaussian u (β⁻¹ • 1)`, for `β > 0`. The formula for the densities holds for `β ≥ 0`.
* `TauCeti.HardSphere.maxwellian_scatter_mul`: `M(v') M(w') = M(v) M(w)` for the velocities after a
  collision, for every `β`.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  (2.2.5), where the Maxwellian is written with the temperature `θ = 1 / β` and a density `ρ`, which
  is `1` here.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped NNReal

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Maxwellian** `M(v) = (β / 2π)^(d/2) exp(-β ‖v - u‖² / 2)` with inverse temperature `β` and
mean velocity `u`, on a real inner product space of dimension `d`: the heat kernel at time
`1 / (2β)`, translated to `u`. It is a probability density for `β > 0`. -/
noncomputable def maxwellian (β : ℝ) (u v : E) : ℝ :=
  heatKernel (β⁻¹ / 2) (v - u)

/-- The Maxwellian is the heat kernel at time `1 / (2β)`, translated to the mean velocity. -/
theorem maxwellian_eq_heatKernel (β : ℝ) (u v : E) :
    maxwellian β u v = heatKernel (β⁻¹ / 2) (v - u) := (rfl)

/-- The formula of the Maxwellian. -/
theorem maxwellian_apply (β : ℝ) (u v : E) :
    maxwellian β u v =
      (β / (2 * π)) ^ ((Module.finrank ℝ E : ℝ) / 2) * exp (-β * ‖v - u‖ ^ 2 / 2) := by
  rw [maxwellian, heatKernel_apply, neg_div (2 : ℝ), rpow_neg_eq_inv_rpow]
  congr 2
  · rw [show 4 * π * (β⁻¹ / 2) = 2 * π * β⁻¹ by ring, mul_inv, inv_inv, div_eq_inv_mul]
  · rw [show 4 * (β⁻¹ / 2) = 2 * β⁻¹ by ring, ← div_div, div_inv_eq_mul]
    ring

/-- The Maxwellian on the line. -/
theorem maxwellian_real_apply (β u v : ℝ) :
    maxwellian β u v = √(β / (2 * π)) * exp (-β * (v - u) ^ 2 / 2) := by
  rw [maxwellian_apply, Module.finrank_self, Nat.cast_one, ← sqrt_eq_rpow, norm_eq_abs, sq_abs]

/-- On the line, the Maxwellian with inverse temperature `β` is given by the Gaussian density
formula `gaussianPDFReal` with mean `u` and variance `1 / β`. For `β > 0` this is the density of
`N(u, 1 / β)`; for `β = 0` both sides are `0`. -/
theorem maxwellian_eq_gaussianPDFReal (β : ℝ≥0) (u v : ℝ) :
    maxwellian β u v = gaussianPDFReal u β⁻¹ v := by
  have h := heatKernel_real_eq_gaussianPDFReal (β⁻¹ / 2) (v - u)
  rw [gaussianPDFReal_sub, zero_add, mul_div_cancel₀ _ two_ne_zero] at h
  simpa [maxwellian_eq_heatKernel] using h

/-- The Maxwellian with `β = 0` vanishes in positive dimension. -/
@[simp]
theorem maxwellian_zero_left [FiniteDimensional ℝ E] [Nontrivial E] (u v : E) :
    maxwellian 0 u v = 0 := by
  have h : ((Module.finrank ℝ E : ℝ) / 2) ≠ 0 := by
    have := Module.finrank_pos (R := ℝ) (M := E)
    positivity
  rw [maxwellian_apply, zero_div, zero_rpow h, zero_mul]

/-- A Maxwellian is nonnegative. -/
theorem maxwellian_nonneg {β : ℝ} (hβ : 0 ≤ β) (u v : E) : 0 ≤ maxwellian β u v := by
  rw [maxwellian_apply]
  positivity

/-- A Maxwellian is positive. -/
theorem maxwellian_pos {β : ℝ} (hβ : 0 < β) (u v : E) : 0 < maxwellian β u v := by
  rw [maxwellian_apply]
  positivity

/-- A Maxwellian is continuous in the velocity. -/
@[fun_prop]
theorem continuous_maxwellian (β : ℝ) (u : E) : Continuous (maxwellian β u) := by
  simp only [funext (maxwellian_apply β u)]
  fun_prop

open scoped RealInnerProductSpace in
/-- Directional derivative of a Maxwellian with arbitrary mass factor. -/
theorem fderiv_const_mul_maxwellian (m β : ℝ) (u v x : E) :
    fderiv ℝ (fun y => m * maxwellian β u y) v x =
      -β * (m * maxwellian β u v) * ⟪v - u, x⟫ := by
  have h := (hasFDerivAt_exp_neg_mul_norm_sub_sq (β / 2) u v).const_mul
    ((β / (2 * π)) ^ ((Module.finrank ℝ E : ℝ) / 2))
  have he (y : E) : -β * ‖y - u‖ ^ 2 / 2 = -(β / 2) * ‖y - u‖ ^ 2 := by ring
  simp only [maxwellian_apply, he]
  rw [(h.const_mul m).fderiv]
  simp [inner_sub_left]
  ring

/-- **Collision invariance**: scattering with a unit normal does not change the product of a
Maxwellian at the two velocities. -/
theorem maxwellian_scatter_mul (β : ℝ) (u ν : E) (hν : ‖ν‖ = 1) (p : E × E) :
    maxwellian β u (scatter ν p).1 * maxwellian β u (scatter ν p).2 =
      maxwellian β u p.1 * maxwellian β u p.2 := by
  -- In the frame moving with velocity `u`, the kinetic energy is conserved.
  have h : ‖(scatter ν p).1 - u‖ ^ 2 + ‖(scatter ν p).2 - u‖ ^ 2 =
      ‖p.1 - u‖ ^ 2 + ‖p.2 - u‖ ^ 2 := by
    simpa [scatter_add_diag, ← sub_eq_add_neg] using scatter_norm_sq_add ν hν (p + (-u, -u))
  have hmul (v w : E) : maxwellian β u v * maxwellian β u w =
      ((β / (2 * π)) ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ 2 *
        exp (-β * (‖v - u‖ ^ 2 + ‖w - u‖ ^ 2) / 2) := by
    rw [maxwellian_apply, maxwellian_apply, mul_mul_mul_comm, ← exp_add, ← sq]
    ring_nf
  rw [hmul, hmul, h]

section Integral

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `β ≥ 0` a Maxwellian is integrable. -/
theorem integrable_maxwellian {β : ℝ} (hβ : 0 ≤ β) (u : E) : Integrable (maxwellian β u) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact .of_finite
  rcases hβ.eq_or_lt with rfl | hβ
  · simp only [funext (maxwellian_zero_left u)]
    exact integrable_zero _ _ _
  simp only [funext (maxwellian_eq_heatKernel β u)]
  exact (integrable_heatKernel (by positivity)).comp_sub_right u

/-- For `β > 0` the integral of a Maxwellian is `1`. -/
@[simp]
theorem integral_maxwellian {β : ℝ} (hβ : 0 < β) (u : E) : ∫ v, maxwellian β u v = 1 := by
  simp only [maxwellian_eq_heatKernel]
  rw [integral_sub_right_eq_self (heatKernel (β⁻¹ / 2)), integral_heatKernel (by positivity)]

/-- For `β > 0` the lower Lebesgue integral of a Maxwellian is `1`: it is a probability density. -/
@[simp]
theorem lintegral_maxwellian {β : ℝ} (hβ : 0 < β) (u : E) :
    ∫⁻ v, ENNReal.ofReal (maxwellian β u v) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_maxwellian hβ.le u)
    (.of_forall (maxwellian_nonneg hβ.le u)), integral_maxwellian hβ, ENNReal.ofReal_one]

end Integral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On `EuclideanSpace ℝ ι` a Maxwellian is given by the Gaussian density formula
`multivariateGaussianPDFReal` with mean `u` and covariance `β⁻¹ • 1`. For `β > 0` this is the
density of that law (`withDensity_maxwellian`). For `β = 0` it is only an identity between formulas,
whose sides are both `0` in positive dimension. -/
theorem maxwellian_eq_multivariateGaussianPDFReal {β : ℝ} (hβ : 0 ≤ β) (u : EuclideanSpace ℝ ι) :
    maxwellian β u = multivariateGaussianPDFReal u (β⁻¹ • 1) := by
  funext v
  rcases hβ.eq_or_lt with rfl | hβ
  · rcases isEmpty_or_nonempty ι with _ | _
    · rw [multivariateGaussianPDFReal_of_isEmpty, maxwellian_apply, Subsingleton.elim (v - u) 0]
      simp
    · rw [maxwellian_zero_left, inv_zero, zero_smul, multivariateGaussianPDFReal_zero_covariance]
  · rw [maxwellian_eq_heatKernel, multivariateGaussianPDFReal_smul_one (inv_pos.2 hβ)]

/-- For `β > 0`, Lebesgue measure with a Maxwellian density is the Gaussian law with mean `u` and
covariance `β⁻¹ • 1`. -/
theorem withDensity_maxwellian {β : ℝ} (hβ : 0 < β) (u : EuclideanSpace ℝ ι) :
    volume.withDensity (fun v ↦ ENNReal.ofReal (maxwellian β u v)) =
      multivariateGaussian u (β⁻¹ • 1) := by
  rw [multivariateGaussian_smul_one_eq_withDensity_heatKernel (inv_pos.2 hβ)]
  simp only [maxwellian_eq_heatKernel]

end TauCeti.HardSphere
