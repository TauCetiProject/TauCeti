/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Reversibility
public import TauCeti.Probability.OrnsteinUhlenbeck.Basic

import TauCeti.Probability.Distributions.Gaussian.HeatKernel

/-!
# Mehler's kernel and the reversibility of the Ornstein–Uhlenbeck semigroup

For `t > 0` the Ornstein–Uhlenbeck kernel `ouKernel t x`, the Gaussian law with mean `ρ • x` and
covariance `(1 - ρ²) • 1` where `ρ = e^(-t)`, has a density with respect to the standard Gaussian
law `γ` on `EuclideanSpace ℝ ι`: **Mehler's kernel**

`(1 - ρ²)^(-d/2) * exp (-(ρ² ‖x‖² - 2 ρ ⟪x, y⟫ + ρ² ‖y‖²) / (2 (1 - ρ²)))`,

where `d` is the dimension. It is the quotient of the Lebesgue densities of the two Gaussian laws,
after completing the square. Mehler's kernel is symmetric in `x` and `y`, so the kernel is
reversible for `γ`; for `t = 0` the kernel is the identity, which is reversible for every measure.

Reversibility makes the semigroup symmetric on `L²(γ)`, and makes it act on laws with a density
with respect to `γ` by acting on the density.

## Main definitions

* `TauCeti.Probability.mehlerKernel`: Mehler's kernel at time `t`.

## Main statements

* `TauCeti.Probability.ouKernel_eq_withDensity`: for `t > 0`, `ouKernel t x` is the standard
  Gaussian law with density `y ↦ mehlerKernel t x y`.
* `TauCeti.Probability.ouSemigroup_eq_integral_mehlerKernel`: for `t > 0`,
  `ouSemigroup t f x = ∫ y, mehlerKernel t x y * f y ∂γ`.
* `TauCeti.Probability.mehlerKernel_comm`: Mehler's kernel is symmetric.
* `TauCeti.Probability.isReversible_ouKernel`: for `t ≥ 0` the kernel is reversible for `γ`.
* `TauCeti.Probability.integral_mul_ouSemigroup_comm`: for `t ≥ 0` the semigroup is symmetric on
  `L²(γ)`, `∫ f * P_t g dγ = ∫ g * P_t f dγ`.
* `TauCeti.Probability.bind_withDensity_ouKernel`: for `t ≥ 0` and an integrable `h ≥ 0`, the
  law `h • γ` evolves to `(P_t h) • γ`.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Lemma 2.22 and Example 8.13.
* F. G. Mehler, *Ueber die Entwicklung einer Function von beliebig vielen Variablen nach
  Laplaceschen Functionen höherer Ordnung*, J. Reine Angew. Math. 66 (1866), 161–176.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- For `t > 0` the noise level `1 - e^(-2t)` of the Ornstein–Uhlenbeck kernel is positive. -/
private theorem one_sub_exp_neg_two_mul_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-2 * t) :=
  sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))

/-- **Mehler's kernel** at time `t`: with `ρ = e^(-t)` and `d` the dimension,
`(1 - ρ²)^(-d/2) * exp (-(ρ² ‖x‖² - 2 ρ ⟪x, y⟫ + ρ² ‖y‖²) / (2 (1 - ρ²)))`. For `t > 0` it is the
density of `ouKernel t x` with respect to the standard Gaussian law
(`TauCeti.Probability.ouKernel_eq_withDensity`). -/
noncomputable def mehlerKernel (t : ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  (1 - Real.exp (-2 * t)) ^ (-(Fintype.card ι : ℝ) / 2) *
    Real.exp (-(Real.exp (-2 * t) * ‖x‖ ^ 2 - 2 * Real.exp (-t) * ⟪x, y⟫ +
      Real.exp (-2 * t) * ‖y‖ ^ 2) / (2 * (1 - Real.exp (-2 * t))))

/-- The defining formula of Mehler's kernel. -/
theorem mehlerKernel_def (t : ℝ) (x y : EuclideanSpace ℝ ι) :
    mehlerKernel t x y = (1 - Real.exp (-2 * t)) ^ (-(Fintype.card ι : ℝ) / 2) *
      Real.exp (-(Real.exp (-2 * t) * ‖x‖ ^ 2 - 2 * Real.exp (-t) * ⟪x, y⟫ +
        Real.exp (-2 * t) * ‖y‖ ^ 2) / (2 * (1 - Real.exp (-2 * t)))) := (rfl)

/-- Mehler's kernel is symmetric in its two arguments. -/
theorem mehlerKernel_comm (t : ℝ) (x y : EuclideanSpace ℝ ι) :
    mehlerKernel t x y = mehlerKernel t y x := by
  rw [mehlerKernel_def, mehlerKernel_def, real_inner_comm]
  ring_nf

/-- For `t > 0` Mehler's kernel is positive. -/
theorem mehlerKernel_pos {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ ι) :
    0 < mehlerKernel t x y := by
  have hσ := one_sub_exp_neg_two_mul_pos ht
  rw [mehlerKernel_def]
  positivity

/-- Mehler's kernel is jointly continuous. -/
theorem continuous_mehlerKernel (t : ℝ) :
    Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ mehlerKernel t p.1 p.2 := by
  simp_rw [mehlerKernel_def]
  fun_prop

/-- Mehler's kernel is continuous in its second argument. -/
theorem continuous_mehlerKernel_right (t : ℝ) (x : EuclideanSpace ℝ ι) :
    Continuous (mehlerKernel t x) := by
  rw [funext (mehlerKernel_def t x)]
  fun_prop

/-- The Lebesgue density of `ouKernel t x`, the heat kernel at time `(1 - e^(-2t)) / 2` centred at
`e^(-t) • x`, is the standard Gaussian density times Mehler's kernel. -/
private theorem heatKernel_eq_mul_mehlerKernel {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ ι) :
    heatKernel ((1 - Real.exp (-2 * t)) / 2) (y - Real.exp (-t) • x) =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2) *
        mehlerKernel t x y := by
  have hσ := one_sub_exp_neg_two_mul_pos ht
  -- Complete the square in `‖y - ρ • x‖²`, with `ρ = e^(-t)` and `ρ² = e^(-2t)`.
  have hρ : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hsq : ‖y - Real.exp (-t) • x‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * Real.exp (-t) * ⟪x, y⟫ + Real.exp (-2 * t) * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      real_inner_comm, mul_pow, hρ]
    ring
  have hexp : -‖y - Real.exp (-t) • x‖ ^ 2 / (4 * ((1 - Real.exp (-2 * t)) / 2)) =
      -‖y‖ ^ 2 / 2 + -(Real.exp (-2 * t) * ‖x‖ ^ 2 - 2 * Real.exp (-t) * ⟪x, y⟫ +
        Real.exp (-2 * t) * ‖y‖ ^ 2) / (2 * (1 - Real.exp (-2 * t))) := by
    rw [hsq]
    have hne : 1 - Real.exp (-2 * t) ≠ 0 := hσ.ne'
    generalize Real.exp (-2 * t) = e at hne ⊢
    field_simp
    ring
  rw [heatKernel_apply, mehlerKernel_def, finrank_euclideanSpace, hexp, Real.exp_add,
    show 4 * Real.pi * ((1 - Real.exp (-2 * t)) / 2) = 2 * Real.pi * (1 - Real.exp (-2 * t)) by
      ring, Real.mul_rpow (by positivity) hσ.le]
  ring

/-- **Mehler's formula for the kernel.** For `t > 0` the Ornstein–Uhlenbeck kernel at `x` is the
standard Gaussian law with density `y ↦ mehlerKernel t x y`. -/
theorem ouKernel_eq_withDensity {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    ouKernel t x = (stdGaussian (EuclideanSpace ℝ ι)).withDensity
      fun y ↦ ENNReal.ofReal (mehlerKernel t x y) := by
  classical
  have hσ := one_sub_exp_neg_two_mul_pos ht
  -- Both laws have Gaussian densities with respect to Lebesgue measure; compare them pointwise.
  rw [ouKernel_apply, multivariateGaussian_smul_one_eq_withDensity_heatKernel hσ,
    stdGaussian_eq_withDensity,
    ← withDensity_mul _ (by fun_prop) (continuous_mehlerKernel_right t x).measurable.ennreal_ofReal]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  beta_reduce
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), heatKernel_eq_mul_mehlerKernel ht]

/-- For `t > 0` the Ornstein–Uhlenbeck semigroup integrates against Mehler's kernel:
`P_t f x = ∫ y, mehlerKernel t x y * f y ∂γ`. -/
theorem ouSemigroup_eq_integral_mehlerKernel {t : ℝ} (ht : 0 < t) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    ouSemigroup t f x =
      ∫ y, mehlerKernel t x y * f y ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [ouSemigroup_def, ouKernel_eq_withDensity ht,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_mehlerKernel_right t x).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (mehlerKernel_pos ht x _).le, smul_eq_mul]

/-- **Reversibility of the Ornstein–Uhlenbeck kernel.** For `t ≥ 0` the kernel `ouKernel t`
satisfies detailed balance with respect to the standard Gaussian law. -/
theorem isReversible_ouKernel {t : ℝ} (ht : 0 ≤ t) :
    (ouKernel (ι := ι) t).IsReversible (stdGaussian (EuclideanSpace ℝ ι)) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [ouKernel_zero]
    exact Kernel.isReversible_id _
  · exact Kernel.isReversible_of_eq_withDensity
      (k := fun x y ↦ ENNReal.ofReal (mehlerKernel t x y))
      (continuous_mehlerKernel t).measurable.ennreal_ofReal (ouKernel_eq_withDensity ht)
      fun x y ↦ by rw [mehlerKernel_comm]

/-- For `t ≥ 0` the Ornstein–Uhlenbeck semigroup is symmetric on `L²` of the standard Gaussian
law: `∫ f * P_t g dγ = ∫ g * P_t f dγ`. -/
theorem integral_mul_ouSemigroup_comm {t : ℝ} (ht : 0 ≤ t) {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι)))
    (hg : MemLp g 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    ∫ x, f x * ouSemigroup t g x ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ x, g x * ouSemigroup t f x ∂stdGaussian (EuclideanSpace ℝ ι) := by
  simp_rw [ouSemigroup_def]
  exact (isReversible_ouKernel ht).integral_mul_integral_comm hf hg

/-- For `t ≥ 0` the Ornstein–Uhlenbeck semigroup acts on laws with a density with respect to the
standard Gaussian law by acting on the density: if `h ≥ 0` is integrable, the law `h • γ` evolves
to `(P_t h) • γ`. -/
theorem bind_withDensity_ouKernel {t : ℝ} (ht : 0 ≤ t) {h : EuclideanSpace ℝ ι → ℝ}
    (h0 : 0 ≤ h) (hint : Integrable h (stdGaussian (EuclideanSpace ℝ ι))) :
    ((stdGaussian (EuclideanSpace ℝ ι)).withDensity fun x ↦ ENNReal.ofReal (h x)).bind
        (ouKernel t) =
      (stdGaussian (EuclideanSpace ℝ ι)).withDensity
        fun x ↦ ENNReal.ofReal (ouSemigroup t h x) := by
  simp_rw [ouSemigroup_def]
  exact (isReversible_ouKernel ht).bind_withDensity_ofReal h0 hint

end TauCeti.Probability
