/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Deriv.PositivePart
import TauCeti.Analysis.Inequalities.Rellich.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Rellich's inequality on an explicit function

Rellich's inequality (`TauCeti.rellich_integral_le`) on an inner product space of dimension `n ≥ 4`
is `(n (n - 4) / 4)² ∫ u² / ‖x‖⁴ ≤ ∫ (Δu)²`, for compactly supported real `C²` functions `u`. This
file evaluates both sides on `u(x) = (1 - ‖x‖²)₊³`, a `C²` function with `u(0) = 1` that vanishes
outside the unit ball. With `σ = n μ(B(0, 1))`, the area of the unit sphere,

* `∫ (Δu)² = 4608 σ / ((n + 4) (n + 6) (n + 8))`, in every dimension `n`;
* `∫ u² / ‖x‖⁴ = 46080 σ / ((n - 4) (n - 2) n (n + 2) (n + 4) (n + 6) (n + 8))` for `n ≥ 5`;
* the quotient of the two is `n (n - 4) (n² - 4) / 10` for `n ≥ 5`, larger than the constant
  `(n (n - 4) / 4)²`. For `n = 5` the integrals are `512 σ / 143` and `1024 σ / 3003`, their
  quotient is `21 / 2`, and the constant is `25 / 16`.

In dimension `n ≤ 4` the integral of `u² / ‖x‖⁴` is infinite and that of `(Δu)²` is finite, so
no inequality `c ∫ u² / ‖x‖⁴ ≤ ∫ (Δu)²` with `c > 0` holds for all compactly supported `C²`
functions.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal Laplacian

namespace TauCeti.Examples.Rellich

variable {E : Type*} [NormedAddCommGroup E]

/-! ### The function `(1 - ‖x‖²)₊³` -/

/-- The function `(1 - ‖x‖²)₊³` vanishes outside the unit ball, so it has compact support. -/
theorem hasCompactSupport_max_one_sub_norm_sq_pow_three [ProperSpace E] :
    HasCompactSupport fun x : E ↦ max (1 - ‖x‖ ^ 2) 0 ^ 3 :=
  .intro (isCompact_closedBall 0 1) fun x hx ↦ by
    have hx : 1 < ‖x‖ := by simpa using hx
    rw [max_eq_right (by nlinarith), zero_pow three_ne_zero]

/-! ### The integral of `u² / ‖x‖⁴` -/

section NormedSpace

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For `u(x) = (1 - ‖x‖²)₊³` in dimension `n ≥ 5`,
`∫ u² / ‖x‖⁴ = 46080 σ / ((n - 4) (n - 2) n (n + 2) (n + 4) (n + 6) (n + 8))`, where
`σ = n μ(B(0, 1))`. -/
theorem integral_sq_div_norm_pow_four (hn : 5 ≤ finrank ℝ E) :
    ∫ x : E, (max (1 - ‖x‖ ^ 2) 0 ^ 3) ^ 2 / ‖x‖ ^ 4 ∂μ =
      finrank ℝ E * μ.real (ball 0 1) *
        (46080 / ((finrank ℝ E - 4) * (finrank ℝ E - 2) * finrank ℝ E * (finrank ℝ E + 2) *
          (finrank ℝ E + 4) * (finrank ℝ E + 6) * (finrank ℝ E + 8))) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
  rw [integral_fun_norm_addHaar_of_forall_lt_eq_zero (R := 1)
    (f := fun r ↦ (max (1 - r ^ 2) 0 ^ 3) ^ 2 / r ^ 4)
    fun r hr ↦ by simp [max_eq_right (by nlinarith : 1 - r ^ 2 ≤ 0)]]
  have hpoly : ∫ r in (0 : ℝ)..1,
        r ^ (finrank ℝ E - 1) • ((max (1 - r ^ 2) 0 ^ 3) ^ 2 / r ^ 4) =
      ∫ r in (0 : ℝ)..1, r ^ m * (1 - r ^ 2) ^ 6 :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun r hr ↦ by
      have := hr.1.ne'
      simp only [smul_eq_mul]
      rw [max_eq_left (by nlinarith [hr.1, hr.2] : 0 ≤ 1 - r ^ 2), hm,
        show m + 5 - 1 = m + 4 by omega]
      field_simp
      ring
  rw [hpoly, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  have h (r : ℝ) : r ^ m * (1 - r ^ 2) ^ 6 = r ^ m - 6 * r ^ (m + 2) + 15 * r ^ (m + 4) -
      20 * r ^ (m + 6) + 15 * r ^ (m + 8) - 6 * r ^ (m + 10) + r ^ (m + 12) := by ring
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only [h,
    intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, hm]
  push_cast
  rw [show (m : ℝ) + 5 - 4 = m + 1 by ring, show (m : ℝ) + 5 - 2 = m + 3 by ring]
  field_simp
  ring

/-- In dimension four the constant in Rellich's inequality is zero, and `∫ u² / ‖x‖⁴` is infinite
for every `u` that is continuous at the origin with `u 0 ≠ 0`. -/
example (hn : finrank ℝ E = 4) {u : E → ℝ} (hu : ContinuousAt u 0) (h0 : u 0 ≠ 0) :
    ((finrank ℝ E : ℝ) * (finrank ℝ E - 4) / 4) ^ 2 = 0 ∧
      ∫⁻ x, ‖u x‖ₑ ^ 2 / ‖x‖ₑ ^ 4 ∂μ = ∞ :=
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  ⟨by norm_num [hn], hu.lintegral_enorm_sq_div_enorm_pow_four_eq_top h0 hn.le⟩

end NormedSpace

/-! ### The Laplacian and its integral -/

variable [InnerProductSpace ℝ E]

/-- The function `(1 - ‖x‖²)₊³` is `C²`. -/
theorem contDiff_max_one_sub_norm_sq_pow_three :
    ContDiff ℝ 2 fun x : E ↦ max (1 - ‖x‖ ^ 2) 0 ^ 3 :=
  (contDiff_max_zero_pow (m := 2) (n := 3) (by norm_num)).comp
    (contDiff_const.sub (contDiff_id.norm_sq ℝ))

variable [FiniteDimensional ℝ E]

/-- The Laplacian of `(1 - ‖x‖²)₊³` is `24 ‖x‖² (1 - ‖x‖²)₊ - 6 n (1 - ‖x‖²)₊²`, where `n` is the
dimension. -/
theorem laplacian_max_one_sub_norm_sq_pow_three (x : E) :
    Δ (fun y : E ↦ (max (1 - ‖y‖ ^ 2) 0 ^ 3 : ℝ)) x =
      24 * ‖x‖ ^ 2 * max (1 - ‖x‖ ^ 2) 0 - 6 * finrank ℝ E * max (1 - ‖x‖ ^ 2) 0 ^ 2 := by
  have h₁ : deriv (fun t : ℝ ↦ max (1 - t) 0 ^ 3) = fun t ↦ -3 * max (1 - t) 0 ^ 2 := by
    funext t
    rw [(((hasDerivAt_id' t).const_sub 1).max_zero_pow (n := 3) (by norm_num)).deriv]
    norm_num
  have h₂ (t : ℝ) : deriv (fun t : ℝ ↦ -3 * max (1 - t) 0 ^ 2) t = 6 * max (1 - t) 0 := by
    rw [((((hasDerivAt_id' t).const_sub 1).max_zero_pow (n := 2) (by norm_num)).const_mul _).deriv]
    norm_num
    ring
  have hC : ContDiff ℝ 2 fun t : ℝ ↦ max (1 - t) 0 ^ 3 :=
    (contDiff_max_zero_pow (m := 2) (n := 3) (by norm_num)).comp (contDiff_const.sub contDiff_id)
  rw [hC.contDiffAt.laplacian_comp_norm_sq, h₁, h₂]
  ring

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For `u(x) = (1 - ‖x‖²)₊³` in dimension `n`,
`∫ (Δu)² = 4608 σ / ((n + 4) (n + 6) (n + 8))`, where `σ = n μ(B(0, 1))`. -/
theorem integral_laplacian_sq :
    ∫ x : E, Δ (fun y : E ↦ (max (1 - ‖y‖ ^ 2) 0 ^ 3 : ℝ)) x ^ 2 ∂μ =
      finrank ℝ E * μ.real (ball 0 1) *
        (4608 / ((finrank ℝ E + 4) * (finrank ℝ E + 6) * (finrank ℝ E + 8))) := by
  simp_rw [laplacian_max_one_sub_norm_sq_pow_three]
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [finrank_zero_of_subsingleton, norm_of_subsingleton]
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 := Nat.exists_eq_add_one.2 finrank_pos
  rw [integral_fun_norm_addHaar_of_forall_lt_eq_zero (R := 1)
    (f := fun r ↦ (24 * r ^ 2 * max (1 - r ^ 2) 0 - 6 * finrank ℝ E * max (1 - r ^ 2) 0 ^ 2) ^ 2)
    fun r hr ↦ by simp [max_eq_right (by nlinarith : 1 - r ^ 2 ≤ 0)]]
  have hpoly : ∫ r in (0 : ℝ)..1, r ^ (finrank ℝ E - 1) •
        (24 * r ^ 2 * max (1 - r ^ 2) 0 - 6 * finrank ℝ E * max (1 - r ^ 2) 0 ^ 2) ^ 2 =
      ∫ r in (0 : ℝ)..1,
        r ^ m * (24 * r ^ 2 * (1 - r ^ 2) - 6 * (m + 1) * (1 - r ^ 2) ^ 2) ^ 2 :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun r hr ↦ by
      simp [hm, max_eq_left (by nlinarith [hr.1, hr.2] : 0 ≤ 1 - r ^ 2)]
  rw [hpoly, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  have h (r : ℝ) : r ^ m * (24 * r ^ 2 * (1 - r ^ 2) - 6 * (m + 1) * (1 - r ^ 2) ^ 2) ^ 2 =
      36 * (m + 1) ^ 2 * r ^ m - 144 * (m + 1) * (m + 3) * r ^ (m + 2) +
        (216 * (m + 1) ^ 2 + 864 * (m + 1) + 576) * r ^ (m + 4) -
        144 * (m + 3) * (m + 5) * r ^ (m + 6) + 36 * (m + 5) ^ 2 * r ^ (m + 8) := by ring
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only [h,
    intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, hm]
  push_cast
  field_simp
  ring

/-! ### The quotient of the two integrals -/

/-- For `u(x) = (1 - ‖x‖²)₊³` in dimension `n ≥ 5`, the quotient of `∫ (Δu)²` by `∫ u² / ‖x‖⁴` is
`n (n - 4) (n² - 4) / 10`. -/
theorem integral_laplacian_sq_div_integral_sq_div_norm_pow_four (hn : 5 ≤ finrank ℝ E) :
    (∫ x : E, Δ (fun y : E ↦ (max (1 - ‖y‖ ^ 2) 0 ^ 3 : ℝ)) x ^ 2 ∂μ) /
        ∫ x : E, (max (1 - ‖x‖ ^ 2) 0 ^ 3) ^ 2 / ‖x‖ ^ 4 ∂μ =
      finrank ℝ E * (finrank ℝ E - 4) * ((finrank ℝ E : ℝ) ^ 2 - 4) / 10 := by
  have hn' : (5 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hμ : μ.real (ball (0 : E) 1) ≠ 0 := (measureReal_ball_pos μ 0 one_pos).ne'
  have h4 : (finrank ℝ E : ℝ) - 4 ≠ 0 := by linarith
  rw [integral_laplacian_sq, integral_sq_div_norm_pow_four hn]
  field_simp
  ring

/-- In dimension `n ≥ 5` the constant `(n (n - 4) / 4)²` of Rellich's inequality is smaller than the
quotient of the two integrals for `(1 - ‖x‖²)₊³`, so the inequality is strict for this function. -/
theorem sq_lt_integral_laplacian_sq_div_integral_sq_div_norm_pow_four (hn : 5 ≤ finrank ℝ E) :
    ((finrank ℝ E : ℝ) * (finrank ℝ E - 4) / 4) ^ 2 <
      (∫ x : E, Δ (fun y : E ↦ (max (1 - ‖y‖ ^ 2) 0 ^ 3 : ℝ)) x ^ 2 ∂μ) /
        ∫ x : E, (max (1 - ‖x‖ ^ 2) 0 ^ 3) ^ 2 / ‖x‖ ^ 4 ∂μ := by
  rw [integral_laplacian_sq_div_integral_sq_div_norm_pow_four hn]
  have hn' : (5 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  generalize (finrank ℝ E : ℝ) = n at hn'
  have h : 0 < n * (n - 4) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_pos h (by nlinarith : 0 < 3 * n ^ 2 + 20 * n - 32)]

/-- In dimension five, for `u(x) = (1 - ‖x‖²)₊³` and `σ` the area of the unit sphere,
`∫ u² / ‖x‖⁴ = 1024 σ / 3003` and `∫ (Δu)² = 512 σ / 143`. The quotient of the two integrals is
`21 / 2`, larger than the constant `25 / 16` in Rellich's inequality. -/
example (hn : finrank ℝ E = 5) :
    ∫ x : E, (max (1 - ‖x‖ ^ 2) 0 ^ 3) ^ 2 / ‖x‖ ^ 4 ∂μ =
        μ.toSphere.real univ * (1024 / 3003) ∧
      ∫ x : E, Δ (fun y : E ↦ (max (1 - ‖y‖ ^ 2) 0 ^ 3 : ℝ)) x ^ 2 ∂μ =
        μ.toSphere.real univ * (512 / 143) ∧
      (∫ x : E, Δ (fun y : E ↦ (max (1 - ‖y‖ ^ 2) 0 ^ 3 : ℝ)) x ^ 2 ∂μ) /
        ∫ x : E, (max (1 - ‖x‖ ^ 2) 0 ^ 3) ^ 2 / ‖x‖ ^ 4 ∂μ = 21 / 2 ∧
      ((finrank ℝ E : ℝ) * (finrank ℝ E - 4) / 4) ^ 2 = 25 / 16 := by
  rw [integral_laplacian_sq_div_integral_sq_div_norm_pow_four hn.ge, integral_laplacian_sq,
    integral_sq_div_norm_pow_four hn.ge, μ.toSphere_real_apply_univ, hn]
  norm_num

/-- In dimension five Rellich's inequality is `(25 / 16) ∫ u² / ‖x‖⁴ ≤ ∫ (Δu)²`. -/
example (hn : finrank ℝ E = 5) {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u) :
    25 / 16 * ∫ x, u x ^ 2 / ‖x‖ ^ 4 ∂μ ≤ ∫ x, Δ u x ^ 2 ∂μ := by
  convert rellich_integral_le (μ := μ) (by omega) hu hc using 2
  norm_num [hn]

/-- In dimension six Rellich's inequality is `9 ∫ u² / ‖x‖⁴ ≤ ∫ (Δu)²`. -/
example (hn : finrank ℝ E = 6) {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u) :
    9 * ∫ x, u x ^ 2 / ‖x‖ ^ 4 ∂μ ≤ ∫ x, Δ u x ^ 2 ∂μ := by
  convert rellich_integral_le (μ := μ) (by omega) hu hc using 2
  norm_num [hn]

/-! ### Dimension at most four -/

/-- In dimension `n ≤ 4` there is no inequality `c ∫ u² / ‖x‖⁴ ≤ ∫ (Δu)²` with `c > 0` for all
compactly supported real `C²` functions `u`: the function `(1 - ‖x‖²)₊³` is one for which
`∫ u² / ‖x‖⁴` is infinite and `∫ (Δu)²` is finite. -/
theorem exists_lintegral_laplacian_sq_lt_top_and_lintegral_sq_div_eq_top (hn : finrank ℝ E ≤ 4) :
    ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
      ∫⁻ x, ‖Δ u x‖ₑ ^ 2 ∂μ < ∞ ∧ ∫⁻ x, ‖u x‖ₑ ^ 2 / ‖x‖ₑ ^ 4 ∂μ = ∞ := by
  have hu := contDiff_max_one_sub_norm_sq_pow_three (E := E)
  have hc := hasCompactSupport_max_one_sub_norm_sq_pow_three (E := E)
  refine ⟨_, hu, hc, ?_,
    hu.continuous.continuousAt.lintegral_enorm_sq_div_enorm_pow_four_eq_top (by simp) hn⟩
  have hD := hu.continuous_laplacian.integrable_sq_of_hasCompactSupport (μ := μ) hc.laplacian
  simpa only [Real.enorm_sq_eq_ofReal_sq] using hD.lintegral_lt_top

end TauCeti.Examples.Rellich
