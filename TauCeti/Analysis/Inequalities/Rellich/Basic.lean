/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Inequalities.Hardy.Euclidean.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Rellich's inequality

Let `E` be a real inner product space of finite dimension `n ≥ 4`, with an additive Haar measure,
and let `u` be a compactly supported real `C²` function on `E`. Rellich's inequality is

`(n (n - 4) / 4)² ∫ u² / ‖x‖⁴ ≤ ∫ (Δu)²`.

For `n ≥ 5` both sides are finite. For `n = 4` the constant is zero and the inequality is trivial;
the integral of `u² / ‖x‖⁴` is then infinite unless `u` vanishes at the origin.
The constant is best possible (`TauCeti.rellich_sharp`, in the file
`TauCeti.Analysis.Inequalities.Rellich.Sharp`).

## Main results

* `TauCeti.integral_norm_gradient_sq_div_norm_sq_eq`: for `n ≥ 5`,
  `∫ ‖∇u‖² / ‖x‖² = -∫ u Δu / ‖x‖² - (n - 4) ∫ u² / ‖x‖⁴`.
* `TauCeti.rellich_integral_le`: Rellich's inequality between Bochner integrals, for `n ≥ 4`.
* `ContinuousAt.lintegral_enorm_sq_div_enorm_pow_four_eq_top`: for `n ≤ 4` the integral of
  `‖u‖² / ‖x‖⁴` is infinite when `u` is continuous at the origin and `u 0 ≠ 0`.
* `Continuous.lintegral_enorm_sq_div_enorm_pow_four_lt_top_iff`: for continuous compactly supported
  `u` with `u 0 ≠ 0`, the integral of `‖u‖² / ‖x‖⁴` is finite exactly when `n ≥ 5`.
* `TauCeti.rellich_le`: Rellich's inequality between extended integrals, for `n ≥ 4`.

## Method

Away from the origin, half the Laplacian of `‖x‖⁻²` is `-(n - 4) ‖x‖⁻⁴`, so the first result is the
weighted energy identity `∫ ρ ‖∇u‖² = (∫ u² Δρ) / 2 - ∫ ρ u Δu` for the singular weight
`ρ = ‖x‖⁻²`. It holds for the smooth weights `(‖x‖² + ε)⁻¹`, and dominated convergence lets `ε`
tend to zero, because `‖x‖⁻⁴` is locally integrable when `n ≥ 5`. In particular `u` need not vanish
at the origin, and no cutoff is needed.

Write `k = n (n - 4) / 4` and `I = ∫ u² / ‖x‖⁴`. Hardy's inequality with weight `‖x‖⁻²` bounds
`∫ ‖∇u‖² / ‖x‖²` below by `((n - 4) / 2)² I`, and `((n - 4) / 2)² + (n - 4) = k`, so
`k I ≤ -∫ u Δu / ‖x‖²`. Integrating `-2 k u Δu / ‖x‖² ≤ k² u² / ‖x‖⁴ + (Δu)²` then gives
`2 k² I ≤ k² I + ∫ (Δu)²`.

## References

* A. Bazan and W. Neves, *The Hardy and Caffarelli–Kohn–Nirenberg inequalities revisited*,
  arXiv:1007.2005v1, 2010, Theorem 4.1. The proof here is a different one.
-/

public section

namespace TauCeti

open MeasureTheory Module Filter Set
open scoped ContDiff Laplacian Gradient Topology ENNReal

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For continuous compactly supported `u` in dimension at least five, `u² / ‖x‖⁴` is
integrable. -/
private theorem integrable_sq_div_norm_pow_four {u : E → ℝ} (hn : 5 ≤ finrank ℝ E)
    (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable (fun x ↦ u x ^ 2 / ‖x‖ ^ 4) μ :=
  integrable_div_norm_pow (g := fun x ↦ u x ^ 2) hn (hu.pow 2)
    (hc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp))

variable {F : Type*} [NormedAddGroup F] {u : E → F}

/-- **Divergence of the integral in Rellich's inequality.** In dimension at most four, the integral
of `‖u‖² / ‖x‖⁴` is infinite for every `u` with values in a normed group that is continuous at the
origin with `u 0 ≠ 0`. -/
theorem _root_.ContinuousAt.lintegral_enorm_sq_div_enorm_pow_four_eq_top (hu : ContinuousAt u 0)
    (h0 : u 0 ≠ 0) (hn : finrank ℝ E ≤ 4) : ∫⁻ x, ‖u x‖ₑ ^ 2 / ‖x‖ₑ ^ 4 ∂μ = ⊤ :=
  ((ENNReal.continuous_pow 2).continuousAt.comp hu.eNorm).lowerSemicontinuousAt
    |>.lintegral_div_enorm_pow_eq_top (by simpa using h0) four_ne_zero hn

omit [FiniteDimensional ℝ E] in
/-- **Finiteness of the integral in Rellich's inequality.** For a continuous compactly supported
function `u` with values in a normed group and `u 0 ≠ 0`, the integral of `‖u‖² / ‖x‖⁴` is finite
exactly when the dimension is at least five. -/
theorem _root_.Continuous.lintegral_enorm_sq_div_enorm_pow_four_lt_top_iff (hu : Continuous u)
    (hc : HasCompactSupport u) (h0 : u 0 ≠ 0) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 / ‖x‖ₑ ^ 4 ∂μ < ⊤ ↔ 5 ≤ finrank ℝ E := by
  have : FiniteDimensional ℝ E :=
    (hc.eq_zero_or_finiteDimensional ℝ hu).resolve_left fun h ↦ h0 (congrFun h 0)
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · by_contra! hn
    exact h.ne (hu.continuousAt.lintegral_enorm_sq_div_enorm_pow_four_eq_top h0 (by omega))
  · have h (x : E) : ‖u x‖ₑ ^ 2 = ENNReal.ofReal (‖u x‖ ^ 2) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [h]
    rw [lintegral_ofReal_div_enorm_pow_eq (g := fun x ↦ ‖u x‖ ^ 2) hn (hu.norm.pow 2)
      (hc.comp_left (g := fun v : F ↦ ‖v‖ ^ 2) (by simp)) fun x ↦ sq_nonneg _]
    exact ENNReal.ofReal_lt_top

end NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Laplacian of the regularized inverse-square weight `(‖x‖² + ε)⁻¹`. -/
private theorem laplacian_inv_norm_sq_add {ε : ℝ} (hε : 0 < ε) (x : E) :
    Δ (fun y : E ↦ (‖y‖ ^ 2 + ε)⁻¹) x =
      8 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 3 - 2 * finrank ℝ E / (‖x‖ ^ 2 + ε) ^ 2 := by
  have hx : ‖x‖ ^ 2 + ε ≠ 0 := by positivity
  have hd (k : ℕ) := congrFun (iter_deriv_inv_linear k (1 : ℝ) ε) (‖x‖ ^ 2)
  have hd₁ : deriv (fun t : ℝ ↦ (t + ε)⁻¹) (‖x‖ ^ 2) = -(‖x‖ ^ 2 + ε) ^ (-2 : ℤ) := by
    simpa using hd 1
  have hd₂ : deriv (deriv fun t : ℝ ↦ (t + ε)⁻¹) (‖x‖ ^ 2) = 2 * (‖x‖ ^ 2 + ε) ^ (-3 : ℤ) := by
    simpa using hd 2
  have hC : ContDiffAt ℝ 2 (fun t : ℝ ↦ (t + ε)⁻¹) (‖x‖ ^ 2) :=
    (contDiffAt_id.add contDiffAt_const).inv hx
  rw [hC.laplacian_comp_norm_sq, hd₂, hd₁]
  field_simp
  ring

/-- The Laplacians of the weights `(‖x‖² + ε)⁻¹` are bounded by `(8 + 2 n) / ‖x‖⁴`, uniformly in
`ε`. -/
private theorem abs_laplacian_inv_norm_sq_add_le {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    |Δ (fun y : E ↦ (‖y‖ ^ 2 + ε)⁻¹) x| ≤ (8 + 2 * finrank ℝ E) / ‖x‖ ^ 4 := by
  have h₁ : 8 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 3 ≤ 8 / ‖x‖ ^ 4 := by
    calc 8 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 3 ≤ 8 * ‖x‖ ^ 2 / (‖x‖ ^ 2) ^ 3 := by
          gcongr; linarith
      _ = 8 / ‖x‖ ^ 4 := by field_simp
  have h₂ : 2 * finrank ℝ E / (‖x‖ ^ 2 + ε) ^ 2 ≤ 2 * finrank ℝ E / ‖x‖ ^ 4 := by
    calc 2 * finrank ℝ E / (‖x‖ ^ 2 + ε) ^ 2 ≤ 2 * finrank ℝ E / (‖x‖ ^ 2) ^ 2 := by
          gcongr; linarith
      _ = 2 * finrank ℝ E / ‖x‖ ^ 4 := by rw [← pow_mul]
  rw [laplacian_inv_norm_sq_add hε, add_div]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
    rw [abs_of_nonneg (by positivity)] <;> assumption

/-- As `ε → 0`, the Laplacian of `(‖x‖² + ε)⁻¹` tends to that of `‖x‖⁻²`. -/
private theorem tendsto_laplacian_inv_norm_sq_add {x : E} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ Δ (fun y : E ↦ (‖y‖ ^ 2 + ε)⁻¹) x) (𝓝[>] 0)
      (𝓝 (-(2 * (finrank ℝ E - 4)) / ‖x‖ ^ 4)) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hcont : ContinuousAt (fun ε : ℝ ↦
      8 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 3 - 2 * finrank ℝ E / (‖x‖ ^ 2 + ε) ^ 2) 0 := by
    fun_prop (disch := simp [hr])
  have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h0 : 8 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + 0) ^ 3 - 2 * finrank ℝ E / (‖x‖ ^ 2 + 0) ^ 2 =
      -(2 * (finrank ℝ E - 4)) / ‖x‖ ^ 4 := by
    field_simp
    ring
  rw [h0] at h
  exact h.congr' <| eventually_mem_nhdsWithin.mono fun ε hε ↦
    (laplacian_inv_norm_sq_add hε x).symm

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ}

/-- Integrals against the regularized weights `(‖x‖² + ε)⁻¹` tend to the integral against
`‖x‖⁻²`. -/
private theorem tendsto_integral_inv_norm_sq_add_mul (hn : 3 ≤ finrank ℝ E) {g : E → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun ε : ℝ ↦ ∫ x, (‖x‖ ^ 2 + ε)⁻¹ * g x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, g x / ‖x‖ ^ 2 ∂μ)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x / ‖x‖ ^ 2‖)
    (.of_forall fun ε ↦ by fun_prop) ?_ (integrable_div_norm_pow hn hg hgc).norm ?_
  · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [μ.ae_ne 0] with x hx
    rw [norm_mul, norm_div, div_eq_inv_mul, norm_inv, Real.norm_of_nonneg (by positivity),
      norm_pow, norm_norm]
    gcongr
    linarith
  · filter_upwards [μ.ae_ne 0] with x hx
    have hcont : ContinuousAt (fun ε : ℝ ↦ (‖x‖ ^ 2 + ε)⁻¹ * g x) 0 := by
      fun_prop (disch := simp [hx])
    simpa [div_eq_inv_mul] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- The integrals of `u²` against the Laplacians of the regularized weights `(‖x‖² + ε)⁻¹` tend to
the integral against the Laplacian `-2 (n - 4) ‖x‖⁻⁴` of `‖x‖⁻²`. -/
private theorem tendsto_integral_sq_mul_laplacian_inv_norm_sq_add (hn : 5 ≤ finrank ℝ E)
    (hu : Continuous u) (hc : HasCompactSupport u) :
    Tendsto (fun ε : ℝ ↦ ∫ x, u x ^ 2 * Δ (fun y : E ↦ (‖y‖ ^ 2 + ε)⁻¹) x ∂μ) (𝓝[>] 0)
      (𝓝 (-(2 * (finrank ℝ E - 4)) * ∫ x, u x ^ 2 / ‖x‖ ^ 4 ∂μ)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ (8 + 2 * finrank ℝ E) * (u x ^ 2 / ‖x‖ ^ 4)) ?_ ?_
    ((integrable_sq_div_norm_pow_four hn hu hc).const_mul _) ?_
  · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp_rw [laplacian_inv_norm_sq_add hε]
    have := hu.measurable
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [μ.ae_ne 0] with x hx
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg (u x)), Real.norm_eq_abs, mul_div_left_comm]
    gcongr
    exact abs_laplacian_inv_norm_sq_add_le hε hx
  · filter_upwards [μ.ae_ne 0] with x hx
    rw [mul_div_left_comm]
    exact (tendsto_laplacian_inv_norm_sq_add hx).const_mul _

/-- **The inverse-square weighted energy identity.** For a compactly supported real `C²` function
`u` on an inner product space of dimension `n ≥ 5`,
`∫ ‖∇u‖² / ‖x‖² = -∫ u Δu / ‖x‖² - (n - 4) ∫ u² / ‖x‖⁴`. The function `u` need not vanish at the
origin. -/
theorem integral_norm_gradient_sq_div_norm_sq_eq (hn : 5 ≤ finrank ℝ E) (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) :
    ∫ x, ‖∇ u x‖ ^ 2 / ‖x‖ ^ 2 ∂μ =
      -(∫ x, u x * Δ u x / ‖x‖ ^ 2 ∂μ) - (finrank ℝ E - 4) * ∫ x, u x ^ 2 / ‖x‖ ^ 4 ∂μ := by
  have hgu : Continuous (∇ u) := (hu.of_le one_le_two).continuous_gradient one_ne_zero
  have hA := tendsto_integral_inv_norm_sq_add_mul (μ := μ) (g := fun x ↦ ‖∇ u x‖ ^ 2) (by omega)
    (hgu.norm.pow 2) (hc.gradient.comp_left (g := fun v : E ↦ ‖v‖ ^ 2) (by simp))
  have hB := tendsto_integral_inv_norm_sq_add_mul (μ := μ) (g := fun x ↦ u x * Δ u x) (by omega)
    (hu.continuous.mul hu.continuous_laplacian) hc.mul_right
  have hC := tendsto_integral_sq_mul_laplacian_inv_norm_sq_add (μ := μ) hn hu.continuous hc
  -- pass to the limit in the weighted energy identity for the regularized weights
  have hlim := tendsto_nhds_unique_of_eventuallyEq hA ((hC.div_const 2).sub hB) <| by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hρ : ContDiff ℝ 2 fun x : E ↦ (‖x‖ ^ 2 + ε)⁻¹ :=
      ((contDiff_norm_sq ℝ).add contDiff_const).inv fun x ↦ by positivity
    simpa only [mul_assoc] using
      integral_mul_norm_gradient_sq_eq (μ := μ) hu hc fun x _ ↦ hρ.contDiffAt
  rw [hlim]
  ring

/-- The integrands of the weighted Hardy inequality for exponent `2`, as real functions. -/
private theorem enorm_rpow_two_mul_ofReal_norm_rpow_neg {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] (v : F) (x : G) (m : ℕ) :
    ‖v‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (-(m : ℝ))) =
      ENNReal.ofReal (‖v‖ ^ 2 / ‖x‖ ^ m) := by
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg v),
    ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg (norm_nonneg x), Real.rpow_natCast,
    div_eq_mul_inv]

/-- Hardy's inequality with weight `‖x‖⁻²` and exponent `2`, between Bochner integrals. -/
private theorem hardy_inv_norm_sq_integral_le (hn : 5 ≤ finrank ℝ E) (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) :
    (((finrank ℝ E : ℝ) - 4) / 2) ^ 2 * ∫ x, u x ^ 2 / ‖x‖ ^ 4 ∂μ ≤
      ∫ x, ‖∇ u x‖ ^ 2 / ‖x‖ ^ 2 ∂μ := by
  have hn' : (5 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have h := hardy_fderiv_rpow_weight_le (μ := μ) (p := 2) (s := -2) one_le_two hu
    (.inl ⟨by linarith, hc⟩)
  -- both integrands of Hardy's inequality are integrable real functions
  have hI : Integrable (fun x ↦ ‖u x‖ ^ 2 / ‖x‖ ^ 4) μ :=
    integrable_sq_div_norm_pow_four hn hu.continuous.norm hc.norm
  have hJ : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2 / ‖x‖ ^ 2) μ :=
    integrable_div_norm_pow (g := fun x ↦ ‖fderiv ℝ u x‖ ^ 2) (by omega)
      ((hu.continuous_fderiv one_ne_zero).norm.pow 2)
      ((hc.fderiv ℝ).comp_left (g := fun t : E →L[ℝ] ℝ ↦ ‖t‖ ^ 2) (by simp))
  have hs (x : E) : ‖x‖ ^ (-2 - 2 : ℝ) = ‖x‖ ^ (-((4 : ℕ) : ℝ)) := by norm_num
  have hs' (x : E) : ‖x‖ ^ (-2 : ℝ) = ‖x‖ ^ (-((2 : ℕ) : ℝ)) := by norm_cast
  simp_rw [hs, hs', enorm_rpow_two_mul_ofReal_norm_rpow_neg] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun x ↦ by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hJ (.of_forall fun x ↦ by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (integral_nonneg fun x ↦ by positivity)),
    abs_of_pos (by linarith), Real.rpow_two] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp_rw [norm_gradient_eq_norm_fderiv]
  have h4 : (0 : ℝ) < finrank ℝ E - 4 := by linarith
  have hC : (((finrank ℝ E : ℝ) - 4) / 2) ^ 2 * (2 / ((finrank ℝ E : ℝ) + -2 - 2)) ^ 2 = 1 := by
    rw [show (finrank ℝ E : ℝ) + -2 - 2 = finrank ℝ E - 4 by ring]
    field_simp
  calc _ ≤ (((finrank ℝ E : ℝ) - 4) / 2) ^ 2 * _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by rw [← mul_assoc, hC, one_mul]

/-- **Rellich's inequality** between Bochner integrals. For a compactly supported real `C²`
function `u` on an inner product space of dimension `n ≥ 4`,
`(n (n - 4) / 4)² ∫ u² / ‖x‖⁴ ≤ ∫ (Δu)²`. For `n = 4` the constant is zero and the statement is
trivial. -/
theorem rellich_integral_le (hn : 4 ≤ finrank ℝ E) (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) :
    ((finrank ℝ E : ℝ) * (finrank ℝ E - 4) / 4) ^ 2 * ∫ x, u x ^ 2 / ‖x‖ ^ 4 ∂μ ≤
      ∫ x, Δ u x ^ 2 ∂μ := by
  obtain hn4 | hn := hn.eq_or_lt
  · simpa [← hn4] using integral_nonneg fun x ↦ sq_nonneg (Δ u x)
  have hn' : (5 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  set k : ℝ := (finrank ℝ E : ℝ) * (finrank ℝ E - 4) / 4 with hk
  have hk0 : 0 ≤ k := by
    have : (0 : ℝ) ≤ finrank ℝ E - 4 := by linarith
    positivity
  have hI := integrable_sq_div_norm_pow_four (μ := μ) hn hu.continuous hc
  have hJ : Integrable (fun x ↦ u x * Δ u x / ‖x‖ ^ 2) μ :=
    integrable_div_norm_pow (by omega) (hu.continuous.mul hu.continuous_laplacian) hc.mul_right
  have hD : Integrable (fun x ↦ Δ u x ^ 2) μ :=
    hu.continuous_laplacian.integrable_sq_of_hasCompactSupport hc.laplacian
  have hid := integral_norm_gradient_sq_div_norm_sq_eq (μ := μ) hn hu hc
  have hH := hardy_inv_norm_sq_integral_le (μ := μ) hn (hu.of_le one_le_two) hc
  -- Hardy's inequality turns the energy identity into a lower bound for `-∫ u Δu / ‖x‖²`
  have hlow : k * ∫ x, u x ^ 2 / ‖x‖ ^ 4 ∂μ ≤ -∫ x, u x * Δ u x / ‖x‖ ^ 2 ∂μ := by
    rw [hid] at hH
    rw [hk]
    linarith
  have hup : 2 * k * -(∫ x, u x * Δ u x / ‖x‖ ^ 2 ∂μ) ≤
      k ^ 2 * (∫ x, u x ^ 2 / ‖x‖ ^ 4 ∂μ) + ∫ x, Δ u x ^ 2 ∂μ := by
    rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI.const_mul _) hD]
    refine integral_mono (hJ.neg.const_mul _) ((hI.const_mul _).add hD) fun x ↦ ?_
    have h4 : u x ^ 2 / ‖x‖ ^ 4 = (u x / ‖x‖ ^ 2) ^ 2 := by rw [div_pow, ← pow_mul]
    simp only [h4, mul_div_right_comm]
    nlinarith [sq_nonneg (k * (u x / ‖x‖ ^ 2) + Δ u x)]
  nlinarith [mul_le_mul_of_nonneg_left hlow hk0]

/-- **Rellich's inequality.** For a compactly supported real `C²` function `u` on an inner product
space of dimension `n ≥ 4`, `(n (n - 4) / 4)² ∫ u² / ‖x‖⁴ ≤ ∫ (Δu)²`, as extended integrals. For
`n = 4` the constant is zero and the statement is trivial. -/
theorem rellich_le (hn : 4 ≤ finrank ℝ E) (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u) :
    ENNReal.ofReal (((finrank ℝ E : ℝ) * (finrank ℝ E - 4) / 4) ^ 2) *
        ∫⁻ x, ‖u x‖ₑ ^ 2 / ‖x‖ₑ ^ 4 ∂μ ≤
      ∫⁻ x, ‖Δ u x‖ₑ ^ 2 ∂μ := by
  obtain hn4 | hn5 := hn.eq_or_lt
  · simp [← hn4]
  have hD : Integrable (fun x ↦ Δ u x ^ 2) μ :=
    hu.continuous_laplacian.integrable_sq_of_hasCompactSupport hc.laplacian
  simp_rw [Real.enorm_sq_eq_ofReal_sq]
  rw [lintegral_ofReal_div_enorm_pow_eq (g := fun x ↦ u x ^ 2) hn5 (hu.continuous.pow 2)
      (hc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)) fun x ↦ sq_nonneg _,
    ← ofReal_integral_eq_lintegral_ofReal hD (.of_forall fun x ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (rellich_integral_le hn hu hc)

end TauCeti
