/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The variance of a law with a bounded density

A probability density `g` on `ℝ` bounded by `M` spreads its mass over a set of length at least
`1 / M`. Among such densities, the variance about any point `c` is smallest for the uniform density
`M` on the interval of length `1 / M` centred at `c`, whose variance is `1 / (12 M²)`. Hence every
probability measure with density `g` has variance at least `1 / (12 (ess sup g)²)`.

The proof is the bathtub principle: with `a = 1 / (2M)` and `I = [c - a, c + a]`,
`((x - c)² - a²) (g(x) - M 1_I(x)) ≥ 0` pointwise, and integrating gives
`∫ (x - c)² g ≥ M ∫_I (x - c)² = 1 / (12 M²)`.

No log-concavity is assumed: this is the lower half of the two-sided bound
`1/12 ≤ (ess sup g)² Var ≤ 1` for log-concave densities on `ℝ`, and is attained by uniform
densities.

## Main results

* `ProbabilityTheory.inv_twelve_mul_essSup_sq_le_evariance`:
  `(12 (ess sup g)²)⁻¹ ≤ Var (volume.withDensity g)` for every probability density `g` on `ℝ`.

## References

* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Section 2.5.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-- The integral of `(x - c)²` over `[c - a, c + a]` is `2 a³ / 3`. -/
private theorem lintegral_Icc_ofReal_sq_sub (c : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x in Icc (c - a) (c + a), ENNReal.ofReal ((x - c) ^ 2) = ENNReal.ofReal (2 * a ^ 3 / 3) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - c) ^ 2).integrableOn_Icc)
      (.of_forall fun _ ↦ sq_nonneg _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2), integral_pow]
  congr 1
  ring

/-- The pointwise bathtub inequality: for `0 ≤ r ≤ m`, `a ≥ 0` and `I = [c - a, c + a]`,
`m (x - c)² 1_I(x) + a² r ≤ r (x - c)² + a² m 1_I(x)`. -/
private theorem indicator_add_le_add_indicator {r m a c x : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ m)
    (ha : 0 ≤ a) :
    (Icc (c - a) (c + a)).indicator (fun x ↦ ENNReal.ofReal (m * (x - c) ^ 2)) x +
      ENNReal.ofReal (a ^ 2) * ENNReal.ofReal r ≤
        ENNReal.ofReal r * ENNReal.ofReal ((x - c) ^ 2) +
          (Icc (c - a) (c + a)).indicator (fun _ ↦ ENNReal.ofReal (a ^ 2 * m)) x := by
  have hm : 0 ≤ m := hr0.trans hr
  by_cases hxI : x ∈ Icc (c - a) (c + a)
  · rw [indicator_of_mem hxI, indicator_of_mem hxI, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hxa : (x - c) ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [hxI.1]) (by linarith [hxI.2])
    nlinarith
  · have hxa : a ^ 2 ≤ (x - c) ^ 2 := by
      simp only [mem_Icc, not_and_or, not_le] at hxI
      rcases hxI with h | h <;> nlinarith
    rw [indicator_of_notMem hxI, indicator_of_notMem hxI, zero_add, add_zero,
      mul_comm (ENNReal.ofReal r)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hxa) _

/-- **The bathtub bound.** For a probability density `g` on `ℝ`, the second moment of
`volume.withDensity g` about any point `c` is at least `(12 (ess sup g)²)⁻¹`. -/
theorem inv_twelve_mul_essSup_sq_le_lintegral_ofReal_sq_sub {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g)
    (h1 : ∫⁻ x, g x = 1) (c : ℝ) :
    (12 * essSup g volume ^ 2)⁻¹ ≤ ∫⁻ x, ENNReal.ofReal ((x - c) ^ 2) ∂volume.withDensity g := by
  set M := essSup g volume with hM_def
  rcases eq_or_ne M ∞ with hM | hM
  · simp [hM]
  have hM0 : M ≠ 0 := by
    intro h0
    have : ∫⁻ x, g x = 0 := lintegral_eq_zero_iff' hg |>.2 <|
      (ENNReal.ae_le_essSup g).mono fun x hx ↦ le_antisymm (by simpa [← hM_def, h0] using hx)
        bot_le
    simp [this] at h1
  set m := M.toReal
  have hm : 0 < m := ENNReal.toReal_pos hM0 hM
  set a := 1 / (2 * m)
  have ha : 0 < a := by positivity
  have hma : m * a = 1 / 2 := by
    simp only [a]
    field_simp
  have hid : m * (2 * a ^ 3 / 3) = (12 * m ^ 2)⁻¹ := by
    simp only [a]
    field_simp
    ring
  set I := Icc (c - a) (c + a)
  -- The bathtub inequality, pointwise.
  have hpt : ∀ᵐ x, I.indicator (fun x ↦ ENNReal.ofReal (m * (x - c) ^ 2)) x +
      ENNReal.ofReal (a ^ 2) * g x ≤
        g x * ENNReal.ofReal ((x - c) ^ 2) +
          I.indicator (fun _ ↦ ENNReal.ofReal (a ^ 2 * m)) x := by
    filter_upwards [ENNReal.ae_le_essSup g] with x hx
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hM hx)]
    exact indicator_add_le_add_indicator ENNReal.toReal_nonneg (ENNReal.toReal_mono hM hx) ha.le
  have hmeas : AEMeasurable fun x ↦ g x * ENNReal.ofReal ((x - c) ^ 2) :=
    hg.mul (by fun_prop)
  have hint := lintegral_mono_ae hpt
  have hmI : Measurable fun x ↦ ENNReal.ofReal (m * (x - c) ^ 2) := by fun_prop
  rw [lintegral_add_left' ((hmI.indicator measurableSet_Icc).aemeasurable),
    lintegral_indicator measurableSet_Icc,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one,
    lintegral_add_left' hmeas, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
    setLIntegral_congr_fun measurableSet_Icc (fun x _ ↦ ENNReal.ofReal_mul hm.le),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Icc_ofReal_sq_sub c ha.le,
    ← ENNReal.ofReal_mul hm.le, ← ENNReal.ofReal_mul (by positivity),
    show a ^ 2 * m * (c + a - (c - a)) = a ^ 2 by linear_combination (2 * a ^ 2) * hma] at hint
  rw [lintegral_withDensity_eq_lintegral_mul₀ hg (by fun_prop)]
  have hkey := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hint
  calc (12 * M ^ 2)⁻¹ = ENNReal.ofReal (m * (2 * a ^ 3 / 3)) := by
        rw [hid, ← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_ofNat 12, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_inv_of_pos (by positivity)]
    _ ≤ ∫⁻ x, (g * fun x ↦ ENNReal.ofReal ((x - c) ^ 2)) x := hkey

/-- **A density bounded by `M` has variance at least `1 / (12 M²)`.** For a probability density
`g` on `ℝ`, `(12 (ess sup g)²)⁻¹ ≤ Var (volume.withDensity g)`, in `[0, ∞]`. Equality holds for
uniform densities. -/
theorem inv_twelve_mul_essSup_sq_le_evariance {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g)
    (h1 : ∫⁻ x, g x = 1) :
    (12 * essSup g volume ^ 2)⁻¹ ≤ evariance id (volume.withDensity g) := by
  rw [evariance_eq_lintegral_ofReal]
  exact inv_twelve_mul_essSup_sq_le_lintegral_ofReal_sq_sub hg h1 _

end ProbabilityTheory
