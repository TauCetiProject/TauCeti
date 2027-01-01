/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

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
`1/12 ≤ (ess sup g)² Var ≤ 1` for log-concave densities on `ℝ`, and is attained by the uniform
densities on bounded nondegenerate intervals.

## Main results

* `TauCeti.inv_twelve_mul_essSup_sq_le_evariance`:
  `(12 (ess sup g)²)⁻¹ ≤ Var (volume.withDensity g)` for every probability density `g` on `ℝ`.

## References

* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Section 2.5.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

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

/-- The integrated bathtub inequality: if `g` has mass `1`, `m > 0`, `m a = 1 / 2` and the
pointwise bathtub inequality holds almost everywhere for `I = [c - a, c + a]`, then
`m · 2 a³ / 3 ≤ ∫ g(x) (x - c)² dx`. -/
private theorem ofReal_le_lintegral_mul_sub_sq {g : ℝ → ℝ≥0∞} (h1 : ∫⁻ x, g x = 1)
    {m a c : ℝ} (hm : 0 < m) (hma : m * a = 1 / 2)
    (hpt : ∀ᵐ x, (Icc (c - a) (c + a)).indicator (fun x ↦ ENNReal.ofReal (m * (x - c) ^ 2)) x +
      ENNReal.ofReal (a ^ 2) * g x ≤ g x * ENNReal.ofReal ((x - c) ^ 2) +
        (Icc (c - a) (c + a)).indicator (fun _ ↦ ENNReal.ofReal (a ^ 2 * m)) x) :
    ENNReal.ofReal (m * (2 * a ^ 3 / 3)) ≤ ∫⁻ x, g x * ENNReal.ofReal ((x - c) ^ 2) := by
  set I := Icc (c - a) (c + a)
  have hmI : Measurable fun x ↦ ENNReal.ofReal (m * (x - c) ^ 2) := by fun_prop
  -- The integrals of the two sides of the bathtub inequality.
  have hL : ∫⁻ x, (I.indicator (fun x ↦ ENNReal.ofReal (m * (x - c) ^ 2)) x +
      ENNReal.ofReal (a ^ 2) * g x) =
        ENNReal.ofReal (m * (2 * a ^ 3 / 3)) + ENNReal.ofReal (a ^ 2) := by
    rw [lintegral_add_left' ((hmI.indicator measurableSet_Icc).aemeasurable),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one,
      lintegral_indicator measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (fun x _ ↦ ENNReal.ofReal_mul hm.le),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Icc_ofReal_sub_sq c a,
      ← ENNReal.ofReal_mul hm.le]
  have hR : ∫⁻ x, (g x * ENNReal.ofReal ((x - c) ^ 2) +
      I.indicator (fun _ ↦ ENNReal.ofReal (a ^ 2 * m)) x) =
        (∫⁻ x, g x * ENNReal.ofReal ((x - c) ^ 2)) + ENNReal.ofReal (a ^ 2) := by
    rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Icc),
      lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity),
      show a ^ 2 * m * (c + a - (c - a)) = a ^ 2 by linear_combination (2 * a ^ 2) * hma]
  have hint := lintegral_mono_ae hpt
  rw [hL, hR] at hint
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hint

/-- The bathtub bound for a measurable density. The measurability hypothesis is removed in
`TauCeti.inv_twelve_mul_essSup_sq_le_lintegral_ofReal_sub_sq`. -/
private theorem inv_twelve_mul_essSup_sq_le_of_measurable {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (h1 : ∫⁻ x, g x = 1) (c : ℝ) :
    (12 * essSup g volume ^ 2)⁻¹ ≤ ∫⁻ x, ENNReal.ofReal ((x - c) ^ 2) ∂volume.withDensity g := by
  set M := essSup g volume
  rcases eq_or_ne M ∞ with hM | hM
  · simp [hM]
  have hM0 : M ≠ 0 := fun h0 ↦ by
    simp [(lintegral_eq_zero_iff hg).2 (ENNReal.essSup_eq_zero_iff.mp h0)] at h1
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
  rw [lintegral_withDensity_eq_lintegral_mul _ hg (by fun_prop)]
  calc (12 * M ^ 2)⁻¹ = ENNReal.ofReal (m * (2 * a ^ 3 / 3)) := by
        rw [hid, ← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_ofNat 12, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_inv_of_pos (by positivity)]
    _ ≤ ∫⁻ x, (g * fun x ↦ ENNReal.ofReal ((x - c) ^ 2)) x :=
        ofReal_le_lintegral_mul_sub_sq h1 hm hma hpt

/-- **The bathtub bound.** For a density `g` on `ℝ` of total mass `1`, measurable or not, the second
moment of `volume.withDensity g` about any point `c` is at least `(12 (ess sup g)²)⁻¹`. -/
theorem inv_twelve_mul_essSup_sq_le_lintegral_ofReal_sub_sq {g : ℝ → ℝ≥0∞}
    (h1 : ∫⁻ x, g x = 1) (c : ℝ) :
    (12 * essSup g volume ^ 2)⁻¹ ≤ ∫⁻ x, ENNReal.ofReal ((x - c) ^ 2) ∂volume.withDensity g := by
  -- Pass to a measurable minorant of the same mass.
  obtain ⟨g', hg', hle, heq⟩ := exists_measurable_le_lintegral_eq volume g
  calc (12 * essSup g volume ^ 2)⁻¹ ≤ (12 * essSup g' volume ^ 2)⁻¹ := by
        gcongr
        exact essSup_mono_ae (.of_forall hle)
    _ ≤ ∫⁻ x, ENNReal.ofReal ((x - c) ^ 2) ∂volume.withDensity g' :=
        inv_twelve_mul_essSup_sq_le_of_measurable hg' (heq.symm.trans h1) c
    _ ≤ ∫⁻ x, ENNReal.ofReal ((x - c) ^ 2) ∂volume.withDensity g :=
        lintegral_mono' (withDensity_mono (.of_forall hle)) le_rfl

/-- **A density bounded by `M` has variance at least `1 / (12 M²)`.** For a density `g` on `ℝ` of
total mass `1`, measurable or not, `(12 (ess sup g)²)⁻¹ ≤ Var (volume.withDensity g)`, in
`[0, ∞]`. Equality holds for the uniform densities on bounded nondegenerate intervals. -/
theorem inv_twelve_mul_essSup_sq_le_evariance {g : ℝ → ℝ≥0∞} (h1 : ∫⁻ x, g x = 1) :
    (12 * essSup g volume ^ 2)⁻¹ ≤ evariance id (volume.withDensity g) := by
  rw [evariance_eq_lintegral_ofReal]
  exact inv_twelve_mul_essSup_sq_le_lintegral_ofReal_sub_sq h1 _

end TauCeti
