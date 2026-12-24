/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Tail integrals of distribution functions

For `1 ≤ q < ∞` and a measure `μ`, the *tail integral* of an a.e. measurable function `u ≥ 0` is
`D_q(u) = ∫₀^∞ μ {u > t} ^ (1 / q) dt`, the normalized Lorentz gauge `‖u‖_{q, 1} / q`. When the
essential supremum `‖u‖_∞` is finite, the distribution function vanishes beyond it, so the
integral runs over `(0, ‖u‖_∞]` only, and Hölder's inequality on that interval dominates `D_q(u)`
by the *mixed norm* `‖u‖₁ ^ (1 / q) ‖u‖_∞ ^ (1 - 1 / q)`; when `‖u‖_∞ = ∞` the bound is trivial
unless `q = 1`, where it is the layer-cake formula. The two are not comparable in the other
direction in general when `q > 1`; at `q = 1` they coincide.

Conversely, tail integrals are approximated from below by cutting a function into layers. The
layer of `g : α → E` between the heights `s ≤ r`, the difference of its radial retractions at
`r` and at `s`, has `L¹` norm at most `(r - s) μ {‖g‖ > s}`; summing over equally spaced heights
gives a Riemann sum of the distribution function.

## Main declarations

* `TauCeti.setLIntegral_Ioi_measure_rpow_eq_Ioc`: for a finite essential supremum, the integral
  of a power of the distribution function over `(0, ∞)` reduces to `(0, ess sup u]`.
* `TauCeti.setLIntegral_measure_rpow_le_lintegral_rpow_mul_essSup_rpow`: the tail integral is at
  most the mixed norm.
* `TauCeti.lintegral_enorm_radialRetraction_sub_radialRetraction_le`: the `L¹` bound on a layer.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- Beyond a finite essential supremum of `u`, the distribution function `t ↦ μ {u > t}`
vanishes, so for `r > 0` the integral of its `r`-th power over `(0, ∞)` reduces to the bounded
interval `(0, ess sup u]`. -/
theorem setLIntegral_Ioi_measure_rpow_eq_Ioc {u : α → ℝ≥0∞} (hM : essSup u μ ≠ ∞)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < u x} ^ r =
      ∫⁻ t in Ioc 0 (essSup u μ).toReal, μ {x | ENNReal.ofReal t < u x} ^ r := by
  have hsupp : (fun t : ℝ ↦ μ {x | ENNReal.ofReal t < u x} ^ r).support ⊆
      Iic (essSup u μ).toReal := fun t ht ↦ by
    by_contra htM
    have htM' : (essSup u μ).toReal < t := not_le.1 htM
    have hMt : essSup u μ < ENNReal.ofReal t := by
      rwa [← ENNReal.ofReal_toReal hM,
        ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt htM')]
    have hnull : μ {x | ENNReal.ofReal t < u x} = 0 :=
      measure_mono_null (fun _ hx ↦ hMt.trans hx) (meas_essSup_lt (f := u))
    simp [hnull, ENNReal.zero_rpow_of_pos hr] at ht
  rw [← setLIntegral_eq_of_support_subset hsupp, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi]

/-- **The tail integral is at most the mixed norm.** For `1 ≤ q` and an a.e. measurable
`u : α → ℝ≥0∞`, `∫₀^∞ μ {u > t} ^ (1 / q) dt ≤ (∫ u dμ) ^ (1 / q) (ess sup u) ^ (1 - 1 / q)`.
The left side is the normalized Lorentz gauge `‖u‖_{q, 1} / q`. -/
theorem setLIntegral_measure_rpow_le_lintegral_rpow_mul_essSup_rpow {u : α → ℝ≥0∞}
    (hu : AEMeasurable u μ) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < u x} ^ (1 / q) ≤
      (∫⁻ x, u x ∂μ) ^ (1 / q) * essSup u μ ^ (1 - 1 / q) := by
  set φ : ℝ → ℝ≥0∞ := fun t ↦ μ {x | ENNReal.ofReal t < u x}
  set M := essSup u μ
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hexp : 0 ≤ 1 - 1 / q := sub_nonneg.2 (div_le_one_of_le₀ hq hq0.le)
  -- Layer cake: the distribution function integrates to the integral of `u`.
  have hlayer : ∫⁻ t in Ioi (0 : ℝ), φ t = ∫⁻ x, u x ∂μ := by
    simpa using (lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hu one_pos).symm
  rcases eq_or_ne M ∞ with hM | hM
  · -- An infinite essential supremum makes the right side infinite unless `q = 1`.
    rcases hq.eq_or_lt with rfl | hq1
    · simp [φ, hlayer]
    have hu0 : ∫⁻ x, u x ∂μ ≠ 0 := fun h0 ↦ by
      rw [lintegral_eq_zero_iff' hu] at h0
      simpa [M, hM] using essSup_le_of_ae_le (0 : ℝ≥0∞) h0.le
    rw [hM, ENNReal.top_rpow_of_pos (by rwa [sub_pos, div_lt_one hq0]),
      ENNReal.mul_top (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hu0) (by positivity)).ne']
    exact le_top
  -- Hölder's inequality on `(0, M]` for `φ` and the constant `1`, with exponents `1 / q` and
  -- `1 - 1 / q`.
  have hHolder := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict (Ioc 0 M.toReal))
    (μ.measurable_measure_ofReal_lt u).aemeasurable (aemeasurable_const (b := 1))
    (by positivity) hexp (add_sub_cancel _ 1)
  simp only [ENNReal.one_rpow, mul_one, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hM, one_mul] at hHolder
  rw [setLIntegral_Ioi_measure_rpow_eq_Ioc hM (by positivity)]
  refine hHolder.trans ?_
  gcongr
  rw [← hlayer]
  exact lintegral_mono_set Ioc_subset_Ioi_self

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The layer of `g : α → E` between the heights `s ≤ r`, the difference of its radial
retractions at `r` and at `s`, has `L¹` norm at most `(r - s) μ {‖g‖ > s}`. -/
theorem lintegral_enorm_radialRetraction_sub_radialRetraction_le (μ : Measure α) (g : α → E)
    {s r : ℝ≥0} (hsr : s ≤ r) :
    ∫⁻ x, ‖radialRetraction r (g x) - radialRetraction s (g x)‖ₑ ∂μ ≤
      ((r - s : ℝ≥0) : ℝ≥0∞) * μ {x | (s : ℝ≥0∞) < ‖g x‖ₑ} := by
  refine (lintegral_mono fun x ↦ ?_).trans (lintegral_indicator_const_le _ _)
  simpa only [indicator_apply, mem_ofPred_eq] using
    enorm_radialRetraction_sub_radialRetraction_le hsr (g x)

end TauCeti
