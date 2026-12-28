/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Measure.RieszCapacity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Integral.Lebesgue.OrdConnected
import TauCeti.Topology.MetricSpace.Pseudo.Defs

/-!
# Riesz potential and energy of an interval

For `s < 1` and `x ∈ [a, b]`, the `s`-potential of Lebesgue measure on the interval is
`((x - a) ^ (1 - s) + (b - x) ^ (1 - s)) / (1 - s)`. Integrating once more gives the
energy of the interval. On `[0, 1]` it is `2 / ((1 - s) * (2 - s))`.

The two integrations use `TauCeti.lintegral_ofReal_rpow_rpow_Ioo` and
`TauCeti.lintegral_ofReal_rpow_Ioo`, respectively. Splitting the interval at `x` makes
`x` an endpoint of each piece. This point has Lebesgue measure zero even when the
kernel is infinite there.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The `s`-potential of Lebesgue measure on `[a, b]` at a point of the interval, for `s < 1`. -/
theorem setLIntegral_Icc_edist_rpow_neg {s a b x : ℝ} (hs : s < 1) (hx : x ∈ Icc a b) :
    ∫⁻ y in Icc a b, edist x y ^ (-s) =
      ENNReal.ofReal ((x - a) ^ (1 - s) / (1 - s)) +
      ENNReal.ofReal ((b - x) ^ (1 - s) / (1 - s)) := by
  let f (u : ℝ) := ENNReal.ofReal u ^ (-s)
  calc
    _ = (∫⁻ y in Icc a x, f (x - y)) + ∫⁻ y in Icc x b, f (y - x) := by
      rw [← setLIntegral_Icc_add_setLIntegral_Icc hx.1 hx.2 (measure_singleton x)]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
        simp only [f, Real.edist_eq_ofReal_sub_of_le hy.2]
      · refine setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
        simp only [f, edist_comm x y, Real.edist_eq_ofReal_sub_of_le hy.1]
    _ = _ := by
      rw [setLIntegral_Icc_comp_sub_left f, setLIntegral_Icc_comp_sub_right f, sub_self]
      have hpow {r : ℝ} (hr : 0 ≤ r) :=
        lintegral_ofReal_rpow_rpow_Ioo (b := 1) (p := -s) (by linarith) hr
      simpa only [f, restrict_Ioo_eq_restrict_Icc, Real.rpow_one, one_mul, neg_add_eq_sub] using
        congrArg₂ (· + ·) (hpow (sub_nonneg.2 hx.1)) (hpow (sub_nonneg.2 hx.2))

/-- The `s`-energy of Lebesgue measure on a real interval `[a, b]` for `a ≤ b` and `s < 1`. -/
theorem energy_volume_restrict_Icc {s a b : ℝ} (hs : s < 1) (hab : a ≤ b) :
    energy s (volume.restrict (Icc a b)) =
      ENNReal.ofReal (2 * (b - a) ^ (2 - s) / ((1 - s) * (2 - s))) := by
  let f (u : ℝ) := ENNReal.ofReal (u ^ (1 - s) / (1 - s))
  have h₁ : 0 < 1 - s := sub_pos.2 hs
  calc
    _ = ∫⁻ x in Icc a b, f (x - a) + f (b - x) := by
      rw [energy_def]
      exact setLIntegral_congr_fun measurableSet_Icc fun _ hx ↦
        setLIntegral_Icc_edist_rpow_neg hs hx
    _ = 2 * ∫⁻ u in Icc 0 (b - a), f u := by
      rw [lintegral_add_left (by unfold f; fun_prop), two_mul]
      simp only [setLIntegral_Icc_comp_sub_right f, setLIntegral_Icc_comp_sub_left f, sub_self]
    _ = _ := by
      simp only [f, div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.mpr h₁.le)]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← restrict_Ioo_eq_restrict_Icc,
        lintegral_ofReal_rpow_Ioo (by linarith) (sub_nonneg.2 hab),
        show 1 - s + 1 = 2 - s by ring]
      rw [← ENNReal.ofReal_mul' (by positivity),
        ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
      exact congrArg ENNReal.ofReal (by rw [mul_inv_rev]; ring)

end TauCeti
