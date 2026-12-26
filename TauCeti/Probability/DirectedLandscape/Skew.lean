/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DirectedLandscape.Basic

/-!
# Uniqueness of the skew correction

The one-point law determines the additive correction in the skew transformation of
Dauvergne, Ortmann and Virág, *The directed landscape*, Lemma 10.2(iv).
At unit slope and duration, reversing its sign shifts the distribution function by two.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.IsDirectedLandscape

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Ω → C(ForwardPair ℝ, ℝ)}

/-- Only the difference of the two parabolic costs restores the original one-point law
after a spatial shear. Equality of the distribution functions at zero already forces it. -/
theorem hasLaw_skew_iff (hL : IsDirectedLandscape P L) (c x y a : ℝ) {s t : ℝ} (hst : s < t) :
    HasLaw (fun ω ↦ L ω ⟨((x + c * s, s), (y + c * t, t)), hst⟩ + a)
      (tracyWidomTwoMeasure.map fun T ↦ (t - s) ^ (1 / 3 : ℝ) * T - (y - x) ^ 2 / (t - s)) P ↔
      a = ((y - x + c * (t - s)) ^ 2 - (y - x) ^ 2) / (t - s) := by
  constructor
  · intro ha
    have he := (ha.measure_eq (p := (· ≤ (0 : ℝ))) measurableSet_Iic).trans
      ((hL.hasLaw_skew c x y hst).measure_eq (p := (· ≤ (0 : ℝ))) measurableSet_Iic).symm
    simp only [← le_sub_iff_add_le, hL.measure_le] at he
    have he' := congrArg ENNReal.toReal he
    simp only [ENNReal.toReal_ofReal (tracyWidomTwo_pos _).le] at he'
    have hp := Real.rpow_pos_of_pos (sub_pos.mpr hst) (1 / 3 : ℝ)
    exact sub_right_injective (add_right_cancel
      ((div_left_inj₀ hp.ne').mp (strictMono_tracyWidomTwo.injective he')))
  · rintro rfl
    exact hL.hasLaw_skew c x y hst

/-- With the opposite sign at unit slope from the origin to time one, the distribution
function is strictly larger than the GUE Tracy–Widom distribution function everywhere. -/
theorem measure_le_wrongSkew (hL : IsDirectedLandscape P L) (a : ℝ) :
    P {ω | L ω ⟨((0, 0), (1, 1)), zero_lt_one⟩ - 1 ≤ a} =
      ENNReal.ofReal (tracyWidomTwo (a + 2)) ∧
    ENNReal.ofReal (tracyWidomTwo a) <
      P {ω | L ω ⟨((0, 0), (1, 1)), zero_lt_one⟩ - 1 ≤ a} := by
  simp only [sub_le_iff_le_add, hL.measure_le, sub_zero, one_pow, div_one, Real.one_rpow]
  rw [add_assoc, one_add_one_eq_two]
  exact ⟨rfl, ENNReal.ofReal_lt_ofReal_iff (tracyWidomTwo_pos _)
    |>.mpr (strictMono_tracyWidomTwo (by linarith))⟩

end TauCeti.IsDirectedLandscape
