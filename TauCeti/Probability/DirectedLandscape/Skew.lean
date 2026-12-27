/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DirectedLandscape.Basic
import TauCeti.Analysis.Bochner.CharFun.Basic

/-!
# Uniqueness of the skew correction

The one-point law determines the additive correction in the skew transformation of
Dauvergne, Ortmann and Virág, *The directed landscape*, Lemma 10.2(iv).
For `x = y = s = 0`, `t = 1` and unit slope, reversing the sign gives
`ℒ(0, 0; 1, 1) - 1`, whose distribution function at `a` is `F₂(a + 2)` instead of `F₂(a)`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.IsDirectedLandscape

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Ω → C(ForwardPair ℝ, ℝ)}

/-- For `s < t`, adding `a` to `ℒ(x + c s, s; y + c t, t)` restores the one-point law of
`ℒ(x, s; y, t)` exactly when `a` is the increase in parabolic cost under this shear. -/
theorem hasLaw_skew_iff (hL : IsDirectedLandscape P L) (c x y a : ℝ) {s t : ℝ} (hst : s < t) :
    HasLaw (fun ω ↦ L ω ⟨((x + c * s, s), (y + c * t, t)), hst⟩ + a)
      (tracyWidomTwoMeasure.map fun T ↦ (t - s) ^ (1 / 3 : ℝ) * T - (y - x) ^ 2 / (t - s)) P ↔
      a = ((y - x + c * (t - s)) ^ 2 - (y - x) ^ 2) / (t - s) := by
  constructor
  · intro ha
    let X := fun ω ↦ L ω ⟨((x + c * s, s), (y + c * t, t)), hst⟩
    have hX : AEMeasurable X P := (hL.hasLaw (x + c * s) (y + c * t) hst).aemeasurable
    have := (Measure.isProbabilityMeasure_map_iff hX).2 hL.isProbabilityMeasure
    refine Measure.eq_of_map_add_const_eq (P.map X) ?_
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX]
    exact ha.map_eq.trans (hL.hasLaw_skew c x y hst).map_eq.symm
  · rintro rfl
    exact hL.hasLaw_skew c x y hst

/-- With the opposite skew sign, `ℒ(0, 0; 1, 1) - 1` has distribution function
`a ↦ F₂(a + 2)`. -/
theorem measure_sub_one_le (hL : IsDirectedLandscape P L) (a : ℝ) :
    P {ω | L ω ⟨((0, 0), (1, 1)), zero_lt_one⟩ - 1 ≤ a} =
      ENNReal.ofReal (tracyWidomTwo (a + 2)) := by
  simp only [sub_le_iff_le_add, hL.measure_le, sub_zero, one_pow, div_one, Real.one_rpow]
  rw [add_assoc, one_add_one_eq_two]

/-- The opposite skew sign makes the distribution function of `ℒ(0, 0; 1, 1) - 1`
strictly larger than the GUE Tracy–Widom distribution function at every threshold. -/
theorem ofReal_tracyWidomTwo_lt_measure_sub_one_le (hL : IsDirectedLandscape P L) (a : ℝ) :
    ENNReal.ofReal (tracyWidomTwo a) <
      P {ω | L ω ⟨((0, 0), (1, 1)), zero_lt_one⟩ - 1 ≤ a} := by
  rw [hL.measure_sub_one_le, ENNReal.ofReal_lt_ofReal_iff (tracyWidomTwo_pos _)]
  exact strictMono_tracyWidomTwo (by linarith)

end TauCeti.IsDirectedLandscape
