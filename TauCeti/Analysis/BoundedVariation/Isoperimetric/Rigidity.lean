/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Isoperimetric
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Isoperimetric.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Inequality

/-!
# Rigidity in the sharp isoperimetric inequality

For a Lebesgue-measurable set `s` of finite positive volume in a real inner product space `E` of
positive dimension `n`, the sharp isoperimetric inequality reads `nⁿ ω_n |s|ⁿ⁻¹ ≤ P(s)ⁿ`, where
`ω_n` is the volume of the unit ball
(`MeasureTheory.NullMeasurableSet.finrank_pow_mul_volume_ball_mul_volume_pow_le_perimeter_pow`).
This file proves that equality holds exactly for the sets that agree almost everywhere with an
open ball of positive radius
(`MeasureTheory.NullMeasurableSet.perimeter_pow_eq_iff_exists_ae_eq_ball`). No boundedness,
connectedness, convexity or regularity of `s` is assumed, and the conclusion is only up to null
sets: the punctured ball attains equality.

The argument follows De Giorgi's. If `s` attains equality, then so does every Steiner symmetral
`S_e s`, which has the volume of `s` and, by Steiner's inequality, no larger perimeter; hence
`P(S_e s) = P(s)` in every direction `e`. Equality in Steiner's inequality forces almost every line
section of `s` to be an interval
(`TauCeti.ae_lineSection_ordConnected_of_perimeter_le_perimeter_steinerSymmetrization`), so `s`
agrees almost everywhere with a convex body, and convex rigidity makes that body a ball
(`perimeter_pow_eq_iff_exists_ae_eq_ball_of_ae_lineSection_ordConnected`).

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, §14.2.
* F. Cagnetti, M. Colombo, G. De Philippis, F. Maggi, *Rigidity of equality cases in Steiner's
  perimeter inequality*, Anal. PDE **7** (2014), §1.2 and Theorem A.
-/

public section

open MeasureTheory Metric Module
open scoped ENNReal

namespace MeasureTheory.NullMeasurableSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- **Isoperimetric rigidity.** In positive dimension `n`, a Lebesgue-measurable set `s` of finite
positive volume attains equality `P(s)ⁿ = nⁿ ω_n |s|ⁿ⁻¹` in the sharp isoperimetric inequality
exactly when it agrees almost everywhere with an open ball of positive radius. -/
theorem perimeter_pow_eq_iff_exists_ae_eq_ball (hs : NullMeasurableSet s volume)
    (hn : finrank ℝ E ≠ 0) (hpos : 0 < volume s) (hfin : volume s ≠ ∞) :
    TauCeti.perimeter volume ⊤ s ^ finrank ℝ E =
        (finrank ℝ E : ℝ≥0∞) ^ finrank ℝ E * volume (ball (0 : E) 1) *
          volume s ^ (finrank ℝ E - 1) ↔
      ∃ c : E, ∃ r : ℝ, 0 < r ∧ s =ᵐ[volume] ball c r := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, r, hr, hsr⟩ ↦ ?_⟩
  · have hP : TauCeti.perimeter volume ⊤ s ≠ ∞ := by
      have hfin' : (finrank ℝ E : ℝ≥0∞) ^ finrank ℝ E * volume (ball (0 : E) 1) *
          volume s ^ (finrank ℝ E - 1) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
          measure_ball_lt_top.ne) (ENNReal.pow_ne_top hfin)
      rw [← heq, ne_eq, ENNReal.pow_eq_top_iff, not_and_or] at hfin'
      exact hfin'.resolve_right (not_not.2 hn)
    refine (hs.perimeter_pow_eq_iff_exists_ae_eq_ball_of_ae_lineSection_ordConnected hn hpos hfin
      fun e he ↦ ?_).1 heq
    -- Every Steiner symmetral attains equality as well, so it keeps the perimeter of `s`.
    have hsym := (TauCeti.nullMeasurableSet_steinerSymmetrization e he hs)
      |>.finrank_pow_mul_volume_ball_mul_volume_pow_le_perimeter_pow
        (by rwa [TauCeti.volume_steinerSymmetrization e he hs])
        (by rw [TauCeti.volume_steinerSymmetrization e he hs]; exact hpos.ne')
    rw [TauCeti.volume_steinerSymmetrization e he hs, ← heq,
      ENNReal.pow_le_pow_left_iff hn] at hsym
    exact TauCeti.ae_lineSection_ordConnected_of_perimeter_le_perimeter_steinerSymmetrization e he
      hs hfin hP hsym
  · rw [TauCeti.perimeter_congr_ae (ae_restrict_of_ae hsr), measure_congr hsr]
    exact TauCeti.perimeter_ball_pow hn hr

end MeasureTheory.NullMeasurableSet
