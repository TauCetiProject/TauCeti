/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
import TauCeti.MeasureTheory.Function.DecreasingRearrangement.Band.Gluing
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# The Lebesgue interval model of an atomless standard Borel measure

A σ-finite measure with null singletons on a nonempty standard Borel space is isomorphic
modulo null sets to Lebesgue measure on the positive interval of the same mass. For infinite mass
the interval is the whole positive half-line.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Proposition 6.7.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- A σ-finite measure with null singletons on a nonempty standard Borel space admits a
mod-zero isomorphism to Lebesgue measure on the open interval from zero to its total mass. -/
theorem nonempty_mod0MeasureIso_positiveInterval {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] (μ : Measure α) [SigmaFinite μ] [NullSingletonClass μ] :
    Nonempty (TauCeti.Mod0MeasureIso α ℝ μ
      (volume.restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < μ univ}))) := by
  -- A positive integrable weight gives finite superlevel sets even when μ is infinite.
  obtain ⟨w, hw, hm, hi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hen (x : α) : ‖(w x : ℝ)‖ₑ = (w x : ℝ≥0∞) := by
    rw [Real.eNorm_eq_ofReal (w x).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hwint : Integrable (fun x ↦ (w x : ℝ)) μ := by
    refine ⟨hm.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    simpa only [hasFiniteIntegral_def, hen] using hi.trans ENNReal.one_lt_top
  have hlevel (c : ℝ≥0∞) (hc : 0 < c) : μ {x | c < (w x : ℝ≥0∞)} < ∞ := by
    simpa only [hen] using hwint.measure_norm_gt_lt_top_eNorm hc
  obtain ⟨e, _⟩ := μ.exists_mod0MeasureIso_le_two_mul_decreasingRearrangement
    hm.coe_nnreal_ennreal (.of_forall fun x ↦ ENNReal.coe_pos.2 (hw x))
    (.of_forall fun _ ↦ ENNReal.coe_lt_top) hlevel
  exact ⟨e⟩

end MeasureTheory.Measure
