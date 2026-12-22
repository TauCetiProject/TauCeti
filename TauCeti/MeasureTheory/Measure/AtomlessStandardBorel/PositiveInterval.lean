/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
import TauCeti.MeasureTheory.Function.DecreasingRearrangement.Band.Gluing
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The Lebesgue interval model of an atomless standard Borel measure

A σ-finite standard Borel measure with null singletons is isomorphic modulo null sets
to Lebesgue measure on the positive interval of the same mass. For infinite mass the
interval is the whole positive half-line.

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
  have hlevel (c : ℝ≥0∞) (hc : 0 < c) : μ {x | c < (w x : ℝ≥0∞)} < ∞ := by
    have hsub : {x | c < (w x : ℝ≥0∞)} ⊆ {x | c ≤ (w x : ℝ≥0∞)} :=
      fun x hx ↦ (show c < (w x : ℝ≥0∞) from hx).le
    refine (measure_mono hsub).trans_lt ?_
    have h := (mul_meas_ge_le_lintegral (μ := μ) hm.coe_nnreal_ennreal c).trans_lt hi
    by_contra! htop
    rw [top_unique htop, ENNReal.mul_top hc.ne'] at h
    exact h.not_ge le_top
  obtain ⟨e, _⟩ := μ.exists_mod0MeasureIso_le_two_mul_decreasingRearrangement
    hm.coe_nnreal_ennreal (.of_forall fun x ↦ ENNReal.coe_pos.2 (hw x))
    (.of_forall fun _ ↦ ENNReal.coe_lt_top) hlevel
  exact ⟨e⟩

end MeasureTheory.Measure
