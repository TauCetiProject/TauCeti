/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.WeakLp.StandardBorel
import TauCeti.MeasureTheory.Function.Lp.WeakLp.ProbabilityFactor
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.PositiveInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Grothendieck property of real weak Lᵖ spaces

For 1 < p and a σ-finite measure μ, real weak Lᵖ over μ is Grothendieck if real weak Lᵖ
over the positive Lebesgue interval of mass μ univ is Grothendieck.

The standard Borel reduction preserves total mass. Multiplication by a probability
interval removes point masses, so a single Lebesgue interval of the original mass
suffices for the transfer, including when that mass is infinite.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Proposition 6.7 and Corollary 6.9.
-/

public section

open MeasureTheory Set

namespace TauCeti.WeakLp

/-- Weak `Lᵖ` over a σ-finite measure is Grothendieck if it is Grothendieck over the
positive Lebesgue interval of the same mass. -/
theorem isGrothendieck_of_positiveInterval {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {p : ℝ} (hp : 1 < p)
    (h : IsGrothendieck ℝ
      (WeakLp ℝ p (volume.restrict (Ioi 0 ∩ {t : ℝ | ENNReal.ofReal t < μ univ})))) :
    IsGrothendieck ℝ (WeakLp ℝ p μ) := by
  refine isGrothendieck_of_nat_prod_pi_real hp fun ν _ hν ↦ ?_
  let η : Measure unitInterval := volume
  have hmass : (ν.prod η) univ = μ univ := by
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := η), mul_one, hν]
  obtain ⟨e⟩ := (ν.prod η).nonempty_mod0MeasureIso_positiveInterval
  apply isGrothendieck_of_prod_probability (ν := η)
  let L := linearIsometryEquivOfMod0MeasureIso (E := ℝ) (p := p) e
  apply L.toContinuousLinearEquiv.isGrothendieck_iff.mpr
  rwa [hmass]

end TauCeti.WeakLp
