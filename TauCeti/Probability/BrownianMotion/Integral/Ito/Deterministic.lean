/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Deterministic
public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Deterministic integrands in the Itô integral

An Itô integral of a deterministic integrand `f` that is square integrable up to horizon `T`
agrees almost surely at time `T` with its deterministic Wiener integral, without assuming path
continuity of the driving pre-Brownian motion.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.B.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability.IsItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W I : ℝ≥0 → Ω → ℝ}

/-- **Deterministic-integrand comparison with the Wiener integral**: an Itô integral of a
deterministic `L²(timeMeasure T)` integrand `f` agrees almost surely at time `T` with its
deterministic Wiener integral, without assuming path continuity of `W`. -/
theorem ae_eq_wienerIntegral {f : ℝ≥0 → ℝ}
    (hI : IsItoIntegral ℱ P W (fun t _ ↦ f t) I)
    (hW : IsFilteredPreBrownianReal ℱ W P) {T : ℝ≥0} (hf : MemLp f 2 (timeMeasure T)) :
    letI := (hW.hasLaw_eval 0).isProbabilityMeasure
    I T =ᵐ[P] hW.toIsPreBrownianReal.wienerIntegral T (hf.toLp f) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine (hI.ae_eq_l2Integral hW (hf.comp_fst P)).trans ?_
  rw [← hW.l2Integral_compMeasurePreserving_fst T (hf.toLp f),
    Lp.toLp_compMeasurePreserving hf (ℱ.measurePreserving_fst_predictableMeasure P T)]
  rfl

end TauCeti.Probability.IsItoIntegral
