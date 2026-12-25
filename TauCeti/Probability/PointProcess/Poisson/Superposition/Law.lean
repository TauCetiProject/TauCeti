/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# Superposition of Poisson laws

The Poisson law of a sum of two σ-finite intensities is the law of the sum of two independent
samples, one for each intensity (`MeasureTheory.Measure.poissonLaw_add`). This is the statement for
laws of `TauCeti.Probability.isPoissonRandomMeasure_add`, which is about given independent samples.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2018, Theorem 3.3 (superposition).
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti.Probability

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- **Superposition of Poisson laws**: a Poisson sample of intensity `Λ + Λ'` is the sum of
independent Poisson samples of intensities `Λ` and `Λ'`. -/
theorem poissonLaw_add (Λ Λ' : Measure X) [SigmaFinite Λ] [SigmaFinite Λ'] :
    (Λ + Λ').poissonLaw = (Λ.poissonLaw.prod Λ'.poissonLaw).map (fun q ↦ q.1 + q.2) :=
  (isPoissonRandomMeasure_add
    ((isPoissonRandomMeasure_iff_hasLaw_poissonLaw measurable_fst).2 measurePreserving_fst.hasLaw)
    ((isPoissonRandomMeasure_iff_hasLaw_poissonLaw measurable_snd).2 measurePreserving_snd.hasLaw)
    (indepFun_prod measurable_id measurable_id)).hasLaw_poissonLaw.map_eq.symm

end MeasureTheory.Measure
