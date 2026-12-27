/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Filtration
import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# The canonical filtration of a Lévy law on the Skorokhod space

Let `Q` be a law on the space of real càdlàg paths under which the coordinate process is a Lévy
process in law. The increment of the path over `[s, t]` is then independent of the canonical
filtration at time `s` (`TauCeti.IsLevyProcessInLaw.indep_comap_sub_canonicalFiltration`). So the
canonical filtration satisfies the hypotheses on the filtration in the strong Markov property
`TauCeti.IsLevyProcessInLaw.strongMarkov`, and by `TauCeti.Cadlag.isStoppingTime_firstPassageBelow`
its right-continuous hull satisfies them too. First-passage times below a level are stopping times
for the hull, although they need not be stopping times for the canonical filtration.

## References

* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, §I.2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.IsLevyProcessInLaw

/-- Under a law on the Skorokhod space for which the coordinate process is a Lévy process in law,
the increment of the path over `[s, t]` is independent of the canonical filtration at time `s`. -/
theorem indep_comap_sub_canonicalFiltration {Q : Measure (Cadlag ℝ)}
    (hQ : IsLevyProcessInLaw (fun t (x : Cadlag ℝ) ↦ x t) Q) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (.comap (fun x : Cadlag ℝ ↦ x t - x s) inferInstance) (Cadlag.canonicalFiltration ℝ s)
      Q := by
  rw [Cadlag.canonicalFiltration_eq_comap,
    ← Filtration.naturalOfMeasurable_eq_comap _ hQ.measurable]
  exact hQ.hasIndepIncrements.indep_comap_sub_naturalOfMeasurable _ hQ.ae_eval_zero hst

end TauCeti.IsLevyProcessInLaw
