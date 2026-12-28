/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Space
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Compactness
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Continuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space.Polish
import TauCeti.Topology.Compactness.Lindelof

/-!
# The rooted Gromov–Hausdorff–Prokhorov space is Polish

The space `TauCeti.RootedGHPSpace` of classes of rooted compact metric probability spaces is
complete and separable, hence Polish. So the theorems on Polish spaces apply to random rooted
compact metric probability spaces.

Separability comes from the unrooted space `TauCeti.GHPSpace`. The map that forgets the root is
proper, so the space of rooted classes is Lindelöf because `TauCeti.GHPSpace` is, and Lindelöf
metric spaces are second countable.

The rooted classes whose measure has full support are those whose unrooted class has this property.
So they form a `Gδ` set, as in the unrooted space. In particular, this set is Borel measurable.

## Main results

* `TauCeti.RootedGHPSpace.secondCountableTopology`: the space of rooted classes is second countable.
* `TauCeti.RootedGHPSpace.instPolishSpace`: the space of rooted classes is Polish.
* `TauCeti.RootedGHPSpace.isGδ_setOf_isOpenPosMeasure`: the rooted classes with a measure of full
  support form a `Gδ` set.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, Theorem 2.3 (ii), p. 4, which is stated there for rooted spaces
  with finite measures.
* S. Athreya, W. Löhr and A. Winter, *The gap between Gromov-vague and Gromov–Hausdorff-vague
  topology*, Stochastic Process. Appl. 126 (2016), 2527–2553; read in arXiv:1407.6309v2,
  Corollary 5.6, p. 19, for the classes with a measure of full support. They treat rooted spaces
  with finite measures, and give a complete metric instead of a `Gδ` set.
* See also random-trees-lean v1.0.1, `BGW/MetricMeasure/RootedGHPSeparability.lean` and
  `BGW/MetricMeasure/RootedGHPCompleteness.lean`, `RootedMeasuredGHSpace.separableSpace` and
  `RootedMeasuredGHSpace.polishSpace`, for the same results in another representation.
-/

public section

open MeasureTheory

namespace TauCeti.RootedGHPSpace

/-- **The rooted Gromov–Hausdorff–Prokhorov space is second countable**, hence separable. -/
instance secondCountableTopology : SecondCountableTopology RootedGHPSpace :=
  have : LindelofSpace RootedGHPSpace := isProperMap_forgetRoot.lindelofSpace
  inferInstance

/-- **The rooted Gromov–Hausdorff–Prokhorov space is Polish.** -/
instance instPolishSpace : PolishSpace RootedGHPSpace :=
  inferInstance

/-- **Full support is a `Gδ` condition.** The rooted classes whose measure charges every nonempty
open set of the carrier form a countable intersection of open sets in the rooted
Gromov–Hausdorff–Prokhorov space. -/
theorem isGδ_setOf_isOpenPosMeasure :
    IsGδ {p : RootedGHPSpace | (p.measure : Measure p.Rep).IsOpenPosMeasure} := by
  simpa using GHPSpace.isGδ_setOf_isOpenPosMeasure.preimage continuous_forgetRoot

end TauCeti.RootedGHPSpace
