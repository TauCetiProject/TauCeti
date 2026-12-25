/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Space
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Compactness
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Separable
import TauCeti.Topology.Compactness.Lindelof

/-!
# The rooted Gromov–Hausdorff–Prokhorov space is Polish

The space `TauCeti.RootedGHPSpace` of classes of rooted compact metric probability spaces is
complete and separable, hence Polish. So the theorems on Polish spaces apply to random rooted
compact metric probability spaces.

Separability comes from the unrooted space `TauCeti.GHPSpace`. The map that forgets the root is
proper, so the space of rooted classes is Lindelöf because `TauCeti.GHPSpace` is, and Lindelöf
metric spaces are second countable.

## Main results

* `TauCeti.RootedGHPSpace.secondCountableTopology`: the space of rooted classes is second countable.
* `TauCeti.RootedGHPSpace.instPolishSpace`: the space of rooted classes is Polish.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, Theorem 2.3 (ii), p. 4, which is stated there for rooted spaces
  with finite measures.
* See also random-trees-lean v1.0.1, `BGW/MetricMeasure/RootedGHPSeparability.lean` and
  `BGW/MetricMeasure/RootedGHPCompleteness.lean`, `RootedMeasuredGHSpace.separableSpace` and
  `RootedMeasuredGHSpace.polishSpace`, for the same results in another representation.
-/

public section

namespace TauCeti.RootedGHPSpace

/-- **The rooted Gromov–Hausdorff–Prokhorov space is second countable**, hence separable. -/
instance secondCountableTopology : SecondCountableTopology RootedGHPSpace :=
  have : LindelofSpace RootedGHPSpace := isProperMap_forgetRoot.lindelofSpace
  inferInstance

/-- **The rooted Gromov–Hausdorff–Prokhorov space is Polish.** -/
instance instPolishSpace : PolishSpace RootedGHPSpace :=
  inferInstance

end TauCeti.RootedGHPSpace
