/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.Unicoherent.Basic
public import TauCeti.Topology.Dendrite.Basic
import TauCeti.AlgebraicTopology.WarsawCircle.SineCurve

/-!
# The closed topologist's sine curve is not a dendrite

The closed topologist's sine curve `TauCeti.warsawCircleSineCurve` is compact, connected and
metrizable, the intersection of any two closed preconnected subsets is preconnected, and any two
arcs in it with the same ends are equal. So it has both properties that characterise the dendrites
among the compact, connected, locally connected, metrizable spaces, in
`TauCeti.dendriteSpace_iff_forall_isClosed_isPreconnected_inter` and
`TauCeti.dendriteSpace_iff_forall_isArcBetween_eq`. But it is not locally connected, and so not a
dendrite: local connectedness cannot be dropped in these theorems.

The facts about the curve are in `TauCeti.AlgebraicTopology.WarsawCircle.Basic` and
`TauCeti.AlgebraicTopology.WarsawCircle.SineCurve`.
-/

public section

namespace TauCeti.Examples.SineCurve

/-- Every nonempty closed connected subset of the closed sine curve is unicoherent. -/
example {s : Set warsawCircleSineCurve} (hs : IsClosed s) (hsc : IsConnected s) :
    UnicoherentSpace s :=
  forall_isClosed_isPreconnected_inter_iff_forall_unicoherentSpace.1
    (fun _ _ ↦ IsClosed.isPreconnected_inter_of_warsawCircleSineCurve) hs hsc

/-- The closed sine curve is compact, connected and metrizable, the intersection of any two closed
preconnected subsets is preconnected and any two arcs with the same ends are equal, but it is not a
dendrite. So local connectedness cannot be dropped in
`TauCeti.dendriteSpace_iff_forall_isClosed_isPreconnected_inter` and
`TauCeti.dendriteSpace_iff_forall_isArcBetween_eq`. -/
example : CompactSpace warsawCircleSineCurve ∧ ConnectedSpace warsawCircleSineCurve ∧
    TopologicalSpace.MetrizableSpace warsawCircleSineCurve ∧
    (∀ ⦃s t : Set warsawCircleSineCurve⦄, IsClosed s → IsClosed t → IsPreconnected s →
      IsPreconnected t → IsPreconnected (s ∩ t)) ∧
    (∀ ⦃x y : warsawCircleSineCurve⦄ ⦃s t : Set warsawCircleSineCurve⦄, IsArcBetween x y s →
      IsArcBetween x y t → s = t) ∧
    ¬ DendriteSpace warsawCircleSineCurve :=
  ⟨isCompact_iff_compactSpace.1 isCompact_warsawCircleSineCurve,
    isConnected_iff_connectedSpace.1 isConnected_warsawCircleSineCurve, inferInstance,
    fun _ _ ↦ IsClosed.isPreconnected_inter_of_warsawCircleSineCurve,
    forall_not_isJordanCurve_iff_forall_isArcBetween_eq.1
      Set.not_isJordanCurve_of_warsawCircleSineCurve,
    fun _ ↦ not_locallyConnectedSpace_warsawCircleSineCurve inferInstance⟩

end TauCeti.Examples.SineCurve
