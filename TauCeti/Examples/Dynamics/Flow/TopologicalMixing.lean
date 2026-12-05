/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.TopologicalMixing
public import TauCeti.Topology.Instances.AddCircle.Flow
public import TauCeti.Examples.Dynamics.Flow.Transitive

/-!
# Checks: the flow on a periodic orbit is transitive and not mixing

For the flow on a periodic orbit of period `p > 0`, the translation flow `x ↦ x + t` on
`AddCircle p`, this file checks that the flow is topologically transitive, every orbit being the
whole circle (`TauCeti.Examples.FlowTransitive.isTopologicallyTransitive_translationFlow`), and
not mixing (`TauCeti.Examples.FlowMixing.not_isTopologicallyMixing_translationFlow`): its time-`p`
map is the identity, so `Flow.not_isTopologicallyMixing_of_apply_eq_id` applies.
-/

public section

namespace TauCeti.Examples.FlowMixing

/-- **Check: the flow on a periodic orbit is not mixing.** For `p > 0`, the translation flow on
`AddCircle p` is not topologically mixing: its time-`p` map is the identity. -/
theorem not_isTopologicallyMixing_translationFlow (p : ℝ) [Fact (0 < p)] :
    ¬ (AddCircle.translationFlow p).IsTopologicallyMixing :=
  Flow.not_isTopologicallyMixing_of_apply_eq_id (Fact.out : 0 < p)
    ((AddCircle.translationFlow_eq_id_iff p).2 (AddSubgroup.mem_zmultiples p))

end TauCeti.Examples.FlowMixing
