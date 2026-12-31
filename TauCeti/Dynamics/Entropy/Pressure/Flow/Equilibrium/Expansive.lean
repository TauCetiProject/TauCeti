/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Basic
public import TauCeti.Dynamics.Expansive.Flow.Basic
import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Compact
import TauCeti.Dynamics.Expansive.Flow.Entropy

/-!
# Equilibrium states of expansive flows

A Bowen–Walters expansive flow on a compact metric space has an upper semicontinuous entropy map
(`TauCeti.IsExpansiveFlow.upperSemicontinuousOn_measureEntropy_flowInvariantProbabilities`). With
the variational principle this gives an equilibrium state for every continuous potential
(`TauCeti.IsExpansiveFlow.exists_isFlowEquilibriumState`), and the equilibrium states form a compact
set (`TauCeti.IsExpansiveFlow.isCompact_setOf_isFlowEquilibriumState`). The potential `0` gives the
measures of maximal entropy. Uniqueness needs more: the identity flow of a finite set is expansive
and each of its probability measures is an equilibrium state of `0`
(`TauCeti.Examples.ExpansiveFlow.isFlowEquilibriumState_id_of_finite`).

## References

* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), Theorem 3.2 and Propositions 3.3 and 3.4.
-/

public section

open Flow MeasureTheory

namespace TauCeti.IsExpansiveFlow

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {g : Flow ℝ X}

/-- An expansive flow on a nonempty compact metric space has an equilibrium state for every
continuous potential. -/
theorem exists_isFlowEquilibriumState [Nonempty X] (h : IsExpansiveFlow g) (F : C(X, ℝ)) :
    ∃ η, IsFlowEquilibriumState g F η :=
  Flow.exists_isFlowEquilibriumState F
    (h.upperSemicontinuousOn_measureEntropy_flowInvariantProbabilities 1)

/-- The equilibrium states of a continuous potential for an expansive flow on a compact metric space
form a compact set. -/
theorem isCompact_setOf_isFlowEquilibriumState (h : IsExpansiveFlow g) (F : C(X, ℝ)) :
    IsCompact {η | IsFlowEquilibriumState g F η} :=
  Flow.isCompact_setOf_isFlowEquilibriumState F
    (h.upperSemicontinuousOn_measureEntropy_flowInvariantProbabilities 1)

end TauCeti.IsExpansiveFlow
