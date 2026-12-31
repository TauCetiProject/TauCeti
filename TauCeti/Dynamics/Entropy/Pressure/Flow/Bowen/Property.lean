/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.BirkhoffSum.BowenProperty
public import TauCeti.Dynamics.Entropy.Pressure.Flow
public import TauCeti.Dynamics.Flow.BowenProperty

/-!
# The Bowen property of the time-one potential

If a continuous potential `F` has the flow Bowen property (`TauCeti.HasFlowBowenProperty`), then
its time-one integral `TauCeti.flowTimeOnePotential g F` has the discrete Bowen property
(`TauCeti.HasBowenProperty`) for the time-one map `g 1` with respect to the dynamical pseudometric
`Flow.dynamicalPseudoMetricSpace g 1`.

## Main results

* `TauCeti.HasFlowBowenProperty.hasBowenProperty_flowTimeOnePotential`: transfers the flow Bowen
  property to the discrete Bowen property of the time-one potential.
-/

public section

open Dynamics Set

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- If a continuous potential `F` has the flow Bowen property for a flow `g`, its time-one integral
has the discrete Bowen property for the time-one map `g 1` with respect to the dynamical
pseudometric `Flow.dynamicalPseudoMetricSpace g 1`. -/
theorem HasFlowBowenProperty.hasBowenProperty_flowTimeOnePotential
    {g : Flow ℝ X} {F : C(X, ℝ)} (hF : HasFlowBowenProperty g F) :
    @HasBowenProperty X (g.dynamicalPseudoMetricSpace 1) (g 1) (flowTimeOnePotential g F) := by
  obtain ⟨ε, hε, K, hK, h⟩ := hasFlowBowenProperty_iff_flowBowenEntourage.1 hF
  refine (@hasBowenProperty_iff_dynEntourage X (g.dynamicalPseudoMetricSpace 1) (g 1) _).2
    ⟨ε, hε, K, hK, fun n x y hxy ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using hK
  simp only [g.dist_dynamicalPseudoMetricSpace 1, abs_one,
    ← g.flowBowenEntourage_dist_le_eq zero_le_one ε,
    g.dynEntourage_flowBowenEntourage_eq _ hn, mul_one] at hxy
  rw [birkhoffSum_flowTimeOnePotential, birkhoffSum_flowTimeOnePotential]
  exact h (Nat.cast_nonneg n) hxy

end TauCeti
