/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.PairExchange.Commuting
public import TauCeti.Algebra.Cluster.Seed.PairExchange.Interacting

/-!
# Local three-chart inclusion

Over a division ring, the intersection of a chart and two adjacent charts is contained
in the doubly mutated chart, with all frozen coordinates inverted. When the two
directions commute, this requires simultaneous divisibility of their exchange powers.
-/

public section

namespace TauCeti.Seed

variable {𝕂 R I K D : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [DivisionRing D] [Algebra R D]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}
  {s t v w : Seed c row u D} {i j : K}

/-- The intersection of the initial chart and its two adjacent charts lies in the chart
after both mutations, with all frozen coordinates inverted. Simultaneous divisibility
of the ordered exchange powers is required for commuting directions. -/
theorem IsMutation.chartAlgebra_inf_inf_le_of_pairExchangeDivisibility
    (hi : s.IsMutation i t) (hj : s.IsMutation j v) (hj' : t.IsMutation j w) (hne : i ≠ j)
    (hdiv : ∀ hzero : s.state.exchange.matrix (row i) j = 0, s.PairExchangeDivisibility hne hzero) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ ≤
      w.chartAlgebra Set.univ := by
  by_cases hzero : s.state.exchange.matrix (row i) j = 0
  · rw [chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_commuting hi hj hne hzero (hdiv hzero)]
    exact hi.pairExchangeAlgebra_le_chartAlgebra_of_commuting hj' hne hzero
  · exact hi.chartAlgebra_inf_inf_le_of_matrix_row_ne_zero hj hj' hzero

end TauCeti.Seed
