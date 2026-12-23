/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import TauCeti.Combinatorics.ElectricalNetwork.Basic

/-!
# `ℝ≥0∞`-sum bridge for electrical network vertex weights

For an electrical network `N : ElectricalNetwork V` on a possibly infinite vertex type `V`, the
vertex weight `N.weight x = ∑ᶠ y, N.cond x y` agrees with the `ℝ≥0∞`-sum
`∑' y, ENNReal.ofReal (N.cond x y)` whenever `N.cond x` has finite support. This lightweight
module bridges `TauCeti.Combinatorics.ElectricalNetwork.Basic` and `ℝ≥0∞` infinite sums without
importing effective resistance or wiring.

## Main results

* `TauCeti.ElectricalNetwork.tsum_ofReal_cond_eq_ofReal_weight`: at a vertex with finitely many
  nonzero conductances, `∑' y, ENNReal.ofReal (N.cond x y) = ENNReal.ofReal (N.weight x)`.
-/

public section

open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*}

/-- If `N.cond x` has finite support, the `ℝ≥0∞`-sum of the conductances at `x` is
`ENNReal.ofReal (N.weight x)`. -/
theorem tsum_ofReal_cond_eq_ofReal_weight {N : ElectricalNetwork V} {x : V}
    (hfin : (Function.support (N.cond x)).Finite) :
    ∑' y, ENNReal.ofReal (N.cond x y) = ENNReal.ofReal (N.weight x) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (N.nonneg x) (summable_of_hasFiniteSupport hfin),
    tsum_eq_finsum hfin, weight_eq_finsum]

end TauCeti.ElectricalNetwork
