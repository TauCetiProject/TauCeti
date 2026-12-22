/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Dynamics.HardSphere.PositionSpace.Torus

/-!
# The projection onto a lattice torus is a covering map

For a discrete `ℤ`-submodule `L` of `ℝ^d`, the projection `ℝ^d → ℝ^d / L` is the quotient covering
map for translation by `L`, whose kernel is `L` (`TauCeti.HardSphere.LatticeTorus.ker_mk`). Only
discreteness of `L` is needed, not full rank.

## Main results

* `TauCeti.HardSphere.LatticeTorus.isAddQuotientCoveringMap_mk` and
  `TauCeti.HardSphere.LatticeTorus.isCoveringMap_mk`: the projection onto a lattice torus is a
  covering map.
-/

public section

namespace TauCeti.HardSphere

namespace LatticeTorus

variable {d : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))

variable [DiscreteTopology L]

/-- **The projection of Euclidean space onto a lattice torus is a covering map**, the quotient by
the translations in the lattice. -/
theorem isAddQuotientCoveringMap_mk : IsAddQuotientCoveringMap (mk L) L.toAddSubgroup := by
  rw [coe_mk]
  exact L.toAddSubgroup.isAddQuotientCoveringMap_of_comm ⟨‹_›⟩

/-- **The projection of Euclidean space onto a lattice torus is a covering map.** -/
theorem isCoveringMap_mk : IsCoveringMap (mk L) :=
  (isAddQuotientCoveringMap_mk L).isCoveringMap

end LatticeTorus

end TauCeti.HardSphere
