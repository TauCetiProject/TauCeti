/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.LowDimTopology.Surface.HandlePolygon.Basic
import TauCeti.LowDimTopology.Surface.HandlePolygon.CW

/-!
# Euler characteristic of the canonical handle polygon

The CW structure gives the quotient finite CW type. Its topological Euler characteristic is
`2 - 2 * g` for positive genus.

## Main result

* `TauCeti.HandlePolygon.eulerChar_eq` computes the Euler characteristic of the quotient.

## References

* The cell count calculation follows lean-low-dimensional-topology.
  [CanonicalHandleEuler] · [Apache License 2.0]

[CanonicalHandleEuler]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Topology/Genus/CanonicalHandleEuler.lean
[Apache License 2.0]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

noncomputable section

open Set

namespace TauCeti.HandlePolygon

instance (g : ℕ) [NeZero g] : FiniteCWType (HandlePolygon g) := by
  have hg := Nat.pos_of_ne_zero (NeZero.ne g)
  let := cwComplex g hg
  let := finite_cwComplex g hg
  exact (Homeomorph.Set.univ (HandlePolygon g)).symm.finiteCWType

/-- The Euler characteristic of the positive-genus handle polygon is `2 - 2 * g`. -/
theorem eulerChar_eq (g : ℕ) [NeZero g] :
    TauCeti.eulerChar (HandlePolygon g) = 2 - 2 * (g : ℤ) := by
  have hg := Nat.pos_of_ne_zero (NeZero.ne g)
  let := cwComplex g hg
  let := finite_cwComplex g hg
  rw [TauCeti.eulerChar_eq_cwEulerChar (Homeomorph.Set.univ (HandlePolygon g)).symm.toHomotopyEquiv,
    TauCeti.cwEulerChar_eq_sum_range _ (isEmpty_cell_of_three_le g hg)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, card_cell_zero g hg,
    card_cell_one g hg, card_cell_two g hg]
  push_cast
  ring

end TauCeti.HandlePolygon
