/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

import TauCeti.Algebra.Module.ZLattice.Family.Fibration
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Map

/-!
# Real linear change of periods

Two period pairs determine a real linear equivalence carrying the ordered periods and
their integral lattices to one another. This is `TauCeti.torusFamilyParallelTransport`
for the family of integral period maps `PeriodPair.periodMap`.

## Main declarations

* `PeriodPair.periodChange` is the real linear equivalence sending each period of a
  pair to the corresponding period of the target pair.
* `PeriodPair.map_lattice_periodChange` gives the image of the integral lattice.

## References

* The real basis transport and its lattice compatibility follow [OriginalGenusOneParameterSupport]
  from Lean Low-Dimensional Topology (Apache 2.0).

[OriginalGenusOneParameterSupport]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalGenusOneParameterSupport.lean#L25-L43
-/

public section

noncomputable section

open Module TauCeti

namespace PeriodPair

/-- The real linear equivalence carrying each period of `L` to the corresponding period of
`L'`. -/
def periodChange (L L' : PeriodPair) : ℂ ≃L[ℝ] ℂ :=
  torusFamilyParallelTransport periodMap injective_periodMap L L'

/-- The period change takes the first period to the first period. -/
@[simp]
theorem periodChange_ω₁ (L L' : PeriodPair) : L.periodChange L' L.ω₁ = L'.ω₁ := by
  simpa only [periodChange, periodMap_one_zero] using
    torusFamilyParallelTransport_period periodMap injective_periodMap L L' (1, 0)

/-- The period change takes the second period to the second period. -/
@[simp]
theorem periodChange_ω₂ (L L' : PeriodPair) : L.periodChange L' L.ω₂ = L'.ω₂ := by
  simpa only [periodChange, periodMap_zero_one] using
    torusFamilyParallelTransport_period periodMap injective_periodMap L L' (0, 1)

/-- The period change takes each real basis vector to its counterpart. -/
@[simp]
theorem periodChange_basis (L L' : PeriodPair) (i : Fin 2) :
    L.periodChange L' (L.basis i) = L'.basis i := by
  fin_cases i <;> simp

/-- The period change from a pair to itself is the identity. -/
@[simp]
theorem periodChange_self (L : PeriodPair) : L.periodChange L = ContinuousLinearEquiv.refl ℝ ℂ :=
  torusFamilyParallelTransport_self periodMap injective_periodMap L

/-- Successive period changes compose to the direct period change. -/
@[simp]
theorem periodChange_trans (L L' L'' : PeriodPair) :
    (L.periodChange L').trans (L'.periodChange L'') = L.periodChange L'' :=
  torusFamilyParallelTransport_trans periodMap injective_periodMap L L' L''

/-- Applying successive period changes gives the direct period change on each point. -/
@[simp]
theorem periodChange_comp_apply (L L' L'' : PeriodPair) (z : ℂ) :
    L'.periodChange L'' (L.periodChange L' z) = L.periodChange L'' z := by
  rw [← ContinuousLinearEquiv.trans_apply, periodChange_trans]

/-- The inverse period change interchanges the two period pairs. -/
@[simp]
theorem periodChange_symm (L L' : PeriodPair) : (L.periodChange L').symm = L'.periodChange L :=
  torusFamilyParallelTransport_symm periodMap injective_periodMap L L'

/-- The period change maps the source integral lattice onto the target integral lattice. -/
theorem map_lattice_periodChange (L L' : PeriodPair) :
    L.lattice.map ((L.periodChange L').toLinearEquiv.restrictScalars ℤ).toLinearMap =
      L'.lattice := by
  simpa only [periodChange, L.range_periodMap, L'.range_periodMap,
    LinearEquiv.restrictScalars_toLinearMap] using
      torusFamilyParallelTransport_map_range periodMap injective_periodMap L L'

end PeriodPair
