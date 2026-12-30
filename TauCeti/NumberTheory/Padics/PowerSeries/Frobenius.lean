/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.RingTheory.PowerSeries.Frobenius.Norm
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.PowerSeries.Frobenius.Limit

/-!
# Norm-fixed units of `ℤ_p⟦T⟧`

Coleman's norm on `ℤ_p⟦T⟧` is the determinant norm of `ℤ_p⟦T⟧` as an algebra over itself through
the substitution `F ↦ F((1 + T) ^ p - 1)`. The units it fixes form the group
`PowerSeries.frobeniusNormFixedUnits ℤ_[p] p`, the target of Coleman's interpolation of
norm-compatible systems of local units. This file specializes to `ℤ_p` the compactness of that group
over a compact Hausdorff coefficient ring.

## Main results

* The instance `CompactSpace (PowerSeries.frobeniusNormFixedUnits ℤ_[p] p)`, for the coefficientwise
  topology.
-/

public section

open scoped PowerSeries.WithPiTopology

namespace PowerSeries

variable (p : ℕ) [Fact p.Prime]

/-- The norm-fixed units of `ℤ_p⟦T⟧` form a compact group for the coefficientwise topology. -/
instance compactSpace_frobeniusNormFixedUnits :
    CompactSpace (frobeniusNormFixedUnits ℤ_[p] p) :=
  isCompact_iff_compactSpace.mp
    (isCompact_frobeniusNormFixedUnits p PadicInt.isRegular_natCast_p.left)

end PowerSeries
