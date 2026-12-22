/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.AnalyticBelyiPair.Basic
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.TopBranchedCover.Invariants

/-!
# Invariant comparisons for analytic Belyi pairs

Shows that `AnalyticBelyiPair.isoClassEquivConnectedIsoClass` matches
`isoClassRamificationPartitions` with `cycleData` (`cycleData_isoClassEquivConnectedIsoClass`),
`isoClassNatCardAut` with `automorphismOrder`
(`automorphismOrder_isoClassEquivConnectedIsoClass`), and `IsoClassIsRegular` with `IsRegular`
(`isRegular_isoClassEquivConnectedIsoClass`), feeding the dessin comparisons.

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMSST 79, Cambridge University Press, 2012, §§1.2.7 and 4.2.
-/

public noncomputable section

namespace TauCeti.AnalyticBelyiPair

variable {n : ℕ} (P : Quotient (isoSetoid.{0} n))

/-- `isoClassEquivConnectedIsoClass` matches `isoClassRamificationPartitions` with `cycleData`. -/
@[simp] theorem cycleData_isoClassEquivConnectedIsoClass :
    (isoClassEquivConnectedIsoClass n P).cycleData = isoClassRamificationPartitions n P := by
  simp [← equivConnectedIsoClass_toTopBranchedCoverIsoClass]

/-- `isoClassEquivConnectedIsoClass` preserves the order of the automorphism group. -/
@[simp] theorem automorphismOrder_isoClassEquivConnectedIsoClass :
    (isoClassEquivConnectedIsoClass n P).automorphismOrder = isoClassNatCardAut n P := by
  simp [← equivConnectedIsoClass_toTopBranchedCoverIsoClass]

/-- `isoClassEquivConnectedIsoClass` preserves regularity. -/
@[simp] theorem isRegular_isoClassEquivConnectedIsoClass :
    (isoClassEquivConnectedIsoClass n P).IsRegular ↔ IsoClassIsRegular n P := by
  simp [← equivConnectedIsoClass_toTopBranchedCoverIsoClass]

end TauCeti.AnalyticBelyiPair
