/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.LatticeQuotient
public import TauCeti.Geometry.Manifold.Instances.AddCircle.RectangularLattice.Basic

/-!
# The genus of the Riemann surface `ℂ ⧸ (pℤ + qiℤ)`

For positive periods `p` and `q`, the subgroup `pℤ + qiℤ` is a full lattice in `ℂ`, so the compact
Riemann surface `ℂ ⧸ (pℤ + qiℤ)` has genus one, as every complex torus does
(`AddSubgroup.genus_quotient`).

## Main results

* `TauCeti.genus_rectangularLatticeQuotient`: the Riemann surface `ℂ ⧸ (pℤ + qiℤ)` has genus one.
-/

public section

noncomputable section

namespace TauCeti

variable (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)]

/-- **The complex torus `ℂ ⧸ (pℤ + qiℤ)` has genus one.** -/
theorem genus_rectangularLatticeQuotient :
    RiemannSurface.genus (ℂ ⧸ rectangularLattice p q) = 1 :=
  (rectangularLattice p q).genus_quotient

end TauCeti
