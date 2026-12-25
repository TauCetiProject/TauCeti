/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
public import TauCeti.Geometry.Manifold.ModelTransport.HalfSpace

/-!
# The genus in half-space charts

The half-space model `TauCeti.HalfSpaceModel n M` of a manifold `M` is `M` with another atlas. Its
topology is that of `M`, so its Euler characteristic and its topological genus are those of `M`.
Thus the genus of a closed surface can be computed before it is read in half-plane charts, as the
theory of compact surfaces with boundary requires.

## Main results

* `TauCeti.HalfSpaceModel.eulerChar_eq`: half-space charts do not change the Euler characteristic.
* `TauCeti.HalfSpaceModel.genus_eq`: half-space charts do not change the genus.
-/

public section

namespace TauCeti.HalfSpaceModel

variable (n : ℕ) (M : Type*) [TopologicalSpace M] [FiniteCWType M]

/-- Passing to half-space charts does not change the Euler characteristic. -/
@[simp]
theorem eulerChar_eq : eulerChar (HalfSpaceModel n M) = eulerChar M :=
  (homeomorph n M).symm.eulerChar_eq

/-- Passing to half-space charts does not change the genus. -/
@[simp]
theorem genus_eq : RiemannSurface.genus (HalfSpaceModel n M) = RiemannSurface.genus M :=
  (homeomorph n M).symm.toHomotopyEquiv.genus_eq

end TauCeti.HalfSpaceModel
