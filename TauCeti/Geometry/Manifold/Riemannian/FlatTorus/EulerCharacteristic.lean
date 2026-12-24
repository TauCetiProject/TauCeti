/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.LatticeQuotient
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic

/-!
# The Euler characteristic and the genus of the flat torus

The flat torus `ℝⁿ / ℤⁿ` (`TauCeti.FlatTorus n`) is the quotient of `ℝⁿ` by its integer lattice, so
it has finite CW type, and for `n ≠ 0` its Euler characteristic is `0` and its topological genus is
`1`. For `n = 2` this is the genus of the torus as a closed surface.

## Main results

* `TauCeti.FlatTorus.instFiniteCWType`: the flat torus has finite CW type.
* `TauCeti.FlatTorus.eulerChar_eq_zero`: the flat torus of positive dimension has `χ = 0`.
* `TauCeti.FlatTorus.genus_eq_one`: the flat torus of positive dimension has genus `1`.
-/

public section

namespace TauCeti.FlatTorus

variable (n : ℕ)

/-- The flat torus has finite CW type, as the quotient of `ℝⁿ` by the integer lattice. -/
instance instFiniteCWType : FiniteCWType (FlatTorus n) :=
  inferInstanceAs (FiniteCWType
    (AddAction.orbitRel.Quotient (lattice n) (EuclideanSpace ℝ (Fin n))))

/-- The flat torus `ℝⁿ / ℤⁿ` of positive dimension has Euler characteristic `0`. -/
@[simp]
theorem eulerChar_eq_zero [NeZero n] : eulerChar (FlatTorus n) = 0 :=
  -- `FlatTorus n` is by definition the quotient of `ℝⁿ` by the integer lattice.
  (lattice n).eulerChar_orbitRelQuotient

/-- The flat torus `ℝⁿ / ℤⁿ` of positive dimension has genus `1`. -/
@[simp]
theorem genus_eq_one [NeZero n] : RiemannSurface.genus (FlatTorus n) = 1 :=
  RiemannSurface.genus_eq_of_eulerChar_eq (by simp)

end TauCeti.FlatTorus
