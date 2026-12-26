/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Manifolds whose order of smoothness is a natural floor

A space of maps of real order `r` on a manifold asks for a manifold of class `C^⌊r⌋`. For `r = k` a
natural number this is a manifold of class `C^k`, since `⌊k⌋ = k`. The instance here lets instance
search use this.

## Main results

* `TauCeti.isManifold_floor_natCast`: a `C^k` manifold is a `C^⌊k⌋` manifold, for `k` read in an
  ordered floor semiring.
-/

public section

open scoped Manifold

namespace TauCeti

/-- A `C^k` manifold is a `C^⌊k⌋` manifold, where the natural number `k` is read in an ordered floor
semiring `R` before taking its floor. -/
instance isManifold_floor_natCast {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {R : Type*} [Semiring R] [LinearOrder R] [FloorSemiring R] (k : ℕ) [IsManifold I k M] :
    IsManifold I ⌊(k : R)⌋₊ M := by
  rwa [Nat.floor_natCast]

end TauCeti
