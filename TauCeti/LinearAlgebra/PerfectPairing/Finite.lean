/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Finiteness of perfect pairings

If `p : M × N → R` is a perfect pairing and the scalars `R` and the module `M` are finite sets,
then so is `N`: the map `N → (M → R)` sending `y` to `x ↦ p x y` is injective.
-/

public section

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M]
  [Module R N]

/-- The right module of a perfect pairing over finite scalars with a finite left module is
finite. -/
theorem IsPerfPair.finite_right (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] [Finite R] [Finite M] :
    Finite N :=
  Finite.of_injective (fun y ↦ ⇑(p.flip y))
    (DFunLike.coe_injective.comp (IsPerfPair.bijective_right p).injective)

end LinearMap
