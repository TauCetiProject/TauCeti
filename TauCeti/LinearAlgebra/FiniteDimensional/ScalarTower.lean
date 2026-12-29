/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Finite-dimensionality of submodules over a larger ring

Let `M` be a module over a ring `A` whose action extends that of a division ring `K`
(`IsScalarTower K A M`). If `M` is finite-dimensional over `K`, then so is every `A`-submodule of
`M` (`Submodule.finiteDimensional_of_isScalarTower`). This is the submodule counterpart of
Mathlib's instance `Module.Finite.quotient` for quotients by `A`-submodules, and for `A = K` it is
Mathlib's `FiniteDimensional.finiteDimensional_submodule`.

Likewise, if `A` is a `K`-algebra, for a field `K`, the `A`-linear maps between two such modules
form a finite-dimensional `K`-space (`LinearMap.finiteDimensional_of_isScalarTower`), since
restricting scalars embeds them in the `K`-linear maps.
-/

public section

namespace Submodule

variable {K A M : Type*} [DivisionRing K] [Ring A] [SMul K A] [AddCommGroup M] [Module A M]
  [Module K M] [IsScalarTower K A M] [FiniteDimensional K M]

/-- An `A`-submodule of a module that is finite-dimensional over `K` is finite-dimensional over
`K`, when the `A`-action extends the `K`-action. -/
instance finiteDimensional_of_isScalarTower (N : Submodule A M) : FiniteDimensional K N :=
  .of_injective (N.subtype.restrictScalars K) N.injective_subtype

end Submodule

namespace LinearMap

variable {K A M N : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module K M]
  [Module A M] [IsScalarTower K A M] [AddCommGroup N] [Module K N] [Module A N]
  [IsScalarTower K A N] [FiniteDimensional K M] [FiniteDimensional K N]

/-- The `A`-linear maps between modules that are finite-dimensional over the field `K` form a
finite-dimensional `K`-space, when `A` is a `K`-algebra acting compatibly. -/
instance finiteDimensional_of_isScalarTower : FiniteDimensional K (M →ₗ[A] N) :=
  .of_injective (restrictScalarsₗ K A M N K) (restrictScalars_injective K)

end LinearMap
