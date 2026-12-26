/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

/-!
# Exterior powers of quasi-coherent modules of finite type

The exterior powers of a quasi-coherent module of finite type on an arbitrary scheme are of finite
type (`AlgebraicGeometry.Scheme.Modules.isFiniteType_exteriorPower`). Over an affine open `U` the
sections of `⋀ⁿ M` are `⋀ⁿ Γ(M, U)` (`AlgebraicGeometry.Scheme.Modules.exteriorPowerSectionsEquiv`),
which is finitely generated when `Γ(M, U)` is, and a quasi-coherent module whose sections over the
affine opens are finitely generated is of finite type
(`AlgebraicGeometry.Scheme.Modules.isFiniteType_of_finite_sections`).

## Main results

* `AlgebraicGeometry.Scheme.Modules.isFiniteType_exteriorPower`: exterior powers of quasi-coherent
  modules of finite type are of finite type.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- **Exterior powers of quasi-coherent modules of finite type are of finite type**, on an
arbitrary scheme. -/
instance isFiniteType_exteriorPower {X : Scheme.{u}} (n : ℕ) (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] : ((exteriorPower n).obj M).IsFiniteType :=
  isFiniteType_of_finite_sections _ fun U hU ↦
    have := M.finite_sections_of_isAffineOpen U hU
    Module.Finite.equiv (M.exteriorPowerSectionsEquiv hU n)

end AlgebraicGeometry.Scheme.Modules
