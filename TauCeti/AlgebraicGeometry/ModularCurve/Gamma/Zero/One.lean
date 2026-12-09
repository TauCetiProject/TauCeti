/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Basic

/-!
# The moduli problem `[Γ₀(1)]`

Over any base scheme, the unique cyclic subgroup of order one is the zero section
(`EllipticCurveGeom.isCyclicSubgroup_one_iff`). Consequently the moduli problem `[Γ₀(1)]` of a
cyclic subgroup of order one is the trivial moduli problem (`ModuliProblem.gammaZeroOneIso`).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace TauCeti.AlgebraicGeometry

namespace ModuliProblem

variable {B : Scheme.{u}}

/-- An elliptic curve over a base scheme has exactly one level-one cyclic subgroup. -/
noncomputable instance (X : (EllObj B)ᵒᵖ) : Unique ((gammaZero B 1).obj X) where
  default := (gammaZeroEquiv X.unop).symm ⟨_, EllipticCurveGeom.isCyclicSubgroup_one_iff.mpr rfl⟩
  uniq α := (gammaZeroEquiv X.unop).injective <| Subtype.ext <| by
    simpa using EllipticCurveGeom.isCyclicSubgroup_one_iff.mp (gammaZeroEquiv X.unop α).property

/-- The moduli problem of a cyclic subgroup of order one is the trivial moduli problem. -/
noncomputable def gammaZeroOneIso (B : Scheme.{u}) : gammaZero B 1 ≅ 𝟙_ (ModuliProblem B) :=
  isoTensorUnitOfUnique _

end ModuliProblem

end TauCeti.AlgebraicGeometry
