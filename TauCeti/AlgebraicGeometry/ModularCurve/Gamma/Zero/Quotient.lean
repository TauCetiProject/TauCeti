/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Quotient.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.EllipticCurve
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Basic

/-!
# Quotient j-invariants of Γ₀(N)-structures

The j-invariant of the quotient of an elliptic family by its cyclic subgroup is natural
under base change, including over bases on which the level is not invertible.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry.ModuliProblem

universe u

/-- The j-invariant of the quotient by a Γ₀(N)-structure commutes with pullback of families. -/
theorem appTop_cyclicQuotientJ {S : Scheme.{u}} {N : ℕ} [NeZero N] {W X : EllObj S}
    (p : W ⟶ X)
    (c : (gammaZero S N).obj (op X)) :
    p.base.appTop (gammaZeroEquiv X c).property.quotient.toEllipticCurveGeom.j =
      (gammaZeroEquiv W ((gammaZero S N).map p.op c)).property.quotient.toEllipticCurveGeom.j := by
  have hc : gammaZeroEquiv W ((gammaZero S N).map p.op c) =
      ⟨_, (gammaZeroEquiv X c).property.comap p.isPullback p.zero_total⟩ :=
    Subtype.ext (gammaZeroEquiv_map p c)
  rw [hc]
  exact (gammaZeroEquiv X c).property.quotient.appTop_j_toEllipticCurveGeom p.isPullback
    p.zero_total _

end TauCeti.AlgebraicGeometry.ModuliProblem
