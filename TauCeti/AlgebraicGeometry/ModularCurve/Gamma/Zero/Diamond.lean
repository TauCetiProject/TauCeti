/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Naive

/-!
# Diamond operators on generators of a cyclic subgroup

At invertible level the units modulo N act simply transitively on each nonempty fibre
of the forgetful map on field-valued points.
-/

public section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry MonObj

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {K : Type u} [Field K] {B : Scheme.{u}} {N : ℕ}
    (b : Spec (.of K) ⟶ B) (E : EllipticCurveGeom (Spec (.of K)))

/-- Over a field in which the level is invertible, the generators of a fixed cyclic subgroup
differ by a unique diamond operator. -/
theorem existsUnique_gammaOneDiamondHom_app_eq (hN : (N : K) ≠ 0)
    (a c : (gammaOne B N).obj (op (⟨_, b, E⟩ : EllObj B)))
    (h : (gammaOneToGammaZero B N).app _ a = (gammaOneToGammaZero B N).app _ c) :
    ∃! u : (ZMod N)ˣ, (gammaOneDiamondHom u).app _ a = c := by
  let X : EllObj B := ⟨_, b, E⟩
  let P := (gammaOneEquiv X a).val
  let R := (gammaOneEquiv X c).val
  have : NeZero N := ⟨fun h0 ↦ hN (by simp [h0])⟩
  have hD : E.multiplesDivisor P N = E.multiplesDivisor R N :=
    (gammaZeroEquiv_gammaOneToGammaZero_app X a).symm.trans
      ((congrArg (fun z ↦ (gammaZeroEquiv X z).val) h).trans
        (gammaZeroEquiv_gammaOneToGammaZero_app X c))
  have hP := (gammaOneEquiv X a).property
  obtain ⟨u, hu⟩ := (EllipticCurveGeom.multiplesDivisor_eq_iff hP.pow_eq_one).mp hD.symm
  have he (v : (ZMod N)ˣ) : (gammaOneDiamondHom v).app _ a = c ↔ P ^ (v.val.cast : ℤ) = R := by
    rw [← (gammaOneEquiv X).injective.eq_iff, Subtype.ext_iff, gammaOneEquiv_gammaOneDiamondHom_app]
  refine ⟨u, (he u).mpr hu.symm, fun v hv ↦ ?_⟩
  have hvu := ((he v).mp hv).trans hu
  rw [zpow_eq_zpow_iff_modEq, hP.orderOf_eq hN, ← ZMod.intCast_eq_intCast_iff] at hvu
  simpa [Units.ext_iff] using hvu

end TauCeti.AlgebraicGeometry.ModuliProblem
