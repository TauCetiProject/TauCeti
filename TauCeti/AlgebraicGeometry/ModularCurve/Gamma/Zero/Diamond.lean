/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Naive
import TauCeti.GroupTheory.OrderOfElement.ZMod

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
  have hN₀ : N ≠ 0 := fun h0 ↦ hN (by simp [h0])
  have hD : E.multiplesDivisor P N = E.multiplesDivisor R N :=
    (gammaZeroEquiv_gammaOneToGammaZero_app X a).symm.trans
      ((congrArg (fun z ↦ (gammaZeroEquiv X z).val) h).trans
        (gammaZeroEquiv_gammaOneToGammaZero_app X c))
  let p : Spec (.of K) := IsLocalRing.closedPoint K
  have hR : R.left p ∈ ((E.multiplesDivisor P N).support : Set E.carrier) := by
    rw [hD, EllipticCurveGeom.coe_support_multiplesDivisor]
    simp only [Set.mem_iUnion]
    exact ⟨0, Nat.pos_of_ne_zero hN₀, p, by simp⟩
  obtain ⟨k, _, hk⟩ := EllipticCurveGeom.exists_eq_pow_of_mem_support_multiplesDivisor R p hR
  have hu := existsUnique_unit_zpow_eq ((gammaOneEquiv X a).property.orderOf_eq hN)
    ((gammaOneEquiv X c).property.orderOf_eq hN) hN₀ hk
  refine (existsUnique_congr fun u ↦ ?_).mp hu
  rw [← (gammaOneEquiv X).injective.eq_iff, Subtype.ext_iff, gammaOneEquiv_gammaOneDiamondHom_app]

end TauCeti.AlgebraicGeometry.ModuliProblem
