/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
public import TauCeti.Examples.Algebra.AlgebraicGroup.Unipotent.Comodule
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.CharP

/-!
# Checks for unipotence by geometric points

The comparison
`TauCeti.unipotentCommHopfAlgProperty_iff_geometricallyUnipotentPoints_of_isGeometricallyReduced`
assumes that the group is geometrically reduced. The group `μₚ` in characteristic `p` shows that
this hypothesis cannot be dropped.

* Every geometric point of `μₚ` is unipotent: a point is a character of `ℤ / p` with values in the
  units of an algebraic closure, so its `p`-th convolution power is `1`, and a point of `p`-power
  order in characteristic `p` is unipotent.
* `μₚ` is not unipotent in the comodule sense
  (`TauCeti.Examples.UnipotentComodule.not_unipotent_rootsOfUnity`).

So `μₚ` satisfies the geometric-point criterion without being unipotent; its coordinate ring
`k[t] / (tᵖ - 1)` is not reduced.
-/

public section

namespace TauCeti.Examples.UnipotentGeometricPoints

open TauCeti

universe u

variable (k : Type u) [Field k]

/-- In characteristic `p`, every geometric point of `μₚ` is unipotent: it is a character of a
group of exponent `p`, hence a point of order dividing `p`. -/
theorem geometricallyUnipotentPoints_rootsOfUnity (p : ℕ) [Fact p.Prime] [CharP k p] :
    geometricallyUnipotentPointsCommHopfAlgProperty k
      (DiagonalizableGroup.coordinateRing k (RootsOfUnityGroup.characterGroup.{u} p)).obj := by
  have : CharP (AlgebraicClosure k) p := charP_of_injective_algebraMap' k p
  refine (geometricallyUnipotentPointsCommHopfAlgProperty_iff k _).mpr fun g ↦ ?_
  refine HopfAlgebra.isUnipotentPoint_of_pow_char_pow_eq_one p (n := 1) ?_
  apply (DiagonalizableGroup.pointsMulEquiv (R := k) (A := AlgebraicClosure k)
    (G := ULift.{u} (Multiplicative (ZMod p)))).injective
  ext a
  rw [map_pow, MonoidHom.pow_apply, ← map_pow, pow_one]
  have ha : a ^ p = 1 := ULift.ext (by
    rw [ULift.pow_down, ULift.one_down, ← ofAdd_toAdd a.down, ← ofAdd_nsmul, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul, ofAdd_zero])
  simp [ha]

/-- In characteristic `p`, the group `μₚ` has only unipotent geometric points but is not unipotent
in the comodule sense, so the geometric-point criterion needs a reducedness hypothesis. -/
theorem geometricallyUnipotentPoints_and_not_unipotent_rootsOfUnity (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    geometricallyUnipotentPointsCommHopfAlgProperty k
        (DiagonalizableGroup.coordinateRing k (RootsOfUnityGroup.characterGroup.{u} p)).obj ∧
      ¬ unipotentCommHopfAlgProperty k
        (DiagonalizableGroup.coordinateRing k (RootsOfUnityGroup.characterGroup.{u} p)).obj :=
  ⟨geometricallyUnipotentPoints_rootsOfUnity k p,
    UnipotentComodule.not_unipotent_rootsOfUnity k p (Fact.out : p.Prime).one_lt.ne'⟩

end TauCeti.Examples.UnipotentGeometricPoints
