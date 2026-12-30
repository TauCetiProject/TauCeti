/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.VariableChange

/-!
# The automorphisms of an elliptic curve acting on its points and its torsion

The automorphisms of an elliptic curve `W` fixing the point at infinity are the changes of
variables `α = (u, r, s, t)` fixing `W`, its stabilizer `W.autGroup`
(`TauCeti.Isogeny.Hom.autGroupEquivUnits`). Such an `α` acts on the points of `W` by the inverse
substitution `(x, y) ↦ (u⁻²(x - r), u⁻³(y - s(x - r) - t))`, and so on the `N`-torsion `W[N]` by a
`ZMod N`-linear automorphism. This is the action of `Aut(W)` on level-`N` structures: through
Mathlib's action of linear automorphisms on bases (`Module.Basis.smul_eq_map`), `Aut(W)` acts on
the ordered bases of `W[N]`.

## Main definitions

* `TauCeti.Isogeny.Hom.autGroupToTorsionLinearEquiv`: the action of `W.autGroup` on `W[N]`, as a
  group homomorphism to the `ZMod N`-linear automorphisms of `W[N]`.

## Main results

* `TauCeti.Isogeny.Hom.exists_pointMap_autGroupToUnits_some_eq`: the coordinate formula for the
  action of an automorphism on an affine point.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1 and III.10.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 3.1.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable {F : Type*} [Field F] [DecidableEq F]

/-- **The coordinate formula for an automorphism**: the automorphism of `W` given by a change of
variables `α = (u, r, s, t)` fixing `W` sends the affine point `(x, y)` to
`(u⁻²(x - r), u⁻³(y - s(x - r) - t))`. -/
theorem exists_pointMap_autGroupToUnits_some_eq (W : WeierstrassCurve F) [W.IsElliptic]
    (α : W.autGroup) {x y : F} (h : W.toAffine.Nonsingular x y) :
    ∃ h', (autGroupToUnits W.toAffine α : Hom W.toAffine W.toAffine).pointMap (.some x y h) =
      .some ((((α : VariableChange F).u⁻¹ : Fˣ) : F) ^ 2 * (x - (α : VariableChange F).r))
        ((((α : VariableChange F).u⁻¹ : Fˣ) : F) ^ 3 * (y - (α : VariableChange F).s *
          (x - (α : VariableChange F).r) - (α : VariableChange F).t)) h' := by
  have hα : (α : VariableChange F) • W = W := MulAction.mem_stabilizer_iff.mp α.property
  obtain ⟨h₁, he⟩ := Point.exists_equivVariableChange_symm_some_eq W α h
  rw [coe_autGroupToUnits, VariableChange.pointMap_ofIsogeny_variableChangeIsogeny,
    AddEquiv.cast_apply, Point.coe_addEquivVariableChange_symm, he, Point.cast_some hα]
  exact ⟨_, rfl⟩

variable (W : WeierstrassCurve.Affine F) [W.IsElliptic] (N : ℕ)

/-- **The automorphisms of `W` act on its `N`-torsion** by `ZMod N`-linear automorphisms: a change
of variables `α` fixing `W` acts on `W[N]` through the point map of the automorphism
`TauCeti.Isogeny.Hom.autGroupToUnits W α` of `W`. -/
noncomputable def autGroupToTorsionLinearEquiv :
    W.autGroup →* (AddSubgroup.torsionBy W.Point (N : ℤ) ≃ₗ[ZMod N]
      AddSubgroup.torsionBy W.Point (N : ℤ)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).toMonoidHom.comp <|
    (Units.map (torsionRepresentation W N).toMonoidHom).comp (autGroupToUnits W)

/-- An automorphism acts on the `N`-torsion through its point map. -/
@[simp]
theorem coe_autGroupToTorsionLinearEquiv_apply (α : W.autGroup)
    (P : AddSubgroup.torsionBy W.Point (N : ℤ)) :
    (autGroupToTorsionLinearEquiv W N α P : W.Point) =
      (autGroupToUnits W α : Hom W W).pointMap P := by
  simp [autGroupToTorsionLinearEquiv]

end TauCeti.Isogeny.Hom
