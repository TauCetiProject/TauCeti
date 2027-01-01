/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Differential

/-!
# Quotients of pointed elliptic curves by finite subgroups

Let `X = (W, P)` be an elliptic curve over a field `F` with a marked point, and let `Φ` be a finite
subgroup of `W(F)`. Its quotient is `X / Φ = (W / Φ, π(P))`, where `W / Φ` is Vélu's equation and
`π` the Vélu isogeny. If `Φ` meets the multiples of `P` only in the point at infinity, then `π(P)`
has the same order as `P`.

A Weierstrass equation carries an invariant differential, and Vélu's equation is the one for which
`π` preserves it. So `X / Φ` represents the quotient together with the differential on it whose
pullback is the given one. Consequently quotients are compatible with changes of variables: if `C`
has scaling factor `u`, then `X / Φ` and the corresponding quotient of `C • X` differ by a change of
variables with the same factor `u`.

## Main definitions

* `TauCeti.PointedWeierstrassCurve.veluQuotient`: the quotient `(W / Φ, π(P))`.

## Main results

* `TauCeti.PointedWeierstrassCurve.addOrderOf_veluQuotient_point`: the order of the marked point is
  unchanged when `Φ` is disjoint from its multiples.
* `TauCeti.PointedWeierstrassCurve.exists_smul_veluQuotient_eq`: an isogeny `φ` with kernel `Φ`,
  degree `#Φ` and `φ^* ω = c ω` has target, marked by `φ(P)`, equal to `X / Φ` up to a change of
  variables with scaling factor `c`.
* `TauCeti.PointedWeierstrassCurve.exists_smul_veluQuotient_eq_veluQuotient_smul`: compatibility
  with changes of variables.

## References

* J. Vélu, *Isogénies entre courbes elliptiques*, C. R. Acad. Sci. Paris Sér. A 273 (1971),
  238–241.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.12 and III.5.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.Isogeny

namespace TauCeti.PointedWeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F] (X : PointedWeierstrassCurve F)
  [X.curve.IsElliptic] (Φ : AddSubgroup (X.curve⁄F).toAffine.Point) [Finite Φ]

/-- **The quotient of a pointed elliptic curve** `(W, P)` by a finite subgroup `Φ`: Vélu's quotient
curve `W / Φ`, marked by the image of `P` under the Vélu isogeny. The body is exposed because the
type of the marked point depends on the curve, so that `veluQuotient_point` can be stated. -/
@[expose]
noncomputable def veluQuotient : PointedWeierstrassCurve F :=
  ⟨veluCurve X.curve.toAffine Φ,
    (Hom.ofIsogeny (veluIsogeny X.curve.toAffine Φ)).pointMap X.point⟩

/-- The defining equation of `veluQuotient`. -/
theorem veluQuotient_def : X.veluQuotient Φ =
    ⟨veluCurve X.curve.toAffine Φ,
      (Hom.ofIsogeny (veluIsogeny X.curve.toAffine Φ)).pointMap X.point⟩ :=
  (rfl)

@[simp]
theorem veluQuotient_curve : (X.veluQuotient Φ).curve = veluCurve X.curve.toAffine Φ := (rfl)

/-- The marked point of `X / Φ` is the image of that of `X` under the Vélu isogeny. -/
theorem veluQuotient_point : (X.veluQuotient Φ).point =
    (Hom.ofIsogeny (veluIsogeny X.curve.toAffine Φ)).pointMap X.point := (rfl)

/-- The quotient of a pointed elliptic curve is a pointed elliptic curve. -/
instance isElliptic_curve_veluQuotient : (X.veluQuotient Φ).curve.IsElliptic :=
  inferInstanceAs (veluCurve X.curve.toAffine Φ).IsElliptic

/-- A multiple of the marked point of `X / Φ` vanishes exactly when the same multiple of the marked
point of `X` lies in `Φ`. -/
@[simp]
theorem zsmul_veluQuotient_point_eq_zero_iff (n : ℤ) :
    n • (X.veluQuotient Φ).point = 0 ↔
      n • Point.equivBaseChangeSelf X.curve.toAffine X.point ∈ Φ := by
  have h := mem_ker_iff_pointMap_eq_zero (veluIsogeny X.curve.toAffine Φ) (n • X.point)
  rw [ker_veluIsogeny, map_zsmul, Hom.pointMap_zsmul] at h
  rw [veluQuotient_point]
  exact h.symm

/-- The version of `zsmul_veluQuotient_point_eq_zero_iff` for natural multiples. -/
@[simp]
theorem nsmul_veluQuotient_point_eq_zero_iff (n : ℕ) :
    n • (X.veluQuotient Φ).point = 0 ↔
      n • Point.equivBaseChangeSelf X.curve.toAffine X.point ∈ Φ := by
  simpa only [natCast_zsmul] using zsmul_veluQuotient_point_eq_zero_iff X Φ n

variable {X Φ} in
/-- If `Φ` meets the multiples of the marked point only in the point at infinity, then the marked
point of `X / Φ` has the same order as that of `X`. -/
theorem addOrderOf_veluQuotient_point
    (h : Disjoint Φ (AddSubgroup.zmultiples (Point.equivBaseChangeSelf X.curve.toAffine X.point))) :
    addOrderOf (X.veluQuotient Φ).point = addOrderOf X.point := by
  refine Nat.dvd_antisymm ?_ ?_ <;> rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  · rw [nsmul_veluQuotient_point_eq_zero_iff, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
    exact Φ.zero_mem
  · have := (nsmul_veluQuotient_point_eq_zero_iff X Φ _).mp
      (addOrderOf_nsmul_eq_zero (X.veluQuotient Φ).point)
    rw [← (Point.equivBaseChangeSelf X.curve.toAffine).map_eq_zero_iff, map_nsmul]
    exact AddSubgroup.disjoint_def.mp h this (AddSubgroup.nsmul_mem_zmultiples _ _)

/-- Taking the quotient by `Φ` commutes with multiplying the marked point by an integer. -/
theorem veluQuotient_mk_zsmul (W : WeierstrassCurve F) [W.IsElliptic] (P : W.toAffine.Point)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] (n : ℤ) :
    veluQuotient ⟨W, n • P⟩ Φ =
      ⟨(veluQuotient ⟨W, P⟩ Φ).curve, n • (veluQuotient ⟨W, P⟩ Φ).point⟩ := by
  rw [veluQuotient_def, veluQuotient_def, mk_inj]
  exact Hom.pointMap_zsmul _ n P

variable {X Φ} in
/-- **Isogenies are quotients followed by changes of variables.** Let `φ : X.curve → W` be an
isogeny with kernel `Φ` and degree `#Φ`, and let `φ^* ω = c ω` for the invariant differentials. Then
a change of variables with scaling factor `c` carries `X / Φ` to `W` marked by `φ(P)`. -/
theorem exists_smul_veluQuotient_eq {W : WeierstrassCurve F} [W.IsElliptic]
    {φ : Isogeny X.curve.toAffine W.toAffine} (hΦ : φ.ker = Φ) (hcard : Nat.card Φ = φ.degree)
    {c : Fˣ} (hc : φ.pullbackDifferential (invariantDifferential W.toAffine) =
      (c : F) • invariantDifferential X.curve.toAffine) :
    ∃ C : VariableChange F, C.u = c ∧
      C • X.veluQuotient Φ = ⟨W, (Hom.ofIsogeny φ).pointMap X.point⟩ := by
  obtain ⟨C, ⟨hC, rfl⟩, -⟩ := existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
    (φ := veluIsogeny X.curve.toAffine Φ) (ψ := φ) (by simp) (by rw [hΦ, hcard])
    ((ker_veluIsogeny _ _).trans hΦ.symm)
  refine ⟨C, Units.ext ?_, ?_⟩
  · rw [pullbackDifferential_comp, LinearMap.comp_apply,
      pullbackDifferential_variableChangeIsogeny_invariantDifferential, map_smul,
      pullbackDifferential_veluIsogeny_invariantDifferential] at hc
    exact smul_left_injective F (invariantDifferential_ne_zero X.curve.toAffine) hc
  · clear hc hcard hΦ
    rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap]
    obtain rfl : C • veluCurve X.curve.toAffine Φ = W := hC
    rw [VariableChange.pointMap_ofIsogeny_variableChangeIsogeny, veluQuotient_def, smul_mk,
      AddEquiv.cast_apply, cast_eq, Point.coe_addEquivVariableChange_symm]

variable {X Φ} in
/-- **Quotients are compatible with changes of variables.** If the change of variables `C` carries
the subgroup `Φ` of `X` to the subgroup `Ψ` of `C • X`, then `X / Φ` and `(C • X) / Ψ` differ by a
change of variables with the same scaling factor as `C`. -/
theorem exists_smul_veluQuotient_eq_veluQuotient_smul (C : VariableChange F)
    {Ψ : AddSubgroup ((C • X).curve⁄F).toAffine.Point} [Finite Ψ]
    (hΨ : Ψ.map (X.curve.pointEquivVariableChange F C : _ →+ (X.curve⁄F).toAffine.Point) = Φ) :
    ∃ D : VariableChange F, D.u = C.u ∧ D • X.veluQuotient Φ = (C • X).veluQuotient Ψ := by
  have hcard : Nat.card Φ = Nat.card Ψ := by
    rw [← hΨ]
    exact AddSubgroup.card_map_of_injective (X.curve.pointEquivVariableChange F C).injective
  obtain ⟨D, hD, h⟩ := exists_smul_veluQuotient_eq (X := X) (Φ := Φ) (c := C.u)
    (φ := (veluIsogeny (C • X.curve).toAffine Ψ).comp (variableChangeIsogeny C rfl))
    (by rw [ker_comp_variableChangeIsogeny, ker_veluIsogeny, ← hΨ])
    (by rw [degree_comp, degree_variableChangeIsogeny, mul_one, hcard]
        exact (degree_veluIsogeny _ Ψ).symm)
    (by rw [pullbackDifferential_comp, LinearMap.comp_apply,
      pullbackDifferential_veluIsogeny_invariantDifferential,
      pullbackDifferential_variableChangeIsogeny_invariantDifferential])
  refine ⟨D, hD, h.trans (mk_inj.mpr ?_)⟩
  rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
    VariableChange.pointMap_ofIsogeny_variableChangeIsogeny, AddEquiv.cast_apply, cast_eq,
    Point.coe_addEquivVariableChange_symm]
  -- What is left is `smul_point`, stated for the point of the curve `C • X.curve`.
  rfl

end TauCeti.PointedWeierstrassCurve

end
