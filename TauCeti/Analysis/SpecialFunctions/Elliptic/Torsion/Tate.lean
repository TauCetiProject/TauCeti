/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.TateUniformization
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.WeilPairing
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.VariableChange

/-!
# The full torsion frame of the complex Tate curve

Let `τ` lie in the upper half-plane and `q = exp(2π i τ)`. The choice of `τ` fixes
`q^(1/N) = exp(2π i τ / N)`. Together with `ζ_N = exp(2π i / N)` this gives an ordered
frame of the `N`-torsion of the complex Tate curve for every positive `N`.

* `UpperHalfPlane.complexTateTorsionFrame` identifies `(ℤ/N)²` with the full torsion
  group via the change of Weierstrass variables from the lattice curve.
* `UpperHalfPlane.coe_complexTateTorsionFrame_intCast` identifies the point of coordinates
  `(a, b)` with the image of `exp(2π i (aτ + b) / N)` under complex Tate uniformization.
* `UpperHalfPlane.weilPairing_complexTateTorsionFrame_standard` gives the value `ζ_N`
  of the algebraic Weil pairing on this ordered frame. Thus sending the pairing value
  to the second point gives the canonical multiplicative marking.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.2.
* J. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, V.1.
-/

public noncomputable section

open Complex TauCeti TauCeti.Isogeny WeierstrassCurve
open scoped Real UpperHalfPlane

namespace UpperHalfPlane

variable (τ : ℍ) {q : ℂˣ} (hq : (q : ℂ) = cexp (2 * π * I * τ)) (N : ℕ) [NeZero N]

/-- The ordered full level structure `(q^(1/N), ζ_N)` of the complex Tate curve,
with the choice of root determined by `τ`. -/
def complexTateTorsionFrame :
    (Fin 2 → ZMod N) ≃ₗ[ℤ] AddSubgroup.torsionBy (complexTateCurve q).toAffine.Point (N : ℤ) :=
  (τ.periodPair.torsionEquivCoordinates N).symm.trans
    (((Affine.Point.addEquivVariableChange τ.periodPair.weierstrassCurve
      complexTateVariableChange).symm.trans
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
          (τ.complexTateVariableChange_smul_weierstrassCurve hq))).torsionByCongr
            (N : ℤ)).toIntLinearEquiv

/-- The Tate frame is the image of the lattice frame under the change of variables. -/
theorem coe_complexTateTorsionFrame (x : Fin 2 → ZMod N) :
    (τ.complexTateTorsionFrame hq N x : (complexTateCurve q).toAffine.Point) =
      AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
        (τ.complexTateVariableChange_smul_weierstrassCurve hq)
        ((Affine.Point.addEquivVariableChange _ complexTateVariableChange).symm
          ((τ.periodPair.torsionEquivCoordinates N).symm x)) := by
  rw [complexTateTorsionFrame, LinearEquiv.trans_apply, AddEquiv.coe_toIntLinearEquiv,
    AddEquiv.torsionByCongr_apply_coe, AddEquiv.trans_apply]

/-- In multiplicative uniformization the vector `(a, b)` represents the class of
`exp(2π i (aτ + b) / N)`, for arbitrary integer lifts of the coordinates. -/
theorem coe_complexTateTorsionFrame_intCast (a b : ℤ) :
    (τ.complexTateTorsionFrame hq N ![a, b] : (complexTateCurve q).toAffine.Point) =
      τ.complexTateUniformization hq
        (.ofMul ↑(Units.mk0 (cexp (2 * π * I * ((a * (τ : ℂ) + b) / N))) (exp_ne_zero _))) := by
  rw [coe_complexTateTorsionFrame, PeriodPair.torsionEquivCoordinates_symm_intCast,
    PeriodPair.coe_torsionEquivLatticeQuotient_symm_mk, AddEquiv.cast_apply,
    Affine.Point.coe_addEquivVariableChange_symm, cast_eq_iff_heq]
  have h := τ.complexTateVariableChange_smul_mk_weierstrassPoint hq
    ((a * (τ : ℂ) + b) / N)
  rw [PointedWeierstrassCurve.smul_mk] at h
  simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul,
    PeriodPair.latticeBasis_zero, PeriodPair.latticeBasis_one, periodPair_ω₁,
    periodPair_ω₂, mul_one] using (PointedWeierstrassCurve.mk.inj h).2

/-- The first frame point is the chosen `N`th root of `q` in multiplicative coordinates. -/
@[simp]
theorem coe_complexTateTorsionFrame_one_zero :
    (τ.complexTateTorsionFrame hq N ![1, 0] : (complexTateCurve q).toAffine.Point) =
      τ.complexTateUniformization hq
        (.ofMul ↑(Units.mk0 (cexp (2 * π * I * τ / N)) (exp_ne_zero _))) := by
  simpa [mul_div_assoc] using τ.coe_complexTateTorsionFrame_intCast hq N 1 0

/-- The second frame point is the standard root of unity in multiplicative coordinates. -/
@[simp]
theorem coe_complexTateTorsionFrame_zero_one :
    (τ.complexTateTorsionFrame hq N ![0, 1] : (complexTateCurve q).toAffine.Point) =
      τ.complexTateUniformization hq
        (.ofMul ↑(Units.mk0 (cexp (2 * π * I / N)) (exp_ne_zero _))) := by
  simpa [div_eq_mul_inv] using τ.coe_complexTateTorsionFrame_intCast hq N 0 1

/-- The Tate frame and the lattice frame have the same Weil pairing on all vectors. -/
theorem weilPairing_complexTateTorsionFrame (x y : Fin 2 → ZMod N) :
    letI := isElliptic_complexTateCurve q.ne_zero (hq ▸ τ.norm_exp_two_pi_I_lt_one)
    weilPairing (complexTateCurve q) N (NeZero.ne _)
      (τ.complexTateTorsionFrame hq N x) (τ.complexTateTorsionFrame hq N y) =
    weilPairing τ.periodPair.weierstrassCurve N (NeZero.ne _)
      ((τ.periodPair.torsionEquivCoordinates N).symm x)
      ((τ.periodPair.torsionEquivCoordinates N).symm y) := by
  let _ := isElliptic_complexTateCurve q.ne_zero (hq ▸ τ.norm_exp_two_pi_I_lt_one)
  let φ := variableChangeIsogeny complexTateVariableChange
    (τ.complexTateVariableChange_smul_weierstrassCurve hq)
  have h (u : Fin 2 → ZMod N) : (Hom.ofIsogeny φ).pointMap
      ((τ.periodPair.torsionEquivCoordinates N).symm u) = τ.complexTateTorsionFrame hq N u := by
    rw [VariableChange.pointMap_ofIsogeny_variableChangeIsogeny, coe_complexTateTorsionFrame]
  simpa only [φ, degree_variableChangeIsogeny, one_smul] using
    φ.weilPairing_eq_degree_nsmul_weilPairing N (NeZero.ne _) (h x) (h y)

/-- **The Weil pairing of `(q^(1/N), ζ_N)` on the complex Tate curve is `ζ_N`.** -/
@[simp]
theorem weilPairing_complexTateTorsionFrame_standard :
    letI := isElliptic_complexTateCurve q.ne_zero (hq ▸ τ.norm_exp_two_pi_I_lt_one)
    (((weilPairing (complexTateCurve q) N (NeZero.ne _)
      (τ.complexTateTorsionFrame hq N ![1, 0]) (τ.complexTateTorsionFrame hq N ![0, 1])).toMul :
        ℂˣ) : ℂ) = cexp (2 * π * I / N) := by
  rw [weilPairing_complexTateTorsionFrame, weilPairing_periodPair_standard]

/-- Reversing the Tate frame inverts the distinguished root of unity. -/
@[simp]
theorem weilPairing_complexTateTorsionFrame_standard_swap :
    letI := isElliptic_complexTateCurve q.ne_zero (hq ▸ τ.norm_exp_two_pi_I_lt_one)
    (((weilPairing (complexTateCurve q) N (NeZero.ne _)
      (τ.complexTateTorsionFrame hq N ![0, 1]) (τ.complexTateTorsionFrame hq N ![1, 0])).toMul :
        ℂˣ) : ℂ) =
      (cexp (2 * π * I / N))⁻¹ := by
  rw [weilPairing_complexTateTorsionFrame, weilPairing_periodPair_standard_swap]

end UpperHalfPlane
