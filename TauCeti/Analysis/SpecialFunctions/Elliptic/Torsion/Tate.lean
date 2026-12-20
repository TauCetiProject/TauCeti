/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupWithZero.Divisibility
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Marking
public import TauCeti.Analysis.SpecialFunctions.Elliptic.TateUniformization
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.WeilPairing
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.VariableChange
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp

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
* `UpperHalfPlane.coe_complexTateTorsionFrame_eq_zpow_mul_zpow` gives the multiplicative
  representative `(q^(1/N))^c ζ_N^d` of the row `(c, d)`.
* `UpperHalfPlane.weilPairing_complexTateTorsionFrame_intCast` computes the pairing of
  any two integer rows `(a, b)` and `(c, d)` as `ζ_N^(ad - bc)`.
* `UpperHalfPlane.isPrimitiveRoot_weilPairing_complexTateTorsionFrame` shows that this value
  is primitive when the determinant is coprime to `N`, so it defines a multiplicative marking
  by `IsPrimitiveRoot.weilPairingMarking`.
* `UpperHalfPlane.weilPairing_complexTateTorsionFrame_pow` shows that for `N = m * k`,
  raising the pairing at level `N` to the `k`th power gives the pairing of the same rows
  at level `m`.
* `UpperHalfPlane.weilPairing_complexTateTorsionFrame_of_det_eq_one` identifies the pairing
  with `ζ_N` in `μ_N` for a classical change of frame of determinant one.
* `UpperHalfPlane.weilPairingMarking_complexTateTorsionFrame_apply_of_det_eq_one` shows that
  the resulting marking sends `ζ_N` to the point represented by `(q^(1/N))^c ζ_N^d`.
* `UpperHalfPlane.weilPairingMarking_complexTateTorsionFrame_apply_of_upper_triangular` shows
  that for the standard frame `(P, Q)`, the marking of `(dP - bQ, aQ)` sends `ζ_N^d` to `Q`
  whenever `ad` is coprime to `N`.
* `UpperHalfPlane.weilPairingMarking_complexTateTorsionFrame_apply_component` shows that the
  marking of `(P, rQ)` sends `ζ_N` to `Q` for every component label `r` coprime to `N`.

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

/-- In multiplicative coordinates the row `(c, d)` represents `(q^(1/N))^c ζ_N^d`,
with the root of `q` fixed by `τ`. -/
theorem coe_complexTateTorsionFrame_eq_zpow_mul_zpow (c d : ℤ) :
    (τ.complexTateTorsionFrame hq N ![c, d] : (complexTateCurve q).toAffine.Point) =
      τ.complexTateUniformization hq
        (.ofMul ↑(Units.mk0 (cexp (2 * π * I * τ / N)) (exp_ne_zero _) ^ c *
          Units.mk0 (cexp (2 * π * I / N)) (exp_ne_zero _) ^ d)) := by
  rw [coe_complexTateTorsionFrame_intCast]
  refine congrArg (fun u : ℂˣ ↦ τ.complexTateUniformization hq (.ofMul ↑u)) (Units.ext ?_)
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← exp_intCast_mul,
    ← exp_add]
  apply congrArg cexp
  ring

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

/-- The pairing of two rows is `ζ_N` raised to their determinant. In particular a classical
change of frame of determinant one preserves the value `ζ_N`. -/
theorem weilPairing_complexTateTorsionFrame_intCast (a b c d : ℤ) :
    letI := isElliptic_complexTateCurve q.ne_zero (hq ▸ τ.norm_exp_two_pi_I_lt_one)
    (((weilPairing (complexTateCurve q) N (NeZero.ne _)
      (τ.complexTateTorsionFrame hq N ![a, b])
      (τ.complexTateTorsionFrame hq N ![c, d])).toMul : ℂˣ) : ℂ) =
      cexp (2 * π * I / N) ^ (a * d - b * c) := by
  rw [weilPairing_complexTateTorsionFrame, weilPairing_periodPair, ← exp_intCast_mul]
  push_cast
  apply congrArg cexp
  ring

variable {N} in
/-- Let `N = m * k` be positive. In `ℂˣ`, the Weil pairing of two integer rows in the
level-`m` Tate frame is the `k`th power of their pairing in the level-`N` frame. -/
theorem weilPairing_complexTateTorsionFrame_pow {m k : ℕ} (hk : m * k = N) (a b c d : ℤ) :
    letI := isElliptic_complexTateCurve q.ne_zero (hq ▸ τ.norm_exp_two_pi_I_lt_one)
    letI : NeZero m := .of_dvd (Dvd.intro k hk)
    ((weilPairing (complexTateCurve q) N (NeZero.ne _)
      (τ.complexTateTorsionFrame hq N ![a, b])
      (τ.complexTateTorsionFrame hq N ![c, d])).toMul : ℂˣ) ^ k =
    ((weilPairing (complexTateCurve q) m (NeZero.ne _)
      (τ.complexTateTorsionFrame hq m ![a, b])
      (τ.complexTateTorsionFrame hq m ![c, d])).toMul : ℂˣ) := by
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, weilPairing_complexTateTorsionFrame_intCast]
  have hd : m ∣ N := Dvd.intro k hk
  rw [Nat.eq_div_of_mul_eq_right (NeZero.of_dvd hd).out hk]
  simpa only [map_pow, zpowGroupHom_apply] using
    congrArg (zpowGroupHom (a * d - b * c)) (exp_two_pi_I_div_pow_div (NeZero.ne N) hd)

variable (a b c d : ℤ)

/-- Rows of determinant coprime to `N` have a primitive `N`-th root as their pairing. -/
theorem isPrimitiveRoot_weilPairing_complexTateTorsionFrame
    (h : IsCoprime (a * d - b * c) (N : ℤ)) :
    letI := isElliptic_complexTateCurve q.ne_zero (hq ▸ τ.norm_exp_two_pi_I_lt_one)
    IsPrimitiveRoot (((weilPairing (complexTateCurve q) N (NeZero.ne _)
      (τ.complexTateTorsionFrame hq N ![a, b])
      (τ.complexTateTorsionFrame hq N ![c, d])).toMul : ℂˣ) : ℂ) N := by
  rw [weilPairing_complexTateTorsionFrame_intCast]
  exact (isPrimitiveRoot_exp N (NeZero.ne _)).zpow_of_gcd_eq_one _
    (Int.isCoprime_iff_gcd_eq_one.mp h)

variable (hdet : a * d - b * c = 1)

include hdet in
/-- A change of frame of determinant one preserves the distinguished element `ζ_N` of `μ_N`. -/
theorem weilPairing_complexTateTorsionFrame_of_det_eq_one :
    letI := isElliptic_complexTateCurve q.ne_zero (hq ▸ τ.norm_exp_two_pi_I_lt_one)
    weilPairing (complexTateCurve q) N (NeZero.ne _)
      (τ.complexTateTorsionFrame hq N ![a, b]) (τ.complexTateTorsionFrame hq N ![c, d]) =
        .ofMul (isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity := by
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  rw [toMul_ofMul, IsPrimitiveRoot.val_toRootsOfUnity_coe,
    weilPairing_complexTateTorsionFrame_intCast, hdet, zpow_one]

/-- For a classical change of frame of determinant one, the multiplicative marking sends
`ζ_N = exp(2π i / N)` to the point with coordinates `(c, d)`. -/
@[simp]
theorem weilPairingMarking_complexTateTorsionFrame_apply_of_det_eq_one :
    letI := isElliptic_complexTateCurve q.ne_zero (hq ▸ τ.norm_exp_two_pi_I_lt_one)
    (τ.isPrimitiveRoot_weilPairing_complexTateTorsionFrame hq N a b c d
      (by rw [hdet]; exact isCoprime_one_left)).weilPairingMarking
        (.ofMul (isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity) =
      τ.complexTateTorsionFrame hq N ![c, d] := by
  simp only [← τ.weilPairing_complexTateTorsionFrame_of_det_eq_one hq N a b c d hdet,
    IsPrimitiveRoot.weilPairingMarking_apply_weilPairing]

/-- Suppose `ad` is coprime to `N`. Applying the adjugate of the upper triangular matrix
with rows `(a, b)`, `(0, d)` to the standard Tate frame `(P, Q)` gives `(dP - bQ, aQ)`.
Its multiplicative marking sends `ζ_N^d` to the original second point `Q`. -/
@[simp↓]
theorem weilPairingMarking_complexTateTorsionFrame_apply_of_upper_triangular
    (h : IsCoprime (d * a) (N : ℤ)) :
    letI := isElliptic_complexTateCurve q.ne_zero (hq ▸ τ.norm_exp_two_pi_I_lt_one)
    (τ.isPrimitiveRoot_weilPairing_complexTateTorsionFrame hq N d (-b) 0 a
      (by simpa only [mul_zero, sub_zero] using h)).weilPairingMarking
        (d • Additive.ofMul (isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity) =
      τ.complexTateTorsionFrame hq N ![0, 1] := by
  let _ := isElliptic_complexTateCurve q.ne_zero (hq ▸ τ.norm_exp_two_pi_I_lt_one)
  -- Compare the a-multiples using the pairing ζ_N^(da), then cancel a on the N-torsion.
  refine h.of_mul_left_right.eq_of_zsmul_eq_zsmul ?_ ?_
  · simp only [← map_zsmul]
    refine (congrArg _ ?_).trans
      ((IsPrimitiveRoot.weilPairingMarking_apply_weilPairing _).trans ?_)
    · refine Additive.toMul.injective (rootsOfUnity.coe_injective ?_)
      simp only [smul_smul, mul_comm a d, toMul_zsmul, toMul_ofMul, Subgroup.coe_zpow,
        Units.val_zpow_eq_zpow_val, IsPrimitiveRoot.val_toRootsOfUnity_coe,
        weilPairing_complexTateTorsionFrame_intCast, mul_zero, sub_zero]
    · apply congrArg (τ.complexTateTorsionFrame hq N)
      simp only [Matrix.smul_vec2, smul_zero, zsmul_one, Int.cast_zero]
  -- The frame's AddSubgroup.torsionBy is the additive subgroup of the marking's
  -- Submodule.torsionBy ℤ, so the same annihilation lemma applies to both points.
  · simp only [Submodule.smul_torsionBy]

/-- On the component of pairing `ζ_N^r`, the frame `(P, rQ)` induces a multiplicative marking
sending `ζ_N` to `Q` for every `r` coprime to `N`. -/
@[simp↓]
theorem weilPairingMarking_complexTateTorsionFrame_apply_component (r : ℤ)
    (hr : IsCoprime r (N : ℤ)) :
    letI := isElliptic_complexTateCurve q.ne_zero (hq ▸ τ.norm_exp_two_pi_I_lt_one)
    (τ.isPrimitiveRoot_weilPairing_complexTateTorsionFrame hq N 1 0 0 r
      (by simpa only [one_mul, mul_zero, sub_zero] using hr)).weilPairingMarking
        (.ofMul (isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity) =
      τ.complexTateTorsionFrame hq N ![0, 1] := by
  simpa only [neg_zero, one_smul] using
    τ.weilPairingMarking_complexTateTorsionFrame_apply_of_upper_triangular hq N r 0 1
      (by simpa only [one_mul] using hr)

end UpperHalfPlane
