/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic

/-!
# Half-height normalization on elliptic curves

The divisor `(O)` is half of the polar divisor `2(O)` of the x-coordinate. Accordingly,
`WeierstrassCurve.Affine.Point.heightO` uses half of `Point.canonicalHeight`, and the
half-polar bilinear pairing `WeierstrassCurve.Affine.neronTatePairingO` uses half of
`neronTatePairing` from `CanonicalHeight.Basic`.

For height and pairing conventions, see [Müller–Stoll, *Computing canonical heights on elliptic
curves in quasi-linear time*, §3 and Remark 3.1](https://arxiv.org/abs/1509.08748v2).
-/

public section

open Height

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F} [AdmissibleAbsValues F] [DecidableEq F]

/-- The height in the `(O)` convention, namely half of the canonical x-height. -/
noncomputable def Point.heightO (P : W.Point) : ℝ :=
  P.canonicalHeight / 2

/-- The height `Point.heightO` is half of the canonical x-height. -/
theorem Point.heightO_eq (P : W.Point) : P.heightO = P.canonicalHeight / 2 := by
  rw [Point.heightO]

/-- The identity point has `Point.heightO` equal to zero. -/
@[simp]
theorem Point.heightO_zero : (0 : W.Point).heightO = 0 := by
  rw [Point.heightO_eq, Point.canonicalHeight_zero, zero_div]

/-- Negation preserves `Point.heightO`. -/
@[simp]
theorem Point.heightO_neg (P : W.Point) : (-P).heightO = P.heightO := by
  rw [Point.heightO_eq, Point.canonicalHeight_neg, ← Point.heightO_eq]

/-- Every torsion point has `Point.heightO` equal to zero. -/
theorem Point.heightO_eq_zero_of_isOfFinAddOrder {P : W.Point}
    (h : IsOfFinAddOrder P) : P.heightO = 0 := by
  rw [Point.heightO_eq, Point.canonicalHeight_eq_zero_of_isOfFinAddOrder h, zero_div]

/-- The `(O)` height and the canonical x-height have the same zero locus. -/
@[simp]
theorem Point.heightO_eq_zero_iff (P : W.Point) : P.heightO = 0 ↔ P.canonicalHeight = 0 := by
  rw [Point.heightO_eq, div_eq_zero_iff, or_iff_left two_ne_zero]

/-- The height `Point.heightO` is nonnegative. -/
theorem Point.heightO_nonneg [W.toAffine.IsElliptic] (P : W.Point) : 0 ≤ P.heightO := by
  rw [Point.heightO_eq]
  exact div_nonneg P.canonicalHeight_nonneg (by positivity)

/-- The height `Point.heightO` scales quadratically on integer multiples. -/
@[simp]
theorem Point.heightO_zsmul [W.toAffine.IsElliptic] (n : ℤ) (P : W.Point) :
    (n • P).heightO = (n : ℝ) ^ 2 * P.heightO := by
  simp only [Point.heightO_eq, Point.canonicalHeight_zsmul, mul_div_assoc]

/-- The height `Point.heightO` scales quadratically on natural multiples. -/
@[simp]
theorem Point.heightO_nsmul [W.toAffine.IsElliptic] (n : ℕ) (P : W.Point) :
    (n • P).heightO = (n : ℝ) ^ 2 * P.heightO := by
  simp only [Point.heightO_eq, Point.canonicalHeight_nsmul, mul_div_assoc]

/-- The half-polar bilinear pairing for the `(O)` height, half of `neronTatePairing`. -/
noncomputable def neronTatePairingO (W : Affine F) [W.toAffine.IsElliptic] :
    LinearMap.BilinMap ℤ W.Point ℝ :=
  (2⁻¹ : ℝ) • neronTatePairing W

/-- Each value of `neronTatePairingO` is half of the corresponding Néron–Tate value. -/
theorem neronTatePairingO_eq_div_two (W : Affine F) [W.toAffine.IsElliptic] (P Q : W.Point) :
    neronTatePairingO W P Q = neronTatePairing W P Q / 2 := by
  rw [neronTatePairingO]
  simp only [LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- The half-polar form of `Point.heightO` is `neronTatePairingO`. -/
theorem neronTatePairingO_eq_half_polar (W : Affine F) [W.toAffine.IsElliptic] (P Q : W.Point) :
    neronTatePairingO W P Q = ((P + Q).heightO - P.heightO - Q.heightO) / 2 := by
  simp only [neronTatePairingO_eq_div_two, neronTatePairing_apply, Point.heightO_eq]
  ring

/-- On the diagonal, `neronTatePairingO` recovers `Point.heightO`. -/
@[simp]
theorem neronTatePairingO_self (W : Affine F) [W.toAffine.IsElliptic] (P : W.Point) :
    neronTatePairingO W P P = P.heightO := by
  rw [neronTatePairingO_eq_div_two, neronTatePairing_self, Point.heightO_eq]

/-- The pairing `neronTatePairingO` is symmetric. -/
theorem neronTatePairingO_comm (W : Affine F) [W.toAffine.IsElliptic] (P Q : W.Point) :
    neronTatePairingO W P Q = neronTatePairingO W Q P := by
  simp only [neronTatePairingO_eq_div_two, neronTatePairing_comm P Q]

/-- The pairing `neronTatePairingO` vanishes on torsion in its first argument. -/
@[simp]
theorem neronTatePairingO_eq_zero_of_isOfFinAddOrder_left
    (W : Affine F) [W.toAffine.IsElliptic] {P : W.Point} (h : IsOfFinAddOrder P) (Q : W.Point) :
    neronTatePairingO W P Q = 0 := by
  rw [neronTatePairingO_eq_div_two, neronTatePairing_eq_zero_of_isOfFinAddOrder_left h, zero_div]

/-- The pairing `neronTatePairingO` vanishes on torsion in its second argument. -/
@[simp]
theorem neronTatePairingO_eq_zero_of_isOfFinAddOrder_right
    (W : Affine F) [W.toAffine.IsElliptic] (P : W.Point) {Q : W.Point} (h : IsOfFinAddOrder Q) :
    neronTatePairingO W P Q = 0 := by
  rw [neronTatePairingO_comm W P Q, neronTatePairingO_eq_zero_of_isOfFinAddOrder_left W h]

end WeierstrassCurve.Affine
