/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Basic

/-!
# Half-height normalization on elliptic curves

The divisor `(O)` is half of the polar divisor `2(O)` of the x-coordinate. Accordingly,
`WeierstrassCurve.Affine.Point.heightO` uses half of `Point.canonicalHeight`, and the
half-polar form `WeierstrassCurve.Affine.neronTatePairingO` uses half of `neronTatePairing`.
The absolute Gram determinant of this form on the points modulo torsion is related to
`regulator` by
`WeierstrassCurve.Affine.abs_det_matrix_neronTatePairingOModTorsion_eq_pow_mul_regulator`.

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
@[simp]
theorem Point.heightO_eq (P : W.Point) : P.heightO = P.canonicalHeight / 2 := by
  rw [Point.heightO]

/-- The half-polar pairing for the `(O)` height, half of `neronTatePairing`. -/
noncomputable def neronTatePairingO (W : Affine F) [W.toAffine.IsElliptic] (P Q : W.Point) : ℝ :=
  neronTatePairing W P Q / 2

/-- Each value of `neronTatePairingO` is half of the corresponding Néron–Tate value. -/
@[simp]
theorem neronTatePairingO_apply (W : Affine F) [W.toAffine.IsElliptic] (P Q : W.Point) :
    neronTatePairingO W P Q = neronTatePairing W P Q / 2 := by
  rw [neronTatePairingO]

/-- The half-polar form of `Point.heightO` is `neronTatePairingO`. -/
theorem neronTatePairingO_eq_half_polar (W : Affine F) [W.toAffine.IsElliptic] (P Q : W.Point) :
    neronTatePairingO W P Q = ((P + Q).heightO - P.heightO - Q.heightO) / 2 := by
  simp only [neronTatePairingO_apply, neronTatePairing_apply, Point.heightO_eq]
  ring

variable (W) in
/-- The pairing `neronTatePairingO` on points modulo torsion. -/
noncomputable def neronTatePairingOModTorsion [W.toAffine.IsElliptic]
    (x y : PointModTorsion W) : ℝ :=
  neronTatePairingModTorsion W x y / 2

variable (W) in
/-- Each value of `neronTatePairingOModTorsion` is half of the descended Néron–Tate pairing. -/
@[simp]
theorem neronTatePairingOModTorsion_apply [W.toAffine.IsElliptic] (x y : PointModTorsion W) :
    neronTatePairingOModTorsion W x y = neronTatePairingModTorsion W x y / 2 := by
  rw [neronTatePairingOModTorsion]

/-- The value of `neronTatePairingO` can be computed on points modulo torsion. -/
theorem neronTatePairingO_eq_modTorsion (W : Affine F) [W.toAffine.IsElliptic] (P Q : W.Point) :
    neronTatePairingO W P Q =
      neronTatePairingOModTorsion W (Submodule.Quotient.mk P) (Submodule.Quotient.mk Q) := by
  simp only [neronTatePairingOModTorsion_apply, neronTatePairingO_apply,
    neronTatePairingModTorsion_mk]

/-- On any finite basis of `PointModTorsion W`, the absolute Gram determinant of the
`(O)` half-polar pairing is `regulator W` scaled by one half to the Mordell–Weil rank. -/
theorem abs_det_matrix_neronTatePairingOModTorsion_eq_pow_mul_regulator
    (W : Affine F) [W.toAffine.IsElliptic] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ (PointModTorsion W)) :
    |(Matrix.of fun i j ↦ neronTatePairingOModTorsion W (b i) (b j)).det| =
      (2⁻¹ : ℝ) ^ Module.finrank ℤ (PointModTorsion W) *
        @regulator F _ W _ _ _ (Module.Finite.of_basis b) := by
  classical
  let _ : Module.Finite ℤ (PointModTorsion W) := Module.Finite.of_basis b
  have hgram : (Matrix.of fun i j ↦ neronTatePairingOModTorsion W (b i) (b j)) =
      (2⁻¹ : ℝ) • neronTateGramMatrix W b := by
    ext i j
    simp only [Matrix.of_apply, neronTatePairingOModTorsion_apply, Matrix.smul_apply, smul_eq_mul,
      neronTateGramMatrix_apply, div_eq_inv_mul]
  have hscale : 0 ≤ (2⁻¹ : ℝ) ^ Fintype.card ι := by positivity
  rw [hgram, Matrix.det_smul, abs_mul, abs_of_nonneg hscale]
  rw [Module.finrank_eq_card_basis b, regulator_eq_abs_det_neronTateGramMatrix W b]

end WeierstrassCurve.Affine
