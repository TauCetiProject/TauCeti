/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Normalization
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Basic

/-!
# Half-height normalization of the elliptic-curve regulator

The bilinear pairing `WeierstrassCurve.Affine.neronTatePairingOModTorsion` descends
`neronTatePairingO` from `CanonicalHeight.Normalization`. Its Gram matrix on a basis is half
of `neronTateGramMatrix` from `MordellWeil.Regulator.Basic`; the determinant comparison is
`WeierstrassCurve.Affine.abs_det_neronTatePairingOModTorsion_gram_eq_pow_mul_regulator`.
-/

public section

open Height

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] [AdmissibleAbsValues F] [DecidableEq F]

/-- The bilinear pairing `neronTatePairingO` on points modulo torsion. -/
noncomputable def neronTatePairingOModTorsion (W : Affine F) [W.toAffine.IsElliptic] :
    LinearMap.BilinMap ℤ (PointModTorsion W) ℝ :=
  (2⁻¹ : ℝ) • neronTatePairingModTorsion W

/-- Each value of `neronTatePairingOModTorsion` is half of the descended Néron–Tate pairing. -/
theorem neronTatePairingOModTorsion_eq_div_two (W : Affine F) [W.toAffine.IsElliptic]
    (x y : PointModTorsion W) :
    neronTatePairingOModTorsion W x y = neronTatePairingModTorsion W x y / 2 := by
  rw [neronTatePairingOModTorsion]
  simp only [LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- The pairing `neronTatePairingOModTorsion` agrees with `neronTatePairingO` on representatives. -/
@[simp]
theorem neronTatePairingOModTorsion_mk (W : Affine F) [W.toAffine.IsElliptic] (P Q : W.Point) :
    neronTatePairingOModTorsion W (Submodule.Quotient.mk P) (Submodule.Quotient.mk Q) =
      neronTatePairingO W P Q := by
  simp only [neronTatePairingOModTorsion_eq_div_two, neronTatePairingO_eq_div_two,
    neronTatePairingModTorsion_mk]

/-- The matrix of `neronTatePairingOModTorsion` in a basis is half of `neronTateGramMatrix`. -/
theorem neronTatePairingOModTorsion_gram_eq (W : Affine F) [W.toAffine.IsElliptic] {ι : Type*}
    (b : Module.Basis ι ℤ (PointModTorsion W)) :
    Matrix.of (fun i j ↦ neronTatePairingOModTorsion W (b i) (b j)) =
      (2⁻¹ : ℝ) • neronTateGramMatrix W b := by
  ext i j
  simp only [Matrix.of_apply, neronTatePairingOModTorsion_eq_div_two, Matrix.smul_apply,
    neronTateGramMatrix_apply, smul_eq_mul, div_eq_inv_mul]

/-- On any finite basis of `PointModTorsion W`, the absolute determinant of the Gram matrix of
`neronTatePairingOModTorsion` is `regulator W` times one half to the Mordell–Weil rank. -/
theorem abs_det_neronTatePairingOModTorsion_gram_eq_pow_mul_regulator
    (W : Affine F) [W.toAffine.IsElliptic] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ (PointModTorsion W)) :
    |(Matrix.of (fun i j ↦ neronTatePairingOModTorsion W (b i) (b j))).det| =
      (2⁻¹ : ℝ) ^ Module.finrank ℤ (PointModTorsion W) *
        @regulator F _ W _ _ _ (Module.Finite.of_basis b) := by
  let _ : Module.Finite ℤ (PointModTorsion W) := Module.Finite.of_basis b
  have hscale : 0 ≤ (2⁻¹ : ℝ) ^ Fintype.card ι := by positivity
  rw [neronTatePairingOModTorsion_gram_eq, Matrix.det_smul, abs_mul, abs_of_nonneg hscale]
  rw [Module.finrank_eq_card_basis b, regulator_eq_abs_det_neronTateGramMatrix W b]

end WeierstrassCurve.Affine
