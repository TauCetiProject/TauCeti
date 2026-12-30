/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Absolute
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Basic
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# The normalized regulator under base change

The BSD regulator `regulator` uses relative heights. The LMFDB convention
(`ec.regulator`) divides it by the absolute field degree raised to the Mordell–Weil rank.
The result is the absolute determinant of the Gram matrix for the pairing divided by the
field degree. Hence it is invariant under field embeddings that add no points.
Equality of ranks alone would allow the old basis to span a proper sublattice.
-/

public section

open Module

namespace WeierstrassCurve.Affine

variable {K L : Type*} [Field K] [NumberField K] [DecidableEq K]
  [Field L] [NumberField L] [DecidableEq L]

section

variable (W : Affine K) [W.IsElliptic]

/-- The regulator for the absolute canonical height on the Mordell–Weil group. -/
noncomputable def normalisedRegulator : ℝ :=
  regulator W / (finrank ℚ K : ℝ) ^ finrank ℤ (PointModTorsion W)

theorem normalisedRegulator_def :
    normalisedRegulator W =
      regulator W / (finrank ℚ K : ℝ) ^ finrank ℤ (PointModTorsion W) := (rfl)

/-- The normalized regulator is positive, including in rank zero. -/
theorem normalisedRegulator_pos : 0 < normalisedRegulator W := by
  rw [normalisedRegulator_def]
  exact div_pos (regulator_pos W) (pow_pos (Nat.cast_pos.mpr finrank_pos) _)

/-- The empty Gram matrix gives normalized regulator one. -/
@[simp]
theorem normalisedRegulator_eq_one_of_finrank_eq_zero
    (h : finrank ℤ (PointModTorsion W) = 0) : normalisedRegulator W = 1 := by
  simp [normalisedRegulator_def, h]

/-- Any integral basis computes the normalized regulator by the Gram determinant of
the pairing divided by the absolute degree. -/
theorem normalisedRegulator_eq_abs_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (PointModTorsion W)) :
    normalisedRegulator W = |((finrank ℚ K : ℝ)⁻¹ • neronTateGramMatrix W b).det| := by
  have hn : 0 ≤ (finrank ℚ K : ℝ)⁻¹ ^ Fintype.card ι := by positivity
  rw [normalisedRegulator_def, regulator_eq_abs_det_neronTateGramMatrix W b,
    finrank_eq_card_basis b, Matrix.det_smul, abs_mul, abs_of_nonneg hn, inv_pow, div_eq_inv_mul]

end

/-- Over the rationals the relative and normalized regulators coincide. -/
@[simp]
theorem normalisedRegulator_rat (W : Affine ℚ) [W.IsElliptic] :
    normalisedRegulator W = regulator W := by
  simp [normalisedRegulator_def]

/-- If every point after base change comes from the original field, the normalized
regulator is unchanged. The embedding need not be a chosen algebra structure. -/
theorem normalisedRegulator_baseChange {W : WeierstrassCurve K} [W.IsElliptic] (f : K →+* L)
    (hf : Function.Surjective (Point.mapAlong (W := W) f f.injective)) :
    normalisedRegulator (W.map f).toAffine = normalisedRegulator W.toAffine := by
  have hsurj : Function.Surjective (Point.mapAlongHom (W := W) f f.injective) := by
    simpa only [Function.Surjective, Point.mapAlongHom_apply] using hf
  let e := LinearEquiv.ofBijective (Point.mapAlongHom (W := W) f f.injective).toIntLinearMap
    ⟨Point.mapAlongHom_injective _ _, hsurj⟩
  let E := Submodule.Quotient.equiv _ _ e e.map_torsion
  have hpair (x y : PointModTorsion W.toAffine) :
      neronTatePairingModTorsion (W.map f).toAffine (E x) (E y) / finrank ℚ L =
        neronTatePairingModTorsion W.toAffine x y / finrank ℚ K := by
    induction x using Submodule.Quotient.induction_on with
    | _ P =>
      induction y using Submodule.Quotient.induction_on with
      | _ Q =>
        simp only [E, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
          neronTatePairingModTorsion_mk, LinearEquiv.coe_toLinearMap]
        have he (R : W.toAffine.Point) : e R = R.mapAlong f f.injective :=
          (LinearEquiv.ofBijective_apply _ R).trans (Point.mapAlongHom_apply _ _ _)
        rw [he, he]
        exact neronTatePairing_mapAlong_div_finrank f P Q
  let b := finBasis ℤ (PointModTorsion W.toAffine)
  rw [normalisedRegulator_eq_abs_det _ (b.map E), normalisedRegulator_eq_abs_det _ b]
  congr 2
  ext i j
  simp only [Matrix.smul_apply, neronTateGramMatrix_apply, Basis.map_apply, smul_eq_mul,
    ← div_eq_inv_mul, hpair]

end WeierstrassCurve.Affine
