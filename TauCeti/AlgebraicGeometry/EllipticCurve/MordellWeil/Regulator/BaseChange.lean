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
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# The normalized regulator under base change

The BSD regulator `regulator` uses relative heights. The LMFDB convention
(`ec.regulator`) divides it by the absolute field degree raised to the Mordell–Weil rank.
The result is the absolute determinant of the Gram matrix for the pairing divided by the
field degree. Hence it is invariant under field embeddings that add no points modulo torsion.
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
noncomputable def normalizedRegulator : ℝ :=
  regulator W / (finrank ℚ K : ℝ) ^ finrank ℤ (PointModTorsion W)

theorem normalizedRegulator_def :
    normalizedRegulator W =
      regulator W / (finrank ℚ K : ℝ) ^ finrank ℤ (PointModTorsion W) := (rfl)

/-- The normalized regulator is positive, including in rank zero. -/
theorem normalizedRegulator_pos : 0 < normalizedRegulator W := by
  rw [normalizedRegulator_def]
  exact div_pos (regulator_pos W) (pow_pos (Nat.cast_pos.mpr finrank_pos) _)

/-- The empty Gram matrix gives normalized regulator one. -/
@[simp]
theorem normalizedRegulator_eq_one_of_finrank_eq_zero
    (h : finrank ℤ (PointModTorsion W) = 0) : normalizedRegulator W = 1 := by
  simp [normalizedRegulator_def, h]

/-- Any integral basis computes the normalized regulator by the Gram determinant of
the pairing divided by the absolute degree. -/
theorem normalizedRegulator_eq_abs_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (PointModTorsion W)) :
    normalizedRegulator W = |((finrank ℚ K : ℝ)⁻¹ • neronTateGramMatrix W b).det| := by
  have hn : 0 ≤ (finrank ℚ K : ℝ)⁻¹ ^ Fintype.card ι := by positivity
  rw [normalizedRegulator_def, regulator_eq_abs_det_neronTateGramMatrix W b,
    finrank_eq_card_basis b, Matrix.det_smul, abs_mul, abs_of_nonneg hn, inv_pow, div_eq_inv_mul]

end

/-- Over the rationals the relative and normalized regulators coincide. -/
@[simp]
theorem normalizedRegulator_rat (W : Affine ℚ) [W.IsElliptic] :
    normalizedRegulator W = regulator W := by
  simp [normalizedRegulator_def]

/-- If every point descends modulo torsion, the normalized
regulator is unchanged. The embedding need not be a chosen algebra structure. -/
theorem normalizedRegulator_baseChange {W : WeierstrassCurve K} [W.IsElliptic] (f : K →+* L)
    (hf : ∀ Q : (W.map f).toAffine.Point, ∃ P : W.toAffine.Point,
      Q - P.mapAlong f f.injective ∈ Submodule.torsion ℤ (W.map f).toAffine.Point) :
    normalizedRegulator (W.map f).toAffine = normalizedRegulator W.toAffine := by
  let g := (Point.mapAlongHom (W := W) f f.injective).toIntLinearMap
  have hg (P : W.toAffine.Point) : g P = P.mapAlong f f.injective :=
    Point.mapAlongHom_apply _ _ _
  let G := (Submodule.torsion ℤ _).mapQ _ g g.le_comap_torsion
  have hinj : Function.Injective G := by
    have hi : Function.Injective g := Point.mapAlongHom_injective _ _
    exact (Submodule.mapQ_injective_iff _ _ g _).mpr (g.comap_torsion_of_injective hi).le
  have hsurj : Function.Surjective G := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ Q =>
      obtain ⟨P, hP⟩ := hf Q
      refine ⟨Submodule.Quotient.mk P, ?_⟩
      rw [Submodule.mapQ_apply, hg]
      exact ((Submodule.Quotient.eq _).mpr hP).symm
  let E := LinearEquiv.ofBijective G ⟨hinj, hsurj⟩
  have hE (P : W.toAffine.Point) :
      E (Submodule.Quotient.mk P) = Submodule.Quotient.mk (P.mapAlong f f.injective) := by
    refine (LinearEquiv.ofBijective_apply G (Submodule.Quotient.mk P)).trans ?_
    rw [Submodule.mapQ_apply, hg]
  have hpair (x y : PointModTorsion W.toAffine) :
      neronTatePairingModTorsion (W.map f).toAffine (E x) (E y) / finrank ℚ L =
        neronTatePairingModTorsion W.toAffine x y / finrank ℚ K := by
    induction x using Submodule.Quotient.induction_on with
    | _ P =>
      induction y using Submodule.Quotient.induction_on with
      | _ Q =>
        simp only [hE, neronTatePairingModTorsion_mk]
        exact neronTatePairing_mapAlong_div_finrank f P Q
  let b := finBasis ℤ (PointModTorsion W.toAffine)
  rw [normalizedRegulator_eq_abs_det _ (b.map E), normalizedRegulator_eq_abs_det _ b]
  congr 2
  ext i j
  simp only [Matrix.smul_apply, neronTateGramMatrix_apply, Basis.map_apply, smul_eq_mul,
    ← div_eq_inv_mul, hpair]

end WeierstrassCurve.Affine
