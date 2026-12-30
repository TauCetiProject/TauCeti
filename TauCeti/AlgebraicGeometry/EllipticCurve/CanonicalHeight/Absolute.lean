/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
public import TauCeti.NumberTheory.Height.NumberField

/-!
# Absolute canonical height over number fields

The canonical height built from the relative logarithmic height depends on the ground field.
Dividing by the absolute degree gives the limit computed with `NumberField.absLogHeight₁`.
This retains the normalization of the x-coordinate height (twice the height for the origin
divisor). It makes the height and the corresponding normalized pairing invariant under field
embeddings, even when the Mordell–Weil rank increases.
-/

public section

open Filter Module NumberField Topology

namespace WeierstrassCurve.Affine

variable {K L : Type*} [Field K] [NumberField K] [DecidableEq K]
  [Field L] [NumberField L] [DecidableEq L] {W : WeierstrassCurve K}

namespace Point

/-- The canonical height for the absolute logarithmic height of the x-coordinate. -/
noncomputable def absoluteCanonicalHeight (P : W.toAffine.Point) : ℝ :=
  P.canonicalHeight / finrank ℚ K

theorem absoluteCanonicalHeight_def (P : W.toAffine.Point) :
    P.absoluteCanonicalHeight = P.canonicalHeight / finrank ℚ K := (rfl)

/-- The point at infinity has absolute canonical height zero. -/
@[simp]
theorem absoluteCanonicalHeight_zero : (0 : W.toAffine.Point).absoluteCanonicalHeight = 0 := by
  simp [absoluteCanonicalHeight_def]

/-- The relative canonical height is the absolute one multiplied by the field degree. -/
theorem canonicalHeight_eq_finrank_mul_absolute (P : W.toAffine.Point) :
    P.canonicalHeight = finrank ℚ K * P.absoluteCanonicalHeight := by
  rw [absoluteCanonicalHeight_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne')]

variable [W.IsElliptic]

/-- The doubling limit for the absolute height, with x-coordinate zero at infinity. -/
theorem tendsto_absLogHeight₁_two_pow_nsmul_div_four_pow (P : W.toAffine.Point) :
    Tendsto (fun n : ℕ ↦ absLogHeight₁ ((2 ^ n) • P).xCoord / 4 ^ n) atTop
      (𝓝 P.absoluteCanonicalHeight) := by
  have hx (Q : W.toAffine.Point) : Q.naiveHeight = Height.logHeight₁ Q.xCoord := by
    cases Q with
    | zero => simp [← zero_def]
    | some x y h => simp [naiveHeight_eq_logHeight₁]
  rw [absoluteCanonicalHeight_def]
  exact (P.tendsto_naiveHeight_two_pow_nsmul_div_four_pow.div_const
    (finrank ℚ K : ℝ)).congr' (Eventually.of_forall fun n ↦ by
      simp only [hx, absLogHeight₁_eq_div, div_right_comm (b := (4 : ℝ) ^ n)])

/-- Extending the ground field preserves absolute canonical heights. -/
@[simp]
theorem absoluteCanonicalHeight_mapAlong (f : K →+* L) (P : W.toAffine.Point) :
    (P.mapAlong f f.injective).absoluteCanonicalHeight = P.absoluteCanonicalHeight := by
  refine tendsto_nhds_unique
    (tendsto_absLogHeight₁_two_pow_nsmul_div_four_pow _) ?_
  refine P.tendsto_absLogHeight₁_two_pow_nsmul_div_four_pow.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [← mapAlongHom_apply, ← map_nsmul, mapAlongHom_apply, xCoord_mapAlong, absLogHeight₁_map]

end Point

/-- The Néron–Tate pairing divided by the absolute degree is unchanged by field embeddings. -/
theorem neronTatePairing_mapAlong_div_finrank [W.IsElliptic] (f : K →+* L)
    (P Q : W.toAffine.Point) :
    neronTatePairing (W.map f).toAffine (P.mapAlong f f.injective) (Q.mapAlong f f.injective) /
      finrank ℚ L = neronTatePairing W.toAffine P Q / finrank ℚ K := by
  rw [neronTatePairing_apply, neronTatePairing_apply, ← Point.mapAlong_add,
    div_right_comm, div_right_comm _ 2]
  simp only [sub_div, ← Point.absoluteCanonicalHeight_def, Point.absoluteCanonicalHeight_mapAlong]

end WeierstrassCurve.Affine
