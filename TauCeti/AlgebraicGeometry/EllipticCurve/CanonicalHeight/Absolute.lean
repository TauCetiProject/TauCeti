/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
public import TauCeti.NumberTheory.Height.NumberField
import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Limit

/-!
# Absolute canonical height over number fields

The canonical height built from the relative logarithmic height depends on the ground field.
Dividing by the absolute degree gives the limit of `NumberField.absLogHeight₁` on the
x-coordinate of `n • P` divided by `n²` as `n` tends to infinity.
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
theorem canonicalHeight_eq_finrank_mul_absoluteCanonicalHeight (P : W.toAffine.Point) :
    P.canonicalHeight = finrank ℚ K * P.absoluteCanonicalHeight := by
  rw [absoluteCanonicalHeight_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne')]

/-- Negation preserves absolute canonical height. -/
@[simp]
theorem absoluteCanonicalHeight_neg (P : W.toAffine.Point) :
    (-P).absoluteCanonicalHeight = P.absoluteCanonicalHeight := by
  simp only [absoluteCanonicalHeight_def, canonicalHeight_neg]

variable [W.IsElliptic]

/-- The absolute canonical height is nonnegative. -/
theorem absoluteCanonicalHeight_nonneg (P : W.toAffine.Point) :
    0 ≤ P.absoluteCanonicalHeight := by
  rw [absoluteCanonicalHeight_def]
  exact div_nonneg P.canonicalHeight_nonneg (by positivity)

/-- The absolute canonical height vanishes exactly on torsion points. -/
@[simp]
theorem absoluteCanonicalHeight_eq_zero_iff_isOfFinAddOrder (P : W.toAffine.Point) :
    P.absoluteCanonicalHeight = 0 ↔ IsOfFinAddOrder P := by
  simp [absoluteCanonicalHeight_def, div_eq_zero_iff, finrank_pos.ne']

/-- The absolute canonical height scales quadratically under integer multiples. -/
@[simp]
theorem absoluteCanonicalHeight_zsmul (n : ℤ) (P : W.toAffine.Point) :
    (n • P).absoluteCanonicalHeight = (n : ℝ) ^ 2 * P.absoluteCanonicalHeight := by
  rw [absoluteCanonicalHeight_def, canonicalHeight_zsmul, mul_div_assoc,
    absoluteCanonicalHeight_def]
/-- The absolute canonical height scales quadratically under natural multiples. -/
@[simp]
theorem absoluteCanonicalHeight_nsmul (n : ℕ) (P : W.toAffine.Point) :
    (n • P).absoluteCanonicalHeight = (n : ℝ) ^ 2 * P.absoluteCanonicalHeight := by
  rw [absoluteCanonicalHeight_def, canonicalHeight_nsmul, mul_div_assoc,
    absoluteCanonicalHeight_def]

/-- The absolute canonical height is the limit along all natural multiples. -/
theorem tendsto_absLogHeight₁_nsmul_div_sq (P : W.toAffine.Point) :
    Tendsto (fun n : ℕ ↦ absLogHeight₁ (n • P).xCoord / (n : ℝ) ^ 2) atTop
      (𝓝 P.absoluteCanonicalHeight) := by
  rw [absoluteCanonicalHeight_def]
  exact (P.tendsto_naiveHeight_nsmul_div_sq.div_const
    (finrank ℚ K : ℝ)).congr' (Eventually.of_forall fun n ↦ by
      simp only [naiveHeight_eq_logHeight₁_xCoord, absLogHeight₁_eq_div,
        div_right_comm (b := (n : ℝ) ^ 2)])

/-- The doubling limit for the absolute height, with x-coordinate zero at infinity. -/
theorem tendsto_absLogHeight₁_two_pow_nsmul_div_four_pow (P : W.toAffine.Point) :
    Tendsto (fun n : ℕ ↦ absLogHeight₁ ((2 ^ n) • P).xCoord / 4 ^ n) atTop
      (𝓝 P.absoluteCanonicalHeight) := by
  have h : Tendsto (fun n : ℕ ↦ (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat, pow_right_comm (2 : ℝ) _ 2,
    show (2 : ℝ) ^ 2 = 4 by norm_num] using P.tendsto_absLogHeight₁_nsmul_div_sq.comp h

/-- An algebra homomorphism between number fields preserves absolute canonical heights. -/
@[simp]
theorem absoluteCanonicalHeight_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [Algebra R L] [Algebra S L] [IsScalarTower R S L]
    {C : WeierstrassCurve R} [(C.map (algebraMap R K)).IsElliptic]
    (σ : K →ₐ[S] L) (P : (C⁄K).toAffine.Point) :
    (Point.map σ P).absoluteCanonicalHeight = P.absoluteCanonicalHeight := by
  -- Base change is the map along the structure homomorphism.
  let _ : (C⁄K).IsElliptic := ‹(C.map (algebraMap R K)).IsElliptic›
  have : (WeierstrassCurve.baseChange C L).IsElliptic := C.map_baseChange σ ▸ inferInstance
  refine tendsto_nhds_unique
    (tendsto_absLogHeight₁_two_pow_nsmul_div_four_pow _) ?_
  refine P.tendsto_absLogHeight₁_two_pow_nsmul_div_four_pow.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [← map_nsmul, xCoord_map]
  exact congrArg (· / (4 : ℝ) ^ n) (absLogHeight₁_map σ.toRingHom _).symm

/-- Base change preserves height for points on the original curve. The general map rule
expects a point on `W⁄K`, which simplification does not identify with `W`. -/
@[simp]
theorem absoluteCanonicalHeight_map_ofId [Algebra K L] (P : W.toAffine.Point) :
    (Point.map (W' := W) (Algebra.ofId K L) P).absoluteCanonicalHeight =
      P.absoluteCanonicalHeight :=
  absoluteCanonicalHeight_map (C := W) (Algebra.ofId K L) P

/-- Extending the ground field preserves absolute canonical heights. Simplify before
`mapAlong_eq_map` changes the point but leaves the ambient curve as `W.map f`. -/
@[simp↓]
theorem absoluteCanonicalHeight_mapAlong (f : K →+* L) (P : W.toAffine.Point) :
    (P.mapAlong f f.injective).absoluteCanonicalHeight = P.absoluteCanonicalHeight := by
  -- With this algebra structure the base change is definitionally the curve mapped by f.
  let _ : Algebra K L := f.toAlgebra
  have hmap : P.mapAlong f f.injective = Point.map (W' := W) (Algebra.ofId K L) P := by
    simpa only [f.algebraMap_toAlgebra] using mapAlong_eq_map (K := L) P
  rw [hmap]
  exact absoluteCanonicalHeight_map_ofId (L := L) P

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
