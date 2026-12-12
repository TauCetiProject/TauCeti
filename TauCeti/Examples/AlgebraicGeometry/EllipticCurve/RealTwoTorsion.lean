/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Real
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

/-!
# Real two-torsion and the real doubling quotient in both sign cases

Two curves over `ℝ` show both values of `WeierstrassCurve.realComponentCount`:

* `y² = x³ - x` has `Δ = 64 > 0`: the cubic `x³ - x` has the three real roots `-1`, `0` and `1`,
  so `E(ℝ)[2]` has four elements and `E(ℝ) ⧸ 2 E(ℝ)` has two;
* `y² = x³ + 1` has `Δ = -432 < 0`: the cubic `x³ + 1` has the single real root `-1`, so
  `E(ℝ)[2] = {O, (-1, 0)}` has two elements and `E(ℝ) ⧸ 2 E(ℝ)` is trivial.
-/

public section

namespace TauCeti.Examples.RealTwoTorsion

open WeierstrassCurve

/-! ### `y² = x³ - x`: two real components -/

/-- The curve `y² = x³ - x` has discriminant `64`. -/
lemma Δ_shortCurve_neg_one_zero : (shortCurve (-1 : ℝ) 0).Δ = 64 := by
  rw [Δ_of_isShortNF]
  norm_num

instance : (shortCurve (-1 : ℝ) 0).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [Δ_shortCurve_neg_one_zero]; norm_num)⟩

example : Nat.card (Submodule.torsionBy ℤ (shortCurve (-1 : ℝ) 0).toAffine.Point 2) = 4 := by
  rw [natCard_torsionBy_two_eq_two_mul_realComponentCount,
    realComponentCount_of_pos (by rw [Δ_shortCurve_neg_one_zero]; norm_num)]

example : (nsmulAddMonoidHom (α := (shortCurve (-1 : ℝ) 0).toAffine.Point) 2).range.index = 2 := by
  rw [index_range_nsmul_two_eq_realComponentCount,
    realComponentCount_of_pos (by rw [Δ_shortCurve_neg_one_zero]; norm_num)]

/-! ### `y² = x³ + 1`: one real component -/

/-- The curve `y² = x³ + 1` has discriminant `-432`. -/
lemma Δ_shortCurve_zero_one : (shortCurve (0 : ℝ) 1).Δ = -432 := by
  rw [Δ_of_isShortNF]
  norm_num

instance : (shortCurve (0 : ℝ) 1).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [Δ_shortCurve_zero_one]; norm_num)⟩

example : Nat.card (Submodule.torsionBy ℤ (shortCurve (0 : ℝ) 1).toAffine.Point 2) = 2 := by
  rw [natCard_torsionBy_two_eq_two_mul_realComponentCount,
    realComponentCount_of_nonpos (by rw [Δ_shortCurve_zero_one]; norm_num)]

example : (nsmulAddMonoidHom (α := (shortCurve (0 : ℝ) 1).toAffine.Point) 2).range.index = 1 := by
  rw [index_range_nsmul_two_eq_realComponentCount,
    realComponentCount_of_nonpos (by rw [Δ_shortCurve_zero_one]; norm_num)]

end TauCeti.Examples.RealTwoTorsion
