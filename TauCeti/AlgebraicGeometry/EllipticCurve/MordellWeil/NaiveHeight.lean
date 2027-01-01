/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.EllipticCurve
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

/-!
# Elementary properties of the naïve height on an elliptic curve

Mathlib defines the naïve height `Point.naiveHeight P = logHeight P.xRep` of an affine point of a
Weierstrass curve, proves the approximate parallelogram law for it and deduces Northcott
finiteness. Here we record the basic height laws and express the height using
the x-coordinate, including at infinity.

## Main results

* `WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁_xCoord` computes the height from x.
* `WeierstrassCurve.Affine.Point.naiveHeight_nonneg` : the naïve height is non-negative.
* `WeierstrassCurve.Affine.Point.naiveHeight_zero` : the point at infinity has height zero.
* `WeierstrassCurve.Affine.Point.naiveHeight_neg` : negation preserves the naïve height.

## References

* [M. Stoll, *EllipticCurves*](https://github.com/MichaelStollBayreuth/EllipticCurves), commit
  `66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e`, `EllipticCurves/MordellWeil.lean`, Apache-2.0.
-/

public section

open Height

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] [AdmissibleAbsValues F] {W : Affine F}

/-- **The naïve height is non-negative**, being a logarithmic height. -/
lemma Point.naiveHeight_nonneg (P : W.Point) : 0 ≤ P.naiveHeight := by
  rw [naiveHeight_eq_logHeight]
  positivity

/-- The point at infinity has height zero: its representative is `![1, 0]`. -/
@[simp]
lemma Point.naiveHeight_zero : (0 : W.Point).naiveHeight = 0 := by
  simp [naiveHeight_eq_logHeight]

/-- The naïve height is the logarithmic height of the x-coordinate, taken as zero at infinity. -/
lemma Point.naiveHeight_eq_logHeight₁_xCoord (P : W.Point) :
    P.naiveHeight = logHeight₁ P.xCoord := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y h => simp [Point.naiveHeight_eq_logHeight₁]

/-- Negation preserves the naïve height, since `P` and `-P` share an `x`-coordinate. -/
@[simp]
lemma Point.naiveHeight_neg (P : W.Point) : (-P).naiveHeight = P.naiveHeight := by
  simp [naiveHeight_eq_logHeight]

end WeierstrassCurve.Affine

end
