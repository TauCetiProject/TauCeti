/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace
import TauCeti.AlgebraicGeometry.EllipticCurve.SingularPointCount

/-!
# The Hasse bound

For an elliptic curve `E` over a finite field `𝔽_q`, the number of rational points is within `2√q`
of `q + 1`. In integer form, the Frobenius trace `a_q = q + 1 - #E(𝔽_q)` satisfies `a_q² ≤ 4q`.

## Main results

* `WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card`: `a_q² ≤ 4q`.
* `WeierstrassCurve.hasse_bound`: the same bound, stated for the point count.
* `WeierstrassCurve.natCard_point_lt_natCard_sq`: for `q ≥ 3`, a Weierstrass curve has fewer
  than `q²` points.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.1.1.

## Provenance

The AINTLIB `HasseWeil` project (Chris Birkbeck, Apache-2.0) at commit
`c3415f32a313e19ace43e05479aeaa0d56ca287a` proves the real form `|#E(𝔽_q) - q - 1| ≤ 2√q` as
`HasseWeil.WeilPairing.hasse_bound` in `HasseWeil/HasseBound.lean`, assembled from Weil-pairing
scalings of individual isogenies. Nothing is taken from the source: the statements here are the
integer form, for TauCeti's elliptic curves and their Frobenius trace.
-/

public section

namespace WeierstrassCurve

variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic]

omit [W.IsElliptic] in
/-- **The Hasse bound**, in trace form: over a finite field with `q` elements, the Frobenius trace
`a_q` of a Weierstrass curve satisfies `a_q² ≤ 4q`. For an elliptic curve this is the Hasse bound;
for a singular curve the trace is `0` or `±1`. `hasse_bound` states the same inequality in terms
of the number of points of an elliptic curve. -/
theorem frobeniusTrace_sq_le_four_mul_card : W.frobeniusTrace ^ 2 ≤ 4 * Nat.card F := by
  by_cases hΔ : W.Δ = 0
  · have hq : 1 < Nat.card F := Finite.one_lt_card
    by_cases hc₄ : W.c₄ = 0
    · rw [W.frobeniusTrace_eq_zero_of_c₄_eq_zero hΔ hc₄]
      positivity
    · by_cases hs : W.nodePolynomial.Splits
      · rw [W.frobeniusTrace_eq_one_of_splits hΔ hc₄ hs]
        omega
      · rw [W.frobeniusTrace_eq_neg_one_of_not_splits hΔ hs]
        omega
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  -- Over an algebraic closure, `deg (r π - s) = q r² - a_q r s + s²`. Degrees are non-negative,
  -- and at `(r, s) = (a_q, 2q)` this form is `q (4q - a_q²)`.
  have h := (Int.natCast_nonneg _).trans_eq <|
    TauCeti.Isogeny.Hom.degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace
      (K := AlgebraicClosure F) W.toAffine W.frobeniusTrace (2 * Nat.card F)
  have hq : (0 : ℤ) < Nat.card F := Nat.cast_pos.mpr Nat.card_pos
  nlinarith

omit [W.IsElliptic] in
/-- The absolute Frobenius trace of any Weierstrass curve over a finite field is at most
twice the square root of the field size. -/
theorem abs_frobeniusTrace_le_two_mul_sqrt_card :
    |(W.frobeniusTrace : ℝ)| ≤ 2 * Real.sqrt (Nat.card F) := by
  have h : (W.frobeniusTrace : ℝ) ^ 2 ≤ 4 * (Nat.card F : ℝ) := by
    exact_mod_cast W.frobeniusTrace_sq_le_four_mul_card
  have hq : (0 : ℝ) ≤ Nat.card F := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hq, show (2 : ℝ) ^ 2 = 4 by norm_num] using h

/-- **The Hasse bound** (Silverman V.1.1): an elliptic curve `E` over a field with `q` elements
satisfies `(#E(𝔽_q) - (q + 1))² ≤ 4q`, that is `|#E(𝔽_q) - (q + 1)| ≤ 2√q`, where the count
includes the point at infinity. `frobeniusTrace_sq_le_four_mul_card` is the same bound for the
trace `a_q`. -/
theorem hasse_bound :
    ((Nat.card W.toAffine.Point : ℤ) - ((Nat.card F : ℤ) + 1)) ^ 2 ≤ 4 * (Nat.card F : ℤ) := by
  rw [sub_sq_comm, ← frobeniusTrace_eq_card_point]
  exact W.frobeniusTrace_sq_le_four_mul_card

omit [Finite F] [W.IsElliptic] in
/-- A Weierstrass curve over a field with `q ≥ 3` elements has fewer than `q²` points, the point
at infinity included: by the Hasse bound the projective model has at most `q + 1 + 2√q` points,
and the nonsingular ones are among them. Over `𝔽₂` the elliptic curve `y² + y = x³ + x` has
`5 > 2²` points. -/
theorem natCard_point_lt_natCard_sq (hq : 3 ≤ Nat.card F) :
    Nat.card W.toAffine.Point < Nat.card F ^ 2 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have hle : Nat.card W.toAffine.Point ≤ W.pointCount := by
    rw [W.pointCount_eq_card_point_add_card_singular]
    exact Nat.le_add_right _ _
  have h := W.frobeniusTrace_sq_le_four_mul_card
  rw [frobeniusTrace_def] at h
  suffices hlt : W.pointCount < Nat.card F ^ 2 from hle.trans_lt hlt
  by_contra hN
  have hN' : (Nat.card F : ℤ) ^ 2 ≤ W.pointCount := by exact_mod_cast not_lt.mp hN
  have hq' : (3 : ℤ) ≤ Nat.card F := by exact_mod_cast hq
  -- `#W - (q + 1) ≥ q ^ 2 - q - 1 ≥ 2 q - 1 > 0`, whose square exceeds `4 q`.
  have hx : 2 * (Nat.card F : ℤ) - 1 ≤ W.pointCount - (Nat.card F + 1) := by
    nlinarith [hN', hq']
  nlinarith [hx, hq']

end WeierstrassCurve

end
