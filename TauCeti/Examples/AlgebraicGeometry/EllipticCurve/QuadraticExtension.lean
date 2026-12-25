/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.QuadraticExtension

/-!
# An elliptic curve whose point group over `𝔽₄` is a `2`-group

The curve `y² + x y = x³ + x² + 1` over `𝔽₂` has the two points `∞` and `(0, 1)`, so its Frobenius
trace is `1`. Over a field with `4` elements it has `2 * (2 + 1 + 1) = 8` points. So its point
groups over `𝔽₂` and `𝔽₄` are both `2`-groups, and the hypothesis `p ≠ 2` of
`WeierstrassCurve.not_isAddPGroup_point_baseChange_of_ne_two` is necessary.

## References

* [M. Lipnowski and J. Tsimerman, *How large is `A_g(F_q)`?*, Duke Math. J. 167 (2018)],
  Lemma 5.19.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Examples.QuadraticExtension

/-- The curve `y² + x y = x³ + x² + 1` over `𝔽₂`. -/
abbrev curve : WeierstrassCurve (ZMod 2) := ⟨1, 1, 0, 0, 1⟩

/-- The discriminant of `y² + x y = x³ + x² + 1` over `𝔽₂` is `1`. -/
instance : curve.IsElliptic :=
  (isElliptic_iff _).2 <| isUnit_iff_ne_zero.2 <| by decide

/-- The curve `y² + x y = x³ + x² + 1` has two points over `𝔽₂`. -/
theorem pointCount_curve : curve.pointCount = 2 := by
  rw [pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun P : ZMod 2 × ZMod 2 ↦ P.2 ^ 2 + P.1 * P.2 = P.1 ^ 3 + P.1 ^ 2 + 1) fun P ↦ by
      rw [equation_iff]; simp), Nat.card_eq_fintype_card]
  decide

/-- The Frobenius trace of `y² + x y = x³ + x² + 1` over `𝔽₂` is `1`. -/
theorem frobeniusTrace_curve : curve.frobeniusTrace = 1 := by
  rw [frobeniusTrace_def, pointCount_curve, Nat.card_zmod]
  norm_num

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- The curve `y² + x y = x³ + x² + 1` has eight points over a quadratic extension of `𝔽₂`. -/
example (h : Module.finrank (ZMod 2) K = 2) : (curve⁄K).pointCount = 8 := by
  have := curve.pointCount_baseChange_of_finrank_eq_two h
  rw [pointCount_curve, frobeniusTrace_curve, Nat.card_zmod] at this
  exact_mod_cast this

/-- The points of `y² + x y = x³ + x² + 1` over a quadratic extension of `𝔽₂` form a
`2`-group. -/
example [DecidableEq K] (h : Module.finrank (ZMod 2) K = 2) :
    IsAddPGroup 2 (curve⁄K).toAffine.Point :=
  (curve.isAddPGroup_point_baseChange_iff_of_card_eq_two (Nat.card_zmod 2) h).2
    (Or.inl frobeniusTrace_curve)

end TauCeti.Examples.QuadraticExtension
