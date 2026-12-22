/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.X3SubXAddOne.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Algebra.Field.ZMod

/-!
# Point counts of `y² = x³ - x + 1` modulo small primes

At a prime `p` where the reduction of `y² = x³ - x + 1` is elliptic, its points over `ZMod p` are
the affine solutions and the point at infinity. This file records that count as a finite
cardinality the Lean kernel can evaluate, and evaluates it at `3`, `5` and `7`. The counts are
used for the rational torsion of the curve and for its Frobenius angles.

## Main results

* `TauCeti.WorkedExamples.card_point_curveX3SubXAddOne_zmod`: at a prime of good reduction, the
  point count is the number of affine solutions plus one.
* `TauCeti.WorkedExamples.card_point_curveX3SubXAddOne_zmod_three`,
  `TauCeti.WorkedExamples.card_point_curveX3SubXAddOne_zmod_five` and
  `TauCeti.WorkedExamples.card_point_curveX3SubXAddOne_zmod_seven`: the reductions modulo `3`,
  `5` and `7` have `7`, `8` and `12` points.
-/

public section

open WeierstrassCurve

namespace TauCeti.WorkedExamples

private instance prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private instance prime_seven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private instance elliptic_zmod_three :
    (curveX3SubXAddOne.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]
  decide

private instance elliptic_zmod_five :
    (curveX3SubXAddOne.map (Int.castRingHom (ZMod 5))).IsElliptic := by
  rw [isElliptic_iff]
  decide

private instance elliptic_zmod_seven :
    (curveX3SubXAddOne.map (Int.castRingHom (ZMod 7))).IsElliptic := by
  rw [isElliptic_iff]
  decide

/-- At a prime `p` where the reduction of `y² = x³ - x + 1` is elliptic, its points over `ZMod p`
are the affine solutions of `y² = x³ - x + 1` and the point at infinity: a finite count that the
kernel can evaluate for an explicit `p`. -/
theorem card_point_curveX3SubXAddOne_zmod (p : ℕ) [Fact p.Prime]
    [(curveX3SubXAddOne.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (curveX3SubXAddOne.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1 + 1} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦ xy.2 ^ 2 = xy.1 ^ 3 - xy.1 + 1)
      fun xy ↦ by rw [← algebraMap_int_eq]; exact equation_curveX3SubXAddOne_iff xy.1 xy.2),
    Nat.card_eq_fintype_card]

/-- The reduction of `y² = x³ - x + 1` modulo `3` has `7` points, including infinity. -/
theorem card_point_curveX3SubXAddOne_zmod_three :
    Nat.card (curveX3SubXAddOne.map (Int.castRingHom (ZMod 3))).toAffine.Point = 7 := by
  rw [card_point_curveX3SubXAddOne_zmod]
  decide

/-- The reduction of `y² = x³ - x + 1` modulo `5` has `8` points, including infinity. -/
theorem card_point_curveX3SubXAddOne_zmod_five :
    Nat.card (curveX3SubXAddOne.map (Int.castRingHom (ZMod 5))).toAffine.Point = 8 := by
  rw [card_point_curveX3SubXAddOne_zmod]
  decide

/-- The reduction of `y² = x³ - x + 1` modulo `7` has `12` points, including infinity. -/
theorem card_point_curveX3SubXAddOne_zmod_seven :
    Nat.card (curveX3SubXAddOne.map (Int.castRingHom (ZMod 7))).toAffine.Point = 12 := by
  rw [card_point_curveX3SubXAddOne_zmod]
  decide

end TauCeti.WorkedExamples
