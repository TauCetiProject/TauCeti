/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Norm estimates for commutators and compressions

For contractions `d` and `u` in a nonunital seminormed ring, the commutators with a product
`d * u * d` are controlled by those with its factors (`TauCeti.norm_commutator_mul_mul_le`).
The estimates `TauCeti.norm_mul_mul_mul_le_norm_commutator_add`
and `TauCeti.norm_mul_self_sub_mul_mul_mul_le` bound the two
parts of `d * d * x`. The estimate `TauCeti.norm_commutator_sub_le` controls a difference.
-/

public section

namespace TauCeti

variable {A : Type*} [NonUnitalSeminormedRing A] {d u x : A}

/-- Bound a compressed product by the commutator error and the inner product term. -/
theorem norm_mul_mul_mul_le_norm_commutator_add (hd : ‖d‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ‖d * u * d * x‖ ≤ ‖d * x - x * d‖ + ‖d * (u * x)‖ := by
  have h : d * u * d * x = d * u * (d * x - x * d) + d * (u * x) * d := by
    simp only [mul_sub, mul_assoc]
    abel
  have hdu : ‖d * u‖ ≤ 1 := (TauCeti.norm_mul_le_of_norm_le_one_left hd u).trans hu
  rw [h]
  exact (norm_add_le _ _).trans <| add_le_add
    (TauCeti.norm_mul_le_of_norm_le_one_left hdu _)
    (TauCeti.norm_mul_le_of_norm_le_one_right hd _)

/-- Bound the complementary part of a compressed product. -/
theorem norm_mul_self_sub_mul_mul_mul_le (hd : ‖d‖ ≤ 1) (hdu : ‖d - d * u‖ ≤ 1) :
    ‖(d * d - d * u * d) * x‖ ≤ ‖d * x - x * d‖ + ‖x - u * x‖ := by
  have h : (d * d - d * u * d) * x =
      (d - d * u) * (d * x - x * d) + d * (x - u * x) * d := by
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  rw [h]
  exact (norm_add_le _ _).trans <| add_le_add
    (TauCeti.norm_mul_le_of_norm_le_one_left hdu _)
    (TauCeti.norm_mul_mul_le_of_norm_le_one hd hd _)

/-- A bound on the commutator with a product of the form `d * u * d`. -/
theorem norm_commutator_mul_mul_le (hd : ‖d‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ‖d * u * d * x - x * (d * u * d)‖ ≤ 2 * ‖d * x - x * d‖ + ‖u * x - x * u‖ := by
  have h : d * u * d * x - x * (d * u * d) = d * u * (d * x - x * d) +
      d * (u * x - x * u) * d + (d * x - x * d) * (u * d) := by
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  have hdu : ‖d * u‖ ≤ 1 := (TauCeti.norm_mul_le_of_norm_le_one_left hd u).trans hu
  have hud : ‖u * d‖ ≤ 1 := (TauCeti.norm_mul_le_of_norm_le_one_left hu d).trans hd
  have h₁ : ‖d * u * (d * x - x * d)‖ ≤ ‖d * x - x * d‖ :=
    TauCeti.norm_mul_le_of_norm_le_one_left hdu _
  have h₂ : ‖d * (u * x - x * u) * d‖ ≤ ‖u * x - x * u‖ :=
    TauCeti.norm_mul_mul_le_of_norm_le_one hd hd _
  have h₃ : ‖(d * x - x * d) * (u * d)‖ ≤ ‖d * x - x * d‖ :=
    TauCeti.norm_mul_le_of_norm_le_one_right hud _
  rw [h, two_mul]
  refine norm_add₃_le.trans ?_
  linarith

/-- The triangle inequality for the commutator of a difference. -/
theorem norm_commutator_sub_le (a b x : A) :
    ‖(a - b) * x - x * (a - b)‖ ≤ ‖a * x - x * a‖ + ‖b * x - x * b‖ := by
  rw [show (a - b) * x - x * (a - b) = (a * x - x * a) - (b * x - x * b) by
    rw [sub_mul, mul_sub]; abel]
  exact norm_sub_le _ _

end TauCeti
