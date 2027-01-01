/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Kerr–Schild radial coordinate

Clearing denominators in the oblate spheroid equation gives a quadratic in the
squared radius. The larger root gives a positive radius precisely off the closed
equatorial disk of radius `|a|`. There both square roots have positive arguments.
-/

public section

noncomputable section

open Real
open scoped ContDiff

namespace TauCeti.Manifold

/-- Kerr–Schild radius at a Cartesian spatial point, extended by zero on the disk. -/
def kerrSchildRadius (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let b := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - a ^ 2
  √((b + √(b ^ 2 + 4 * (a * x 2) ^ 2)) / 2)

variable {a r : ℝ} {x : EuclideanSpace ℝ (Fin 3)}

/-- The positive locus is the complement of the Kerr disk, including for zero spin. -/
theorem kerrSchildRadius_pos_iff :
    0 < kerrSchildRadius a x ↔ x 2 ≠ 0 ∨ a ^ 2 < x 0 ^ 2 + x 1 ^ 2 := by
  unfold kerrSchildRadius
  dsimp only
  rw [Real.sqrt_pos, div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
    ← neg_lt_iff_pos_add', ← not_le, Real.sqrt_le_iff, neg_sq]
  by_cases hz : x 2 = 0
  · simp [hz]
  refine iff_of_true ?_ (.inl hz)
  by_cases ha : a = 0
  · intro h
    have hle := h.1
    rw [ha, zero_pow (by decide : 2 ≠ 0)] at hle
    linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_pos_of_ne_zero hz]
  · have h : 0 < (a * x 2) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha hz)
    exact fun h' ↦ (not_lt_of_ge h'.2) (lt_add_of_pos_right _ (mul_pos (by norm_num) h))

/-- Among positive radii the oblate spheroid equation characterizes the radius uniquely. -/
theorem kerrSchildRadius_eq_iff (hr : 0 < r) :
    kerrSchildRadius a x = r ↔
      (x 0 ^ 2 + x 1 ^ 2) / (r ^ 2 + a ^ 2) + x 2 ^ 2 / r ^ 2 = 1 := by
  let b := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - a ^ 2
  let d := b ^ 2 + 4 * (a * x 2) ^ 2
  have hd : (√d) ^ 2 = d := Real.sq_sqrt (by unfold d; positivity)
  change √((b + √d) / 2) = r ↔ _
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hr]
  field_simp
  constructor
  · intro h
    have hs : √d = 2 * r ^ 2 - b := by linarith
    rw [hs] at hd
    unfold d b at hd
    linarith
  · intro h
    have he : r ^ 2 * (r ^ 2 - b) = (a * x 2) ^ 2 := by unfold b; linarith
    have hle : 0 ≤ r ^ 2 - b :=
      nonneg_of_mul_nonneg_right (he.symm ▸ sq_nonneg _) (by positivity)
    have hs : √d = 2 * r ^ 2 - b := by
      rw [Real.sqrt_eq_iff_eq_sq (by unfold d; positivity) (by linarith [sq_nonneg r])]
      unfold d
      linarith
    linarith

/-- The radius is smooth away from the closed equatorial disk. -/
theorem contDiffOn_kerrSchildRadius (a : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (kerrSchildRadius a) {x | x 2 ≠ 0 ∨ a ^ 2 < x 0 ^ 2 + x 1 ^ 2} := by
  let b := fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - a ^ 2
  let d := fun x ↦ b x ^ 2 + 4 * (a * x 2) ^ 2
  have hp (x) (hx : x 2 ≠ 0 ∨ a ^ 2 < x 0 ^ 2 + x 1 ^ 2) :
      0 < (b x + √(d x)) / 2 :=
    Real.sqrt_pos.mp (kerrSchildRadius_pos_iff.mpr hx)
  have hb : ContDiff ℝ n b := by unfold b; fun_prop
  have hd : ContDiff ℝ n d := by unfold d; fun_prop
  apply ContDiffOn.sqrt _ (fun x hx ↦ (hp x hx).ne')
  apply ContDiffOn.div_const
  apply hb.contDiffOn.add
  apply hd.contDiffOn.sqrt
  intro x hx he
  have h := hp x hx
  rw [he, Real.sqrt_zero] at h
  unfold d at he
  nlinarith [sq_nonneg (a * x 2)]

end TauCeti.Manifold
