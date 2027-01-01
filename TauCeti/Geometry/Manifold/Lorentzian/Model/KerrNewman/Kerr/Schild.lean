/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import TauCeti.Analysis.SpecialFunctions.Spheroidal.OblateRadius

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
  √(oblateRadiusSq a x)

variable {a r : ℝ} {x : EuclideanSpace ℝ (Fin 3)}

/-- The radius is the square root of the oblate squared polar semiaxis. -/
theorem kerrSchildRadius_def : kerrSchildRadius a x = √(oblateRadiusSq a x) := (rfl)

/-- The extended radial coordinate is nonnegative everywhere. -/
theorem kerrSchildRadius_nonneg : 0 ≤ kerrSchildRadius a x := Real.sqrt_nonneg _

/-- The positive locus is the complement of the Kerr disk, including for zero spin. -/
theorem kerrSchildRadius_pos_iff :
    0 < kerrSchildRadius a x ↔ x 2 ≠ 0 ∨ a ^ 2 < x 0 ^ 2 + x 1 ^ 2 := by
  rw [kerrSchildRadius_def, Real.sqrt_pos, oblateRadiusSq_pos_iff]

/-- The radius vanishes exactly on the closed equatorial disk. -/
theorem kerrSchildRadius_eq_zero_iff :
    kerrSchildRadius a x = 0 ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ a ^ 2 := by
  have h : kerrSchildRadius a x = 0 ↔ kerrSchildRadius a x ≤ 0 :=
    ⟨le_of_eq, fun he ↦ le_antisymm he kerrSchildRadius_nonneg⟩
  rw [h, ← not_lt, kerrSchildRadius_pos_iff]
  simp

/-- At zero spin the radial coordinate reduces to the Euclidean norm. -/
@[simp] theorem kerrSchildRadius_zero_left (x : EuclideanSpace ℝ (Fin 3)) :
    kerrSchildRadius 0 x = ‖x‖ := by
  have h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [kerrSchildRadius_def, oblateRadiusSq_def]
  simp only [h, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_mul, mul_zero, add_zero,
    Real.sqrt_sq (sq_nonneg ‖x‖), add_self_div_two, Real.sqrt_sq (norm_nonneg x)]

/-- Among positive radii the oblate spheroid equation characterizes the radius uniquely. -/
theorem kerrSchildRadius_eq_iff (hr : 0 < r) :
    kerrSchildRadius a x = r ↔
      (x 0 ^ 2 + x 1 ^ 2) / (r ^ 2 + a ^ 2) + x 2 ^ 2 / r ^ 2 = 1 := by
  rw [kerrSchildRadius_def, Real.sqrt_eq_iff_mul_self_eq_of_pos hr, ← sq]
  constructor
  · intro h
    have he := oblateRadiusSq_mul_sub (a := a) (x := x)
    rw [← h] at he
    field_simp
    linarith
  · rw [oblateRadiusSq_def]
    dsimp only
    set b := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - a ^ 2
    set d := b ^ 2 + 4 * (a * x 2) ^ 2
    intro h
    field_simp at h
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
      0 < (b x + √(d x)) / 2 := by
    have h := oblateRadiusSq_pos_iff.mpr hx
    rw [oblateRadiusSq_def] at h
    exact h
  have hb : ContDiff ℝ n b := by unfold b; fun_prop
  have hd : ContDiff ℝ n d := by unfold d; fun_prop
  unfold kerrSchildRadius
  simp only [oblateRadiusSq_def]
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
