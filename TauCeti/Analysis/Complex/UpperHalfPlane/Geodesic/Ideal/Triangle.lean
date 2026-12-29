/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.InfDist

/-!
# A sharp ideal triangle bound

For points on the right side of the ideal triangle with vertices `-1, 1, ∞`, the
distance to the nearer of the other two sides is at most `arsinh 1`. Only the point
at height two attains this bound, giving a lower bound for uniform slimness constants.
-/

public section

open scoped UpperHalfPlane
open Metric Real

namespace UpperHalfPlane

private theorem side_distances (z : ℍ) (hz : z.re = 1) :
    infDist z {w : ℍ | w.re = -1} = arsinh (2 / z.im) ∧
    infDist z {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1} = arsinh (z.im / 2) := by
  have hu := infDist_semicircle z 0 zero_le_one
  simp only [sub_zero, one_pow, mul_one] at hu
  rw [infDist_vertical, hu, hz,
    show (1 : ℝ) - -1 = 2 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show 1 ^ 2 + z.im ^ 2 - 1 = z.im ^ 2 by ring, abs_of_nonneg (sq_nonneg _),
    show z.im ^ 2 / (2 * z.im) = z.im / 2 by field_simp]
  exact ⟨rfl, rfl⟩

/-- On the right side of the ideal triangle with vertices `-1, 1, ∞`, at least one
of the other sides lies within distance `arsinh 1`. -/
theorem min_infDist_vertical_infDist_unitSemicircle_le_arsinh_one (z : ℍ) (hz : z.re = 1) :
    min (infDist z {w : ℍ | w.re = -1})
      (infDist z {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1}) ≤ arsinh 1 := by
  obtain ⟨ha, hb⟩ := side_distances z hz
  rw [ha, hb, min_le_iff, arsinh_le_arsinh, arsinh_le_arsinh, div_le_iff₀ z.im_pos,
    div_le_iff₀ (by norm_num), one_mul, one_mul]
  exact le_total _ _

/-- On the right side of the ideal triangle with vertices `-1, 1, ∞`, the distance
to the nearer of the other sides attains its maximum exactly at height two. -/
theorem min_infDist_vertical_infDist_unitSemicircle_eq_arsinh_one_iff (z : ℍ) (hz : z.re = 1) :
    min (infDist z {w : ℍ | w.re = -1})
      (infDist z {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1}) = arsinh 1 ↔ z.im = 2 := by
  obtain ⟨ha, hb⟩ := side_distances z hz
  rw [ha, hb]
  constructor
  · intro h
    obtain ⟨hu, hl⟩ := le_min_iff.mp h.ge
    rw [arsinh_le_arsinh, le_div_iff₀ z.im_pos, one_mul] at hu
    rw [arsinh_le_arsinh, le_div_iff₀ (by norm_num), one_mul] at hl
    exact le_antisymm hu hl
  · intro h
    norm_num [h]

/-- At height two on the right side of the ideal triangle with vertices `-1, 1, ∞`,
the other two sides are equally far away. -/
theorem infDist_vertical_eq_infDist_unitSemicircle_of_im_eq_two (z : ℍ) (hz : z.re = 1)
    (hy : z.im = 2) :
    infDist z {w : ℍ | w.re = -1} = infDist z {w : ℍ | w.re ^ 2 + w.im ^ 2 = 1} := by
  obtain ⟨ha, hb⟩ := side_distances z hz
  rw [ha, hb, hy]

end UpperHalfPlane
