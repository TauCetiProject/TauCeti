/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Join
import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Orthant

/-!
# The area of a triangle in the plane

The triangle with vertices `a`, `b` and `c` in `ℝ²`, written as the convex join
`convexJoin ℝ {a} (segment ℝ b c)`, has Lebesgue measure `|det (b - a, c - a)| / 2`
(`TauCeti.volume_convexJoin_singleton_segment`). The triangle is the image of the standard
triangle `{z ≥ 0, z 0 + z 1 ≤ 1}` under the affine map `z ↦ a + z 0 (b - a) + z 1 (c - a)`
(`TauCeti.convexJoin_singleton_segment_eq_image`), whose linear part has the matrix with columns
`b - a` and `c - a`, and the standard triangle has area `1 / 2`
(`TauCeti.volume_setOf_forall_nonneg_and_sum_mul_le`).
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

/-- **The area of a triangle.** The triangle with vertices `a`, `b` and `c` in `ℝ²` has Lebesgue
measure `|det (b - a, c - a)| / 2`. -/
theorem volume_convexJoin_singleton_segment (a b c : Fin 2 → ℝ) :
    volume (convexJoin ℝ {a} (segment ℝ b c)) =
      ENNReal.ofReal (|(b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)| / 2) := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![b 0 - a 0, c 0 - a 0; b 1 - a 1, c 1 - a 1]
  -- The parametrisation of the triangle is translation by `a` after the linear map of `A`.
  have hA : (fun z : Fin 2 → ℝ ↦ a + z 0 • (b - a) + z 1 • (c - a)) =
      (a +ᵥ ·) ∘ A.mulVecLin := by
    ext z k
    fin_cases k <;> simp [A, dotProduct, Fin.sum_univ_two] <;> ring
  have hvol : volume {z : Fin 2 → ℝ | (∀ k, 0 ≤ z k) ∧ z 0 + z 1 ≤ 1} =
      ENNReal.ofReal (1 / 2) := by
    have h := volume_setOf_forall_nonneg_and_sum_mul_le (fun _ : Fin 2 ↦ one_pos) zero_le_one
    simp only [Fin.sum_univ_two, one_mul] at h
    rw [h]
    norm_num
  rw [convexJoin_singleton_segment_eq_image, hA, image_comp, image_vadd, measure_vadd,
    Measure.addHaar_image_linearMap, hvol, Matrix.det_mulVecLin, Matrix.det_fin_two_of,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

end TauCeti
