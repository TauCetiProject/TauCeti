/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Unit normals of a line in a plane

In a real inner product space of dimension two, the orthogonal complement `(ℝ ∙ v)ᗮ` of a nonzero
vector `v` is a line. If `w` is a unit vector orthogonal to `v`, the unit vectors of this line are
exactly `w` and `-w` (`TauCeti.orthogonal_span_singleton_inter_sphere_eq_pair`).
-/

public section

open Module Set Metric
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space of dimension two, the unit vectors orthogonal to a nonzero
vector `v` are `w` and `-w`, for any unit vector `w` orthogonal to `v`. -/
theorem orthogonal_span_singleton_inter_sphere_eq_pair [Fact (finrank ℝ E = 2)] {v w : E}
    (hv : v ≠ 0) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℝ = 0) :
    ((ℝ ∙ v)ᗮ ∩ sphere (0 : E) 1 : Set E) = {w, -w} := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ one_ne_zero)
  ext u
  rw [mem_inter_iff, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
    mem_sphere_zero_iff_norm, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hvu, hu⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
      (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hv hw0 hvu hvw)
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs] at hu
    rcases (abs_eq zero_le_one).1 hu with rfl | rfl
    · exact .inl (one_smul ℝ w)
    · exact .inr (neg_one_smul ℝ w)
  · rintro (rfl | rfl)
    · exact ⟨hvw, hw⟩
    · exact ⟨by rw [inner_neg_right, hvw, neg_zero], by rw [norm_neg, hw]⟩

end TauCeti
