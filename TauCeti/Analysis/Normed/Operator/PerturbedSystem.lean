/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Normed.Ring.StableSequence

/-!
# Forward error in perturbed linear systems

Let `A` be invertible and suppose that `A x = b` and `(A + ΔA) x' = b + Δb`. When
`‖A⁻¹‖ ‖ΔA‖ < 1`, the perturbations of the operator and right-hand side bound the distance
between the two solutions.
In relative terms, the amplification factor is the condition number of `A` divided by
`1 - ‖A⁻¹‖ ‖ΔA‖`. Both estimates apply to bounded operators on a normed space.

## References

* J. Demmel, *Math 221, Lecture 3* (2024), perturbation of linear systems.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, §1.13.2.
-/

public section

namespace ContinuousLinearMap

open TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (A : E →L[𝕜] E) {ΔA : E →L[𝕜] E} {x x' b Δb : E}

/-- Absolute forward error when the operator and right-hand side of a linear system both vary. -/
theorem norm_sub_le_of_perturbed_system (hA : IsUnit A) (h : ‖Ring.inverse A‖ * ‖ΔA‖ < 1)
    (hx : A x = b) (hx' : (A + ΔA) x' = b + Δb) :
    ‖x' - x‖ ≤ ‖Ring.inverse A‖ / (1 - ‖Ring.inverse A‖ * ‖ΔA‖) * (‖Δb‖ + ‖ΔA‖ * ‖x‖) := by
  have hres : A (x' - x) = Δb - ΔA x' := by
    rw [map_sub, hx, sub_eq_sub_iff_add_eq_add]
    simpa only [add_apply, add_comm b Δb] using hx'
  have herr := (Ring.inverse A).le_opNorm (A (x' - x))
  rw [ringInverse_apply_apply hA, hres] at herr
  have hest : ‖x' - x‖ ≤ ‖Ring.inverse A‖ * (‖Δb‖ + ‖ΔA‖ * (‖x‖ + ‖x' - x‖)) := calc
    ‖x' - x‖ ≤ ‖Ring.inverse A‖ * (‖Δb‖ + ‖ΔA x'‖) :=
      herr.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
    _ ≤ _ := by
      grw [ΔA.le_opNorm x', norm_le_norm_add_norm_sub' x' x]
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr h)]
  linarith only [hest]

/-- Relative forward error bounded by the condition number and the relative perturbations of
the operator and right-hand side. Division is totalized, so the left side is zero at `x = 0`. -/
theorem norm_sub_div_norm_le_of_perturbed_system (hA : IsUnit A) (h : ‖Ring.inverse A‖ * ‖ΔA‖ < 1)
    (hx : A x = b) (hx' : (A + ΔA) x' = b + Δb) :
    ‖x' - x‖ / ‖x‖ ≤ conditionNumber A / (1 - conditionNumber A * (‖ΔA‖ / ‖A‖)) *
      (‖ΔA‖ / ‖A‖ + ‖Δb‖ / ‖b‖) := by
  have hscale : conditionNumber A * (‖ΔA‖ / ‖A‖) = ‖Ring.inverse A‖ * ‖ΔA‖ := by
    by_cases h0 : A = 0
    · simp [h0, conditionNumber_def]
    · rw [conditionNumber_def]
      field_simp
  rw [hscale]
  have hden := sub_pos.mpr h
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero, div_zero]
    exact mul_nonneg (div_nonneg (conditionNumber_nonneg _) hden.le) (by positivity)
  have hb : b ≠ 0 := by
    intro hb
    apply hx0
    simpa [hx, hb] using (ringInverse_apply_apply hA x).symm
  have hAn : A ≠ 0 := by
    rintro rfl
    exact hb (by simpa using hx.symm)
  have hdb : ‖Δb‖ ≤ (‖Δb‖ / ‖b‖) * (‖A‖ * ‖x‖) := calc
    ‖Δb‖ = (‖Δb‖ / ‖b‖) * ‖b‖ := (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hb)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hx ▸ A.le_opNorm x) (by positivity)
  apply (div_le_iff₀ (norm_pos_iff.mpr hx0)).mpr
  refine (A.norm_sub_le_of_perturbed_system hA h hx hx').trans ?_
  calc
    _ ≤ ‖Ring.inverse A‖ / (1 - ‖Ring.inverse A‖ * ‖ΔA‖) *
        ((‖Δb‖ / ‖b‖) * (‖A‖ * ‖x‖) + ‖ΔA‖ * ‖x‖) := by gcongr
    _ = _ := by
      rw [conditionNumber_def]
      field_simp
      ring

end ContinuousLinearMap
