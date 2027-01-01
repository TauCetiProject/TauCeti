/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cayley.Smooth
import TauCeti.Algebra.Ring.CayleyChart

/-!
# The relation defining the inverse Cayley chart

Let `J` be a complex structure compatible with a symplectic form `ω` on a finite-dimensional normed
space `V`. The complex structure `J'` with Cayley coordinate `C` at `J` is given by the rational
formula `J (1 + C) (1 - C)⁻¹`. This file proves that it satisfies the relation

`(1 + C) J' = (1 - C) J`,

which has no inverse in it, and which determines `J'` because `1 + C` is invertible. It also gives a
norm criterion for a compatible variation `C` of `J` to be the Cayley coordinate of a compatible
structure.

## Main results

* `TauCeti.SymplecticForm.Compatible.one_add_mul_cayleyEquiv_symm`: the relation for the tame Cayley
  chart.
* `TauCeti.SymplecticForm.Compatible.one_add_mul_compatibleCayleyEquiv_symm`: the relation for the
  compatible Cayley chart.
* `TauCeti.SymplecticForm.mem_compatibleCayleyBall_of_mul_norm_sq_lt`: small compatible variations
  lie in the compatible Cayley ball.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition,
  Section 2.5 (the Cayley chart on compatible complex structures).
-/

public section

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ω : SymplecticForm V}
  {J : AlmostComplexStructure V} {C : V →L[ℝ] V}

/-- A compatible variation of a structure that is small for the metric lies in the compatible Cayley
ball: it suffices that `b ‖C‖² < a`, where `a ‖v‖² ≤ ω(v, J v) ≤ b ‖v‖²`. -/
theorem mem_compatibleCayleyBall_of_mul_norm_sq_lt
    (hC : C.toLinearMap ∈ ω.compatibleTangentSpace J) {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v, a * ‖v‖ ^ 2 ≤ ω v (J v) ∧ ω v (J v) ≤ b * ‖v‖ ^ 2) (hCa : b * ‖C‖ ^ 2 < a) :
    C.toLinearMap ∈ ω.compatibleCayleyBall J := by
  have hC' := mem_compatibleTangentSpace.1 hC
  refine mem_compatibleCayleyBall.2 ⟨mem_cayleyBall.2 ⟨LinearMap.ext fun v ↦ by simpa using hC'.1 v,
    fun v hv ↦ ?_⟩, fun v w ↦
      (mem_compatibleTangentSpace_iff_isSelfAdjoint
        (compatibleTangentSpace_le_tangentSpace hC)).1 hC v w⟩
  calc ω (C v) (J (C v)) ≤ b * ‖C v‖ ^ 2 := (h _).2
    _ ≤ b * (‖C‖ * ‖v‖) ^ 2 := by gcongr; exact C.le_opNorm v
    _ = b * ‖C‖ ^ 2 * ‖v‖ ^ 2 := by ring
    _ < a * ‖v‖ ^ 2 := mul_lt_mul_of_pos_right hCa (pow_pos (norm_pos_iff.2 hv) 2)
    _ ≤ ω v (J v) := (h v).1

variable [FiniteDimensional ℝ V]

/-- **The relation defining the inverse Cayley chart.** If `J'` is the tame structure with Cayley
coordinate `C` at the compatible structure `J`, then `(1 + C) J' = (1 - C) J`, and `1 + C` is
invertible. -/
theorem Compatible.one_add_mul_cayleyEquiv_symm (h : ω.Compatible J)
    (hC : C.toLinearMap ∈ ω.cayleyBall J) :
    IsUnit (1 + C) ∧
      (1 + C) * LinearMap.toContinuousLinearMap
          (h.cayleyEquiv.symm ⟨C.toLinearMap, hC⟩).val.toLinearMap =
        (1 - C) * LinearMap.toContinuousLinearMap J.toLinearMap := by
  have hu : IsUnit (1 + C) := by
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap]
    exact isUnit_one_add_of_mem_cayleyBall hC
  have hanti : C * LinearMap.toContinuousLinearMap J.toLinearMap =
      -(LinearMap.toContinuousLinearMap J.toLinearMap * C) :=
    ContinuousLinearMap.coe_injective (by simpa using (mem_cayleyBall.1 hC).1)
  refine ⟨hu, ?_⟩
  rw [h.cayleyEquiv_symm_apply_toContinuousLinearMap C hC, ← cayleyParam_eq_mul_mul_inverse
    (isUnit_of_mul_self_eq_neg_one J.toContinuousLinearMap_mul_self) hanti,
    one_add_mul_cayleyParam hu]
  simpa [← sub_eq_add_neg] using (one_add_mul_eq_mul_one_sub (η := -C) (by simp [hanti])).symm

/-- **The relation defining the inverse compatible Cayley chart.** If `J'` is the compatible
structure with Cayley coordinate `C` at `J`, then `(1 + C) J' = (1 - C) J`, and `1 + C` is
invertible. -/
theorem Compatible.one_add_mul_compatibleCayleyEquiv_symm (h : ω.Compatible J)
    (hC : C.toLinearMap ∈ ω.compatibleCayleyBall J) :
    IsUnit (1 + C) ∧
      (1 + C) * LinearMap.toContinuousLinearMap
          (h.compatibleCayleyEquiv.symm ⟨C.toLinearMap, hC⟩).val.toLinearMap =
        (1 - C) * LinearMap.toContinuousLinearMap J.toLinearMap := by
  simpa only [Compatible.compatibleCayleyEquiv_symm_apply_toLinearMap,
    Compatible.cayleyEquiv_symm_apply_toLinearMap] using
    h.one_add_mul_cayleyEquiv_symm (compatibleCayleyBall_subset_cayleyBall hC)

end TauCeti.SymplecticForm
