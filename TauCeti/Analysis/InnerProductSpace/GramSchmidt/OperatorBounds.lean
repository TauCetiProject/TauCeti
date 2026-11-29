/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Operator norm bounds for Gram–Schmidt residuals

The norm of an unnormalized Gram–Schmidt residual is the minimum distance from the
current vector to the span of the earlier vectors. Transporting candidates for this
minimum by a bounded linear map gives an upper bound, and applying the same bound
in reverse gives a lower bound for a continuous linear equivalence. In particular,
the image of an orthonormal frame has residual norms between the reciprocal norm
of the inverse and the norm of the operator.

The orthonormal-frame application is the estimate used in `New.norm_orthoFrame_mem_Icc`
in `grh/src/New/Spanning/Bessel/Basic.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open Set Submodule

namespace InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The Gram–Schmidt residual has the least distance from the current vector to the span of
all earlier vectors, even for linearly dependent families. -/
theorem isLeast_norm_gramSchmidt (v : ι → E) (i : ι) :
    IsLeast (range fun w : span 𝕜 (v '' Iio i) ↦ ‖v i - w‖) ‖gramSchmidt 𝕜 v i‖ := by
  let S := span 𝕜 (v '' Iio i)
  have hx : v i - gramSchmidt 𝕜 v i ∈ S := by
    dsimp only [S]
    rw [← span_gramSchmidt_Iio, gramSchmidt_def, sub_sub_cancel]
    exact Submodule.sum_mem _ fun j hj ↦
      (span_mono (singleton_subset_iff.mpr (mem_image_of_mem _ (Finset.mem_Iio.mp hj))))
        ((𝕜 ∙ gramSchmidt 𝕜 v j).starProjection_apply_mem (v i))
  have ho : gramSchmidt 𝕜 v i ∈ Sᗮ := by
    have hs : (𝕜 ∙ gramSchmidt 𝕜 v i) ⟂ S := by
      dsimp only [S]
      rw [isOrtho_span]
      intro x hx y hy
      obtain rfl := mem_singleton_iff.mp hx
      obtain ⟨j, hj, rfl⟩ := hy
      exact gramSchmidt_inv_triangular 𝕜 v hj
    exact isOrtho_iff_le.mp hs (mem_span_singleton_self _)
  refine ⟨⟨⟨_, hx⟩, by simp⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  -- The difference from any candidate is the residual plus a vector in the earlier span.
  have hw := sub_mem hx w.property
  have hsum : gramSchmidt 𝕜 v i + (v i - gramSchmidt 𝕜 v i - w) = v i - w := by abel
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (gramSchmidt 𝕜 v i) (v i - gramSchmidt 𝕜 v i - w) ((S.mem_orthogonal' _).mp ho _ hw)
  rw [hsum] at hp
  nlinarith only [hp, sq_nonneg ‖v i - gramSchmidt 𝕜 v i - w‖,
    norm_nonneg (v i - w), norm_nonneg (gramSchmidt 𝕜 v i)]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A bounded linear map increases each Gram–Schmidt residual norm by at most its operator norm.
The map need not be injective and the family need not be independent. -/
theorem norm_gramSchmidt_comp_le (A : E →L[𝕜] F) (v : ι → E) (i : ι) :
    ‖gramSchmidt 𝕜 (A ∘ v) i‖ ≤ ‖A‖ * ‖gramSchmidt 𝕜 v i‖ := by
  obtain ⟨w, hw⟩ := (isLeast_norm_gramSchmidt (𝕜 := 𝕜) v i).1
  have hw' : A w ∈ span 𝕜 ((A ∘ v) '' Iio i) := by
    have hmap := Submodule.mem_map_of_mem (f := A.toLinearMap) w.property
    simpa only [Set.image_comp, Submodule.map_span, ContinuousLinearMap.coe_coe] using hmap
  calc
    _ ≤ ‖A (v i) - A w‖ := (isLeast_norm_gramSchmidt (𝕜 := 𝕜) (A ∘ v) i).2
      ⟨⟨_, hw'⟩, rfl⟩
    _ ≤ ‖A‖ * ‖v i - w‖ := by rw [← map_sub]; exact A.le_opNorm _
    _ = _ := congrArg (‖A‖ * ·) hw

/-- The residuals of the image of an orthonormal frame under a continuous linear equivalence
are bounded below by the reciprocal norm of the inverse and above by the forward norm. -/
theorem _root_.Orthonormal.norm_gramSchmidt_comp_mem_Icc {v : ι → E} (hv : Orthonormal 𝕜 v)
    (A : E ≃L[𝕜] F) (i : ι) :
    ‖gramSchmidt 𝕜 (A ∘ v) i‖ ∈
      Icc ‖(A.symm : F →L[𝕜] E)‖⁻¹ ‖(A : E →L[𝕜] F)‖ := by
  have hnorm : ‖gramSchmidt 𝕜 v i‖ = 1 := by
    rw [gramSchmidt_of_orthogonal 𝕜 hv.2, hv.norm_eq_one i]
  have hcomp : A.symm ∘ (A ∘ v) = v := by ext j; simp
  have hback := norm_gramSchmidt_comp_le (A.symm : F →L[𝕜] E) (A ∘ v) i
  simp only [ContinuousLinearEquiv.coe_coe, hcomp, hnorm] at hback
  have hpos : 0 < ‖(A.symm : F →L[𝕜] E)‖ :=
    pos_of_mul_pos_left (zero_lt_one.trans_le hback) (norm_nonneg _)
  refine ⟨(inv_le_iff_one_le_mul₀ hpos).2 ?_, ?_⟩
  · simpa only [mul_comm] using hback
  · simpa only [ContinuousLinearEquiv.coe_coe, hnorm, mul_one] using
      norm_gramSchmidt_comp_le (A : E →L[𝕜] F) v i

end InnerProductSpace
