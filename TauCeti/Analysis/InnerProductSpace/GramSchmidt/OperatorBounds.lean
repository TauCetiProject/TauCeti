/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular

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

open InnerProductSpace Set Submodule

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [LinearOrder ι] [LocallyFiniteOrderBot ι]

namespace TauCeti.InnerProductSpace

/-- The Gram–Schmidt residual has the least distance from the current vector to the span of
all earlier vectors, even for linearly dependent families. -/
theorem isLeast_norm_gramSchmidt (v : ι → E) (i : ι) :
    IsLeast (range fun w : span 𝕜 (v '' Iio i) ↦ ‖v i - w‖) ‖gramSchmidt 𝕜 v i‖ := by
  let S := span 𝕜 (v '' Iio i)
  have hx : v i - gramSchmidt 𝕜 v i ∈ S := sub_gramSchmidt_mem_span_Iio v i
  have ho : gramSchmidt 𝕜 v i ∈ Sᗮ := gramSchmidt_mem_orthogonal_span_Iio v i
  have hmin : ‖gramSchmidt 𝕜 v i‖ = ⨅ w : S, ‖v i - w‖ := by
    simpa only [sub_sub_cancel] using
      (S.norm_eq_iInf_iff_inner_eq_zero (u := v i) hx).2 (by
        rw [sub_sub_cancel]
        exact (S.mem_orthogonal' _).mp ho)
  refine ⟨⟨⟨_, hx⟩, by simp only [sub_sub_cancel]⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  rw [hmin]
  exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg (v i - y)⟩ w

end TauCeti.InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A bounded linear map increases each Gram–Schmidt residual norm by at most its operator norm.
The map need not be injective and the family need not be independent. -/
theorem ContinuousLinearMap.norm_gramSchmidt_comp_le (A : E →L[𝕜] F) (v : ι → E) (i : ι) :
    ‖gramSchmidt 𝕜 (A ∘ v) i‖ ≤ ‖A‖ * ‖gramSchmidt 𝕜 v i‖ := by
  obtain ⟨w, hw⟩ := (TauCeti.InnerProductSpace.isLeast_norm_gramSchmidt (𝕜 := 𝕜) v i).1
  have hw' : A w ∈ span 𝕜 ((A ∘ v) '' Iio i) := by
    simpa only [Set.image_comp, ContinuousLinearMap.coe_coe] using
      Submodule.apply_mem_span_image_of_mem_span A.toLinearMap w.property
  calc
    _ ≤ ‖A (v i) - A w‖ :=
      (TauCeti.InnerProductSpace.isLeast_norm_gramSchmidt (𝕜 := 𝕜) (A ∘ v) i).2 ⟨⟨_, hw'⟩, rfl⟩
    _ ≤ ‖A‖ * ‖v i - w‖ := by rw [← map_sub]; exact A.le_opNorm _
    _ = _ := congrArg (‖A‖ * ·) hw

/-- The residuals of the image of an orthonormal frame under a continuous linear equivalence
are bounded below by the reciprocal norm of the inverse and above by the forward norm. -/
theorem Orthonormal.norm_gramSchmidt_comp_mem_Icc {v : ι → E} (hv : Orthonormal 𝕜 v)
    (A : E ≃L[𝕜] F) (i : ι) :
    ‖gramSchmidt 𝕜 (A ∘ v) i‖ ∈
      Icc ‖(A.symm : F →L[𝕜] E)‖⁻¹ ‖(A : E →L[𝕜] F)‖ := by
  have hnorm : ‖gramSchmidt 𝕜 v i‖ = 1 := by
    rw [gramSchmidt_of_orthogonal 𝕜 hv.2, hv.norm_eq_one i]
  have hcomp : A.symm ∘ (A ∘ v) = v := by ext j; simp
  have hback := (A.symm : F →L[𝕜] E).norm_gramSchmidt_comp_le (A ∘ v) i
  simp only [ContinuousLinearEquiv.coe_coe, hcomp, hnorm] at hback
  have hpos : 0 < ‖(A.symm : F →L[𝕜] E)‖ :=
    pos_of_mul_pos_left (zero_lt_one.trans_le hback) (norm_nonneg _)
  refine ⟨(inv_le_iff_one_le_mul₀ hpos).2 ?_, ?_⟩
  · simpa only [mul_comm] using hback
  · simpa only [ContinuousLinearEquiv.coe_coe, hnorm, mul_one] using
      (A : E →L[𝕜] F).norm_gramSchmidt_comp_le v i
