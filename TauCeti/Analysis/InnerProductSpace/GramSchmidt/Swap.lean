/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular

/-!
# Gram–Schmidt residuals under the exchange of two adjacent vectors

Let `c` be an ordered family in an inner product space, with unnormalized Gram–Schmidt residuals
`c*ᵢ = gramSchmidt 𝕜 c i`, and let `j ⋖ k` be two adjacent indices. Exchanging `cⱼ` and `cₖ`
changes no residual except those at `j` and `k`. The new residual at `j` is `c*ₖ` plus the
projection of `cₖ` onto the line of `c*ⱼ`, the new residual at `k` is at most as long as `c*ⱼ`, and
the product of the lengths of the residuals at `j` and `k` is unchanged. No linear independence is
assumed.

## Main results

* `InnerProductSpace.gramSchmidt_comp_swap_of_ne`: the residuals at the other indices.
* `InnerProductSpace.gramSchmidt_comp_swap_left_eq_add_starProjection`: the new residual at `j`.
* `InnerProductSpace.norm_gramSchmidt_comp_swap_right_le`: the bound `‖c*ⱼ‖` for the new residual
  at `k`.
* `InnerProductSpace.norm_gramSchmidt_comp_swap_mul`: the product of the two lengths is invariant.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, Lemma 16.13, pp. 481–482.
* A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534: (1.22), p. 520.

The proofs at the indices other than `k` are adapted from B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), `POLY/FactorizationAlgorithms/LLLExistence.lean`.
-/

public section

open Submodule

namespace InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [LinearOrder ι] [LocallyFiniteOrderBot ι] {j k : ι}

omit [LocallyFiniteOrderBot ι] in
/-- The exchange of `j ⋖ k` permutes the indices below `i`, for every `i ≠ k`. -/
private theorem image_comp_swap_Iio {α : Type*} (c : ι → α) (hjk : j ⋖ k) {i : ι} (hik : i ≠ k) :
    (c ∘ Equiv.swap j k) '' Set.Iio i = c '' Set.Iio i := by
  rw [Set.image_comp, (Equiv.swap_bijOn_self ?_).image_eq]
  exact ⟨fun hji ↦ (hjk.ge_of_gt hji).lt_of_ne hik.symm, hjk.lt.trans⟩

/-- Exchanging two adjacent vectors of a family changes no other Gram–Schmidt residual. -/
theorem gramSchmidt_comp_swap_of_ne (c : ι → E) (hjk : j ⋖ k) {i : ι} (hij : i ≠ j)
    (hik : i ≠ k) : gramSchmidt 𝕜 (c ∘ Equiv.swap j k) i = gramSchmidt 𝕜 c i :=
  gramSchmidt_apply_eq_of_span_Iio_eq_of_sub_mem (by rw [image_comp_swap_Iio c hjk hik])
    (by simp [Equiv.swap_apply_of_ne_of_ne hij hik])

/-- After the exchange of the adjacent vectors `c j` and `c k`, the Gram–Schmidt residual at `j` is
the old residual at `k` plus the projection of `c k` onto the line of the old residual at `j`. -/
theorem gramSchmidt_comp_swap_left_eq_add_starProjection (c : ι → E) (hjk : j ⋖ k) :
    gramSchmidt 𝕜 (c ∘ Equiv.swap j k) j =
      gramSchmidt 𝕜 c k + (𝕜 ∙ gramSchmidt 𝕜 c j).starProjection (c k) := by
  have hIio : Finset.Iio k = insert j (Finset.Iio j) := by
    ext l
    simp [hjk.lt_iff_le_left, le_iff_eq_or_lt]
  refine (eq_gramSchmidt_iff.mpr ?_).symm
  rw [image_comp_swap_Iio c hjk hjk.lt.ne, Function.comp_apply, Equiv.swap_apply_left]
  constructor
  · rw [gramSchmidt_def 𝕜 c k, hIio, Finset.sum_insert (by simp), ← sub_sub, sub_right_comm,
      sub_sub_sub_cancel_left, add_sub_cancel_left, ← span_gramSchmidt_Iio]
    exact sum_mem fun l hl ↦ span_mono (Set.singleton_subset_iff.mpr
      (Set.mem_image_of_mem _ (Finset.mem_Iio.mp hl))) (starProjection_apply_mem _ _)
  · refine add_mem (orthogonal_le (span_mono (Set.image_mono (Set.Iio_subset_Iio hjk.lt.le)))
      (gramSchmidt_mem_orthogonal_span_Iio c k)) ?_
    exact (span_singleton_le_iff_mem _ _).mpr (gramSchmidt_mem_orthogonal_span_Iio c j)
      (starProjection_apply_mem _ _)

/-- After the exchange of the adjacent vectors `c j` and `c k`, the Gram–Schmidt residual at `k` is
the component of the old residual at `j` orthogonal to the new residual at `j`. -/
private theorem gramSchmidt_comp_swap_right (c : ι → E) (hjk : j ⋖ k) :
    gramSchmidt 𝕜 c j = gramSchmidt 𝕜 (c ∘ Equiv.swap j k) k +
      (𝕜 ∙ gramSchmidt 𝕜 (c ∘ Equiv.swap j k) j).starProjection (c j) := by
  simpa [Function.comp_assoc, ← Equiv.coe_trans] using
    gramSchmidt_comp_swap_left_eq_add_starProjection (𝕜 := 𝕜) (c ∘ Equiv.swap j k) hjk

/-- After the exchange of the vectors `c j` and `c k` with `j ≤ k`, adjacent or not, the
Gram–Schmidt residual at `k` is at most as long as the old residual at `j`. -/
theorem norm_gramSchmidt_comp_swap_right_le (c : ι → E) (hjk : j ≤ k) :
    ‖gramSchmidt 𝕜 (c ∘ Equiv.swap j k) k‖ ≤ ‖gramSchmidt 𝕜 c j‖ := by
  have hsub : c '' Set.Iio j ⊆ (c ∘ Equiv.swap j k) '' Set.Iio k := by
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l, hl.trans_le hjk,
      congrArg c (Equiv.swap_apply_of_ne_of_ne hl.ne (hl.trans_le hjk).ne)⟩
  simpa using norm_gramSchmidt_le_norm_sub (𝕜 := 𝕜) (f := c ∘ Equiv.swap j k) (i := k)
    (span_mono hsub (sub_gramSchmidt_mem_span_Iio c j))

/-- If `x` is orthogonal to `u`, the squared area spanned by `u` and `x + P w`, with `P` the
projection onto the line of `u`, is `‖u‖ ^ 2 * ‖x‖ ^ 2`. -/
private theorem norm_sq_mul_norm_add_starProjection_sq {u x : E} (hux : inner 𝕜 u x = 0) (w : E) :
    ‖u‖ ^ 2 * ‖x + (𝕜 ∙ u).starProjection w‖ ^ 2 -
      ‖inner 𝕜 u (x + (𝕜 ∙ u).starProjection w)‖ ^ 2 = ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
  have hxu : inner 𝕜 x u = 0 := inner_eq_zero_symm.mp hux
  rw [starProjection_singleton]
  generalize inner 𝕜 u w / ((‖u‖ ^ 2 : ℝ) : 𝕜) = a
  rw [norm_add_sq (𝕜 := 𝕜), inner_add_right, inner_smul_right, inner_smul_right, hxu, hux,
    zero_add, norm_smul, norm_mul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_norm, mul_zero, map_zero]
  ring

/-- The exchange of two adjacent vectors of a family preserves the product of the lengths of the
Gram–Schmidt residuals at the two indices. -/
theorem norm_gramSchmidt_comp_swap_mul (c : ι → E) (hjk : j ⋖ k) :
    ‖gramSchmidt 𝕜 (c ∘ Equiv.swap j k) j‖ * ‖gramSchmidt 𝕜 (c ∘ Equiv.swap j k) k‖ =
      ‖gramSchmidt 𝕜 c j‖ * ‖gramSchmidt 𝕜 c k‖ := by
  -- Both squares are the squared area spanned by the old and the new residual at `j`.
  have hold := norm_sq_mul_norm_add_starProjection_sq
    (gramSchmidt_orthogonal 𝕜 c hjk.lt.ne) (c k)
  have hnew := norm_sq_mul_norm_add_starProjection_sq
    (gramSchmidt_orthogonal 𝕜 (c ∘ Equiv.swap j k) hjk.lt.ne) (c j)
  rw [← gramSchmidt_comp_swap_left_eq_add_starProjection c hjk] at hold
  rw [← gramSchmidt_comp_swap_right c hjk] at hnew
  rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, ← hold, ← hnew,
    norm_inner_symm, mul_comm (‖gramSchmidt 𝕜 c j‖ ^ 2)]

end InnerProductSpace
