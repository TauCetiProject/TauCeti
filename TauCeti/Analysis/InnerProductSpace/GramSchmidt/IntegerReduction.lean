/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular

/-!
# Integer reduction along Gram–Schmidt directions

For a finite selection of indices, reduce a vector by subtracting integer multiples of the
corresponding family members in decreasing index order. Orthogonality ensures that later
subtractions preserve the bounds already obtained.
-/

public section

open Finset Submodule

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- Every vector `x` can be changed by an integer combination of the `f i`, `i ∈ s`, so that its
coordinates along the Gram–Schmidt residuals of `f` with index in `s` are at most `1/2` in absolute
value. -/
theorem exists_sub_mem_span_int_abs_inner_div_le (f : ι → E) (s : Finset ι) (x : E) :
    ∃ y, x - y ∈ span ℤ (f '' s) ∧
      ∀ j ∈ s, |inner ℝ y (gramSchmidt ℝ f j) / ‖gramSchmidt ℝ f j‖ ^ 2| ≤ 1 / 2 := by
  induction s using Finset.induction_on_max generalizing x with
  | empty => exact ⟨x, by simp⟩
  | insert a s ha ih =>
    -- Reduce first against the last vector, then against the earlier ones.
    set g := gramSchmidt ℝ f a with hgdef
    set q := inner ℝ x g / ‖g‖ ^ 2
    obtain ⟨y, hy, hys⟩ := ih (x - round q • f a)
    have hmono : span ℤ (f '' s) ≤ span ℤ (f '' ↑(insert a s)) := by
      gcongr
      exact subset_insert a s
    refine ⟨y, ?_, fun j hj ↦ ?_⟩
    · have hxy : x - y = (x - round q • f a - y) + round q • f a := by abel
      rw [hxy]
      exact add_mem (hmono hy) (smul_mem _ _ (subset_span ⟨a, by simp, rfl⟩))
    rcases mem_insert.mp hj with rfl | hjs
    · by_cases hg : g = 0
      · simp [← hgdef, hg]
      -- The later changes lie in the span of the vectors before `a`, so they are orthogonal to `g`.
      have horth : inner ℝ (x - round q • f j - y) g = 0 :=
        (mem_orthogonal _ _).mp (gramSchmidt_mem_orthogonal_span_Iio (𝕜 := ℝ) f j) _
          (span_mono (Set.image_mono fun i hi ↦ ha i hi) (span_subset_span ℤ ℝ _ hy))
      have hself : inner ℝ (f j) g = ‖g‖ ^ 2 := by
        rw [real_inner_comm, inner_gramSchmidt_eq_norm_sq, RCLike.ofReal_real_eq_id, id]
      have hyg : inner ℝ y g / ‖g‖ ^ 2 = q - round q := by
        rw [inner_sub_left, inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
          hself, sub_eq_zero] at horth
        rw [← horth, sub_div, mul_div_cancel_right₀ _ (by positivity)]
      rw [hyg]
      exact abs_sub_round q
    · exact hys j hjs

end InnerProductSpace
