/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Project
-/
module

public import TauCeti.Analysis.Holder.CompLinear
import TauCeti.Analysis.Holder.Translation

/-!
# Fixed-time slices of bounded Hölder functions

For a bounded `C^{k,α}` function on a product of normed spaces,
`TauCeti.CkHolderSpace.restrictTimeSlice` holds the second coordinate fixed.
The construction uses `translateLIE` and `compLinearL`, and
`TauCeti.CkHolderSpace.norm_restrictTimeSlice_le` shows it does not increase the norm.
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti.CkHolderSpace

variable {k : ℕ} {α : ℝ≥0} {E T F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restrict a bounded `C^{k,α}` function to the slice `x ↦ (x, t)`. -/
def restrictTimeSlice (f : CkHolderSpace k α (E × T) F) (t : T) : CkHolderSpace k α E F :=
  compLinearL (ContinuousLinearMap.inl ℝ E T) (translateLIE k α F (0, t) f)

/-- The restriction evaluates `f` at the given spatial point and fixed time. -/
@[simp]
theorem restrictTimeSlice_apply (f : CkHolderSpace k α (E × T) F) (t : T) (x : E) :
    f.restrictTimeSlice t x = f (x, t) := by
  rw [restrictTimeSlice, compLinearL_apply, translateLIE_apply]
  simp

/-- The bounded `C^{k,α}` norm of a fixed-time slice is at most that of `f`. -/
theorem norm_restrictTimeSlice_le (f : CkHolderSpace k α (E × T) F) (t : T) :
    ‖f.restrictTimeSlice t‖ ≤ ‖f‖ := by
  have hinl : ‖ContinuousLinearMap.inl ℝ E T‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one ℝ E T
  have hnorm : ‖translateLIE k α F (0, t) f‖ = ‖f‖ :=
    (translateLIE k α F (0, t)).norm_map f
  calc
    ‖f.restrictTimeSlice t‖ ≤ ‖translateLIE k α F (0, t) f‖ := by
      rw [restrictTimeSlice]
      exact norm_compLinearL_apply_le_of_norm_le_one hinl _
    _ = ‖f‖ := hnorm

end TauCeti.CkHolderSpace
