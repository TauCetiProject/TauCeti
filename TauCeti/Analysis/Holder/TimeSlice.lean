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

This file defines the fixed-time spatial trace of a bounded `C^{k,α}` function on a
product of normed spaces. The pointwise rule evaluates the function at `(x, t)`, and its
iterated derivatives are obtained by restricting each derivative slot to the spatial
direction. The trace is a contraction, so estimates on a space-time function give
corresponding estimates on each time slice.
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti.CkHolderSpace

variable {k : ℕ} {α : ℝ≥0} {E T F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restriction to a fixed-time slice as a bounded linear operator. -/
def restrictTimeSliceL (t : T) : CkHolderSpace k α (E × T) F →L[ℝ] CkHolderSpace k α E F :=
  (compLinearL (ContinuousLinearMap.inl ℝ E T)).comp
    (translateLIE k α F (0, t)).toLinearIsometry.toContinuousLinearMap

/-- The restriction evaluates `f` at the given spatial point and fixed time. -/
@[simp]
theorem restrictTimeSliceL_apply (f : CkHolderSpace k α (E × T) F) (t : T) (x : E) :
    restrictTimeSliceL t f x = f (x, t) := by
  rw [restrictTimeSliceL, ContinuousLinearMap.comp_apply]
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    compLinearL_apply, translateLIE_apply, ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
    add_zero, zero_add]

/-- The function underlying a fixed-time slice is evaluation at the fixed time. -/
@[simp]
theorem coe_restrictTimeSliceL (f : CkHolderSpace k α (E × T) F) (t : T) :
    ⇑(restrictTimeSliceL t f) = fun x ↦ f (x, t) :=
  funext (restrictTimeSliceL_apply f t)

/-- The iterated derivatives of a fixed-time slice are the derivatives restricted to the slice. -/
@[simp]
theorem iteratedFDeriv_restrictTimeSliceL (f : CkHolderSpace k α (E × T) F) (t : T)
    (i : Fin (k + 1)) (x : E) :
    (restrictTimeSliceL t f).iteratedFDeriv i x =
      (f.iteratedFDeriv i (x, t)).compContinuousLinearMap (fun _ ↦
        ContinuousLinearMap.inl ℝ E T) := by
  rw [restrictTimeSliceL, ContinuousLinearMap.comp_apply]
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    iteratedFDeriv_compLinearL, iteratedFDeriv_translateLIE, ContinuousLinearMap.inl_apply,
    Prod.mk_add_mk, add_zero, zero_add]

/-- A fixed-time restriction has operator norm at most one. -/
theorem norm_restrictTimeSliceL_le_one (t : T) :
    ‖restrictTimeSliceL (k := k) (α := α) (E := E) (F := F) t‖ ≤ 1 := by
  have hcomp : ‖compLinearL (k := k) (α := α) (F := F)
      (ContinuousLinearMap.inl ℝ E T)‖ ≤ 1 :=
    norm_compLinearL_le_one (ContinuousLinearMap.norm_inl_le_one ℝ E T)
  have htranslate : ‖(translateLIE k α F ((0, t) : E × T)).toLinearIsometry.toContinuousLinearMap‖
      ≤ 1 :=
    LinearIsometry.norm_toContinuousLinearMap_le _
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hcomp htranslate (norm_nonneg _) zero_le_one).trans_eq (mul_one _))

/-- The bounded `C^{k,α}` norm of a fixed-time slice is at most that of `f`. -/
theorem norm_restrictTimeSliceL_apply_le (f : CkHolderSpace k α (E × T) F) (t : T) :
    ‖restrictTimeSliceL t f‖ ≤ ‖f‖ :=
  ((restrictTimeSliceL t).le_of_opNorm_le (norm_restrictTimeSliceL_le_one t) f).trans_eq
    (one_mul _)

end TauCeti.CkHolderSpace
