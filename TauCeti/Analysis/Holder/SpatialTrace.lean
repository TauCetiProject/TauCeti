/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.CompLinear
public import TauCeti.Analysis.Holder.Translation

/-!
# Fixed-time traces of bounded Hölder maps

For any order `k`, the spatial slice `x ↦ f (t, x)` of a bounded `C^{k,α}` map is
bounded `C^{k,α}`, with each derivative restricted to the spatial directions. The operator
`TauCeti.CkHolderSpace.spatialTraceL` has norm at most one. This gives fixed-time spatial
data for space-time functions with bounded `C^{k,α}` regularity. It combines
`TauCeti.CkHolderSpace.translateLIE` with `TauCeti.CkHolderSpace.compLinearL`.
-/

public section
noncomputable section

namespace TauCeti.CkHolderSpace

open scoped NNReal

variable {k : ℕ} {α : ℝ≥0} {T E F : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restriction to time `t` as a bounded linear operator on bounded `C^{k,α}` maps: the spatial
slice `x ↦ f (t, x)` of `f`. -/
def spatialTraceL (t : T) : CkHolderSpace k α (T × E) F →L[ℝ] CkHolderSpace k α E F :=
  (compLinearL (ContinuousLinearMap.inr ℝ T E)).comp
    (translateLIE k α F (t, (0 : E))).toLinearIsometry.toContinuousLinearMap

/-- Translate by `(t, 0)` and pull back along the spatial inclusion to obtain the slice. -/
theorem spatialTraceL_eq (f : CkHolderSpace k α (T × E) F) (t : T) :
    spatialTraceL t f =
      compLinearL (ContinuousLinearMap.inr ℝ T E) (translateLIE k α F (t, (0 : E)) f) := by
  rw [spatialTraceL, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]

/-- Evaluating the trace at `x` amounts to evaluating the original map at `(t, x)`. -/
@[simp]
theorem spatialTraceL_apply (f : CkHolderSpace k α (T × E) F) (t : T) (x : E) :
    spatialTraceL t f x = f (t, x) := by
  simp only [spatialTraceL_eq, compLinearL_apply, translateLIE_apply,
    ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero]

/-- Each recorded derivative of the slice is the corresponding derivative of `f` at
`(t, x)` applied only to spatial directions. -/
@[simp]
theorem iteratedFDeriv_spatialTraceL (f : CkHolderSpace k α (T × E) F) (t : T)
    (i : Fin (k + 1)) (x : E) :
    (spatialTraceL t f).iteratedFDeriv i x =
      (f.iteratedFDeriv i (t, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ T E) := by
  simp only [spatialTraceL_eq, iteratedFDeriv_compLinearL, iteratedFDeriv_translateLIE,
    ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero]

/-- The trace at any fixed time does not increase the bounded `C^{k,α}` norm. -/
theorem norm_spatialTraceL_le (f : CkHolderSpace k α (T × E) F) (t : T) :
    ‖spatialTraceL t f‖ ≤ ‖f‖ := by
  rw [spatialTraceL_eq]
  exact (norm_compLinearL_apply_le_of_norm_le_one (ContinuousLinearMap.norm_inr_le_one ℝ T E)
    _).trans_eq ((translateLIE k α F (t, (0 : E))).norm_map f)

/-- The spatial trace operator at each fixed time has norm at most one. -/
theorem norm_spatialTraceL_le_one (t : T) :
    ‖spatialTraceL (k := k) (α := α) (E := E) (F := F) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_spatialTraceL_le f t).trans_eq (one_mul _).symm

end TauCeti.CkHolderSpace
