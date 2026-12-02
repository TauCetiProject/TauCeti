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

/-- Restriction to time `t` as a bounded linear operator on bounded `C^{k,α}` maps. -/
def spatialTraceL (t : T) : CkHolderSpace k α (T × E) F →L[ℝ] CkHolderSpace k α E F :=
  (compLinearL (ContinuousLinearMap.inr ℝ T E)).comp
    (translateLIE k α F (t, (0 : E))).toLinearIsometry.toContinuousLinearMap

/-- The spatial slice of a bounded `C^{k,α}` map `f` at fixed time `t`. -/
def spatialTrace (f : CkHolderSpace k α (T × E) F) (t : T) : CkHolderSpace k α E F :=
  spatialTraceL t f

/-- Applying the trace operator gives the slice at time `t`. -/
@[simp]
theorem spatialTraceL_apply (t : T) (f : CkHolderSpace k α (T × E) F) :
    spatialTraceL t f = f.spatialTrace t := by rw [spatialTrace]

/-- Translate by `(t, 0)` and pull back along the spatial inclusion to obtain the slice. -/
theorem spatialTrace_eq (f : CkHolderSpace k α (T × E) F) (t : T) :
    f.spatialTrace t =
      compLinearL (ContinuousLinearMap.inr ℝ T E) (translateLIE k α F (t, (0 : E)) f) := by
  rw [← spatialTraceL_apply, spatialTraceL, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]

/-- Evaluating the trace at `x` amounts to evaluating the original map at `(t, x)`. -/
@[simp]
theorem spatialTrace_apply (f : CkHolderSpace k α (T × E) F) (t : T) (x : E) :
    f.spatialTrace t x = f (t, x) := by
  simp only [spatialTrace_eq, compLinearL_apply, translateLIE_apply,
    ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero]

/-- Each recorded derivative of the slice is the corresponding derivative of `f` at
`(t, x)` applied only to spatial directions. -/
@[simp]
theorem iteratedFDeriv_spatialTrace (f : CkHolderSpace k α (T × E) F) (t : T)
    (i : Fin (k + 1)) (x : E) :
    (f.spatialTrace t).iteratedFDeriv i x =
      (f.iteratedFDeriv i (t, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ T E) := by
  simp only [spatialTrace_eq, iteratedFDeriv_compLinearL, iteratedFDeriv_translateLIE,
    ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero]

/-- Spatial restriction preserves addition. -/
@[simp]
theorem spatialTrace_add (f g : CkHolderSpace k α (T × E) F) (t : T) :
    (f + g).spatialTrace t = f.spatialTrace t + g.spatialTrace t :=
  (spatialTraceL t).map_add f g

/-- Spatial restriction preserves scalar multiplication. -/
@[simp]
theorem spatialTrace_smul (c : ℝ) (f : CkHolderSpace k α (T × E) F) (t : T) :
    (c • f).spatialTrace t = c • f.spatialTrace t :=
  (spatialTraceL t).map_smul c f

/-- The spatial trace of zero is zero. -/
@[simp]
theorem spatialTrace_zero (t : T) : (0 : CkHolderSpace k α (T × E) F).spatialTrace t = 0 :=
  (spatialTraceL t).map_zero

/-- The trace at any fixed time does not increase the bounded `C^{k,α}` norm. -/
theorem norm_spatialTrace_le (f : CkHolderSpace k α (T × E) F) (t : T) :
    ‖f.spatialTrace t‖ ≤ ‖f‖ := by
  rw [spatialTrace_eq]
  exact (norm_compLinearL_apply_le_of_norm_le_one (ContinuousLinearMap.norm_inr_le_one ℝ T E)
    _).trans_eq ((translateLIE k α F (t, (0 : E))).norm_map f)

/-- The spatial trace operator at each fixed time has norm at most one. -/
theorem norm_spatialTraceL_le_one (t : T) :
    ‖spatialTraceL (k := k) (α := α) (E := E) (F := F) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_spatialTrace_le f t).trans_eq (one_mul _).symm

end TauCeti.CkHolderSpace
