/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
public import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Bounds through a compact domain embedding

Operators on a common domain `D` embedded into `H` by `ι : D →L[𝕜] H` are compared through `ι` via
estimates of the form `‖(A - B) x‖ ≤ c * ‖ι x‖`. This file collects the reusable bounds of this
kind for compact-interval extensions of continuous paths, reparametrizations, `Set.IccExtend`, and
`TauCeti.smoothSegmentPath`.

## Main declarations

* `Continuous.exists_forall_mem_Icc_norm_sub_apply_le_of_ae`: almost everywhere bounds on
  bounded windows pass to every time of every compact interval for a continuous path.
* `TauCeti.exists_forall_mem_Icc_norm_comp_sub_apply_le`,
  `TauCeti.exists_forall_mem_Icc_norm_IccExtend_sub_apply_le`,
  `TauCeti.exists_ae_norm_sub_apply_le_of_exists_forall_mem_Icc`, and
  `TauCeti.exists_norm_sub_apply_le`: bounds for continuous reparametrizations, `Set.IccExtend`,
  almost-everywhere conversion on `Ioo`, and single times.
* `TauCeti.norm_smoothSegmentPath_sub_apply_le` and
  `TauCeti.exists_ae_norm_smoothSegmentPath_sub_apply_le`: bounds for the smooth segment path
  `TauCeti.smoothSegmentPath`.
-/

public section

namespace TauCeti

open Filter MeasureTheory Set
open scoped Topology

section CompactWindows

variable {𝕜 D H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] {ι : D →L[𝕜] H} {A : ℝ → D →L[𝕜] H}

/-- For a continuous path, an almost everywhere bound of `A s - B` through `ι` on bounded windows
holds at every time of every compact interval. -/
theorem _root_.Continuous.exists_forall_mem_Icc_norm_sub_apply_le_of_ae {μ : Measure ℝ}
    [μ.IsOpenPosMeasure] {B : D →L[𝕜] H} (hA : Continuous A)
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂μ, s ∈ Ioo (-T) T → ∀ x, ‖(A s - B) x‖ ≤ c * ‖ι x‖) (R : ℝ) :
    ∃ c, ∀ r ∈ Icc (-R) R, ∀ x, ‖(A r - B) x‖ ≤ c * ‖ι x‖ := by
  obtain ⟨c, hc⟩ := hc (R + 1)
  refine ⟨c, fun r hr x ↦ ContinuousOn.le_of_ae_le isOpen_Ioo
    (((hA.sub continuous_const).clm_apply continuous_const).norm.continuousOn) continuousOn_const
    ((ae_restrict_iff' isOpen_Ioo.measurableSet).2 <| hc.mono fun s hs hs' ↦ hs hs' x)
    r ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩

/-- If `A r - B` is bounded through `ι` for `r` in compact intervals, then so is `A (φ s) - B'` for
`s` in compact intervals, for a continuous reparametrization `φ` and any `B'` with `B' - B`
bounded through `ι`. -/
theorem exists_forall_mem_Icc_norm_comp_sub_apply_le {B B' : D →L[𝕜] H}
    (hb : ∀ R, ∃ c, ∀ r ∈ Icc (-R) R, ∀ x, ‖(A r - B) x‖ ≤ c * ‖ι x‖)
    (hB' : ∃ c, ∀ x, ‖(B' - B) x‖ ≤ c * ‖ι x‖) {φ : ℝ → ℝ} (hφ : Continuous φ) (T : ℝ) :
    ∃ c, ∀ s ∈ Icc (-T) T, ∀ x, ‖(A (φ s) - B') x‖ ≤ c * ‖ι x‖ := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  obtain ⟨c, hc⟩ := hb R
  obtain ⟨c', hc'⟩ := hB'
  refine ⟨c + c', fun s hs x ↦ ?_⟩
  have hφs : φ s ∈ Icc (-R) R :=
    abs_le.1 (by simpa only [Real.norm_eq_abs] using hR s hs)
  exact norm_sub_apply_le_of_norm_sub_apply_le (hc _ hφs) hc' x

/-- If `A r - B` is bounded through `ι` for `r` in compact intervals, then `Set.IccExtend` of `A`
on `[a, b]` satisfies the compact-interval bound through `ι` against any `B'` with `B' - B`
bounded through `ι`. -/
theorem exists_forall_mem_Icc_norm_IccExtend_sub_apply_le {B B' : D →L[𝕜] H}
    (hb : ∀ R, ∃ c, ∀ r ∈ Icc (-R) R, ∀ x, ‖(A r - B) x‖ ≤ c * ‖ι x‖)
    (hB' : ∃ c, ∀ x, ‖(B' - B) x‖ ≤ c * ‖ι x‖) {a b : ℝ} (hab : a ≤ b) (T : ℝ) :
    ∃ c, ∀ s ∈ Icc (-T) T,
      ∀ x, ‖(IccExtend hab ((Icc a b).domRestrict A) s - B') x‖ ≤ c * ‖ι x‖ := by
  simpa only [IccExtend_apply, Set.domRestrict_apply, coe_projIcc] using
    exists_forall_mem_Icc_norm_comp_sub_apply_le hb hB'
      (by fun_prop : Continuous fun s : ℝ ↦ max a (min b s)) T

/-- A bound through `ι` on a compact interval `Icc a b` gives the corresponding almost-everywhere
bound on `Ioo a b`. -/
theorem exists_ae_norm_sub_apply_le_of_exists_forall_mem_Icc {μ : Measure ℝ} {B' : D →L[𝕜] H}
    {a b : ℝ} (h : ∃ c, ∀ s ∈ Icc a b, ∀ x, ‖(A s - B') x‖ ≤ c * ‖ι x‖) :
    ∃ c, ∀ᵐ s ∂μ, s ∈ Ioo a b → ∀ x, ‖(A s - B') x‖ ≤ c * ‖ι x‖ :=
  h.imp fun _ hc ↦ ae_of_all _ fun s hs ↦ hc s (Ioo_subset_Icc_self hs)

/-- A bound through `ι` of `A r - B` on compact intervals gives one at each single time. -/
theorem exists_norm_sub_apply_le {B : D →L[𝕜] H}
    (hb : ∀ R, ∃ c, ∀ r ∈ Icc (-R) R, ∀ x, ‖(A r - B) x‖ ≤ c * ‖ι x‖) (r : ℝ) :
    ∃ c, ∀ x, ‖(A r - B) x‖ ≤ c * ‖ι x‖ :=
  (hb |r|).imp fun _ hc ↦ hc r ⟨neg_abs_le r, le_abs_self r⟩

end CompactWindows

section SmoothSegment

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- If `B - B₀` is bounded through `ι`, then so is `smoothSegmentPath B₀ B s - B`, uniformly in
`s`. -/
theorem norm_smoothSegmentPath_sub_apply_le {ι B₀ B : D →L[ℝ] H} {c : ℝ}
    (hc : ∀ x, ‖(B - B₀) x‖ ≤ c * ‖ι x‖) (s : ℝ) (x : D) :
    ‖(smoothSegmentPath B₀ B s - B) x‖ ≤ c * ‖ι x‖ := by
  have hpt := (ContinuousLinearMap.apply ℝ H x).toAffineMap.apply_smoothSegmentPath B₀ B s
  simp only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.apply_apply] at hpt
  have heval : (smoothSegmentPath B₀ B s - B) x =
      smoothSegmentPath (B₀ x) (B x) s - smoothSegmentPath (B x) (B x) s := by
    simp only [sub_apply, smoothSegmentPath_self, hpt]
  rw [heval]
  refine (norm_smoothSegmentPath_sub_smoothSegmentPath_le (B₀ x) (B x) (B x) (B x) s).trans ?_
  simpa only [sub_self, norm_zero, max_eq_left (norm_nonneg _), sub_apply,
    norm_sub_rev] using hc x

/-- If `B - B₀` is bounded through `ι`, then `smoothSegmentPath B₀ B s - B` satisfies the
bounded-window bound through `ι`. -/
theorem exists_ae_norm_smoothSegmentPath_sub_apply_le {μ : Measure ℝ} {ι B₀ B : D →L[ℝ] H}
    (hbdd : ∃ c, ∀ x, ‖(B - B₀) x‖ ≤ c * ‖ι x‖) (T : ℝ) :
    ∃ c, ∀ᵐ s ∂μ, s ∈ Ioo (-T) T → ∀ x, ‖(smoothSegmentPath B₀ B s - B) x‖ ≤ c * ‖ι x‖ :=
  hbdd.imp fun _ hc ↦ ae_of_all _ fun s _ x ↦ norm_smoothSegmentPath_sub_apply_le hc s x

end SmoothSegment

end TauCeti
