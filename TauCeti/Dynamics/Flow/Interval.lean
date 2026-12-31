/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.ODE.Gronwall.Forcing
public import TauCeti.Dynamics.Flow.TimeDependent
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.ODE.Gronwall.IntegralCurve
import TauCeti.Analysis.ODE.VariationalEquation
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.Topology.Order.ProjIcc

/-!
# Flows of time-dependent vector fields on a closed interval

`IsFlowOn v φ a b` records that `φ` starts at the identity at time `a` and each trajectory solves
the ODE for `v` on `[a, b]`. A flow restricts to shorter intervals
(`TauCeti.IsFlowOn.mono`), and it stays a flow when the map or the field is replaced by one
agreeing with it on `[a, b]` (`TauCeti.IsFlowOn.congr`, `TauCeti.IsFlowOn.congr_field`). A uniform
Lipschitz bound on `v` in space gives uniqueness and exponential distance bounds in both time
directions. These bounds give joint continuity on
the interval and control the distortion of each time map and its inverse. When the field is
also continuous in time, the speed of each trajectory grows at most affinely in its starting
point.

The flows of two fields drift apart at a rate controlled by their difference: if `w` is
continuous in time and `K`-Lipschitz in space, and `s ↦ u s (φ s x)` is continuous on `[a, b]`
(for instance when `u` is jointly continuous), the distance between the flows of `u` and `w`
at time `t` is at most `∫ s in a..t, exp (K (t - s)) ‖u s (φ s x) - w s (φ s x)‖`, the difference
of the fields being measured along the trajectory of the flow `φ` of `u`
(`TauCeti.IsFlowOn.dist_le_integral`). This is the pathwise sampling error of replacing an exact
field by an approximate one. Without a Lipschitz condition on either field, the distance is still
at most the integral of the difference of the two velocities, each taken along its own
trajectory (`TauCeti.IsFlowOn.dist_le_integral_norm_sub`). Averaging this pathwise bound against
a weight `|f|` bounds the mean distance `∫ |f x| ‖φ t x - ψ t x‖ dμ` of the two flows by the time
integral of the weighted mean difference of the velocities
(`TauCeti.IsFlowOn.ofReal_integral_norm_mul_dist_le`). For fields bounded by `V`, each trajectory
moves by at most `V (t - a)` (`TauCeti.IsFlowOn.norm_sub_le_mul`), and by at most `V |t - s|`
between times `s` and `t` (`TauCeti.IsFlowOn.dist_le_mul_abs_sub`), so this mean distance is finite
(`TauCeti.IsFlowOn.integrable_norm_mul_dist`) and continuous in time
(`TauCeti.IsFlowOn.continuousOn_integral_norm_mul_dist`). For `1 ≤ p < ∞`, the extended `Lᵖ`
distance at time `b`, measured over the shared initial point, is bounded by the exponentially
weighted integral of the field error along the first flow
(`TauCeti.IsFlowOn.eLpNorm_dist_le_lintegral`).

On a Banach space, a field continuous in time and uniformly Lipschitz in space on `[a, b]`
admits a jointly continuous flow with bijective time maps. The existence proof extends the
field constantly in time at each endpoint and applies `ODE.nonautonomousSolution`. The flow
itself can then be extended constantly past the endpoints. Conversely, every flow of `v` on `[a, b]`
agrees there with the solutions of any such extension of `v`
(`TauCeti.IsFlowOn.eq_nonautonomousSolution`).

If the field is also differentiable in space, with a derivative jointly continuous on
`[a, b] × E`, then each time map is differentiable (`IsFlowOn.differentiable`), its derivative is
jointly continuous (`IsFlowOn.continuousOn_fderiv`) and solves the variational equation
(`IsFlowOn.hasDerivWithinAt_fderiv`).
-/

public section

open Function Set
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A flow on `[a, b]` starts at the identity at time `a` and follows `v` on `[a, b]`.
Its values away from `[a, b]` are unrestricted except for the initial condition at `a`. -/
structure IsFlowOn (v φ : ℝ → E → E) (a b : ℝ) : Prop where
  /-- The initial map is the identity. -/
  initial (x : E) : φ a x = x
  /-- Each trajectory is an integral curve on the closed interval. -/
  isIntegralCurveOn (x : E) : IsIntegralCurveOn (φ · x) v (Icc a b)

variable {v φ ψ : ℝ → E → E} {a b : ℝ} {K : ℝ≥0}

namespace IsFlowOn

/-- A flow on `[a, b]` is a flow on `[a, b']` for every `b' ≤ b`. -/
theorem mono {b' : ℝ} (hφ : IsFlowOn v φ a b) (hb : b' ≤ b) : IsFlowOn v φ a b' :=
  ⟨hφ.initial, fun x ↦ (hφ.isIntegralCurveOn x).mono (Icc_subset_Icc_right hb)⟩

/-- A map that starts at the identity and agrees with a flow on `[a, b]` is a flow on `[a, b]`. -/
theorem congr (hφ : IsFlowOn v φ a b) (hψ : ∀ x, ψ a x = x) (h : EqOn ψ φ (Icc a b)) :
    IsFlowOn v ψ a b where
  initial := hψ
  isIntegralCurveOn x t ht :=
    ((hφ.isIntegralCurveOn x t ht).congr_of_mem (fun _ hs ↦ congrFun (h hs) x) ht).congr_deriv
      (congrArg (v t) (congrFun (h ht) x).symm)

/-- A flow of `v` on `[a, b]` is a flow of every field that agrees with `v` on `[a, b]`. -/
theorem congr_field {w : ℝ → E → E} (hφ : IsFlowOn v φ a b) (h : ∀ s ∈ Icc a b, w s = v s) :
    IsFlowOn w φ a b where
  initial := hφ.initial
  isIntegralCurveOn x t ht := by
    rw [h t ht]
    exact hφ.isIntegralCurveOn x t ht

/-- Two flows of the same spatially Lipschitz field agree on the interval. -/
theorem eqOn (hφ : IsFlowOn v φ a b) (hψ : IsFlowOn v ψ a b)
    (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) :
    EqOn φ ψ (Icc a b) := by
  intro t ht
  funext x
  have h := (hφ.isIntegralCurveOn x).dist_le_mul_exp (hψ.isIntegralCurveOn x) hLip
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa only [hφ.initial, hψ.initial, dist_self, zero_mul, dist_le_zero] using h

/-- The spatial Lipschitz constant of the time map at `t` is at most `exp (K * (t - a))`. -/
theorem lipschitzWith (hφ : IsFlowOn v φ a b) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s))
    {t : ℝ} (ht : t ∈ Icc a b) :
    LipschitzWith (Real.exp (K * (t - a))).toNNReal (φ t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h := (hφ.isIntegralCurveOn x).dist_le_mul_exp (hφ.isIntegralCurveOn y) hLip
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa only [hφ.initial, abs_of_nonneg (sub_nonneg.mpr ht.1), mul_comm (dist x y),
    Real.coe_toNNReal _ (Real.exp_nonneg _)] using h

/-- On the whole interval, every time map is `exp (K * (b - a))`-Lipschitz. -/
theorem lipschitzWith_uniform (hφ : IsFlowOn v φ a b)
    (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) {t : ℝ} (ht : t ∈ Icc a b) :
    LipschitzWith (Real.exp (K * (b - a))).toNNReal (φ t) := by
  refine (hφ.lipschitzWith hLip ht).weaken ?_
  gcongr
  exact ht.2

/-- Along a flow of a field continuous in time and uniformly Lipschitz in space on `[a, b]`,
the speed of the trajectory starting at `x` grows at most affinely in `‖x‖`. -/
theorem exists_nnNorm_le_add_mul (hφ : IsFlowOn v φ a b)
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) :
    ∃ A B : ℝ≥0, ∀ t ∈ Icc a b, ∀ x, ‖v t (φ t x)‖₊ ≤ A + B * ‖x‖₊ := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont 0)
  obtain ⟨M₂, hM₂⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hφ.isIntegralCurveOn 0).continuousOn
  refine ⟨M₁.toNNReal + K * M₂.toNNReal, K * (Real.exp (K * (b - a))).toNNReal,
    fun t ht x ↦ ?_⟩
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
  -- the field at the trajectory, against the field at the origin
  have hv : ‖v t (φ t x)‖ ≤ ‖v t 0‖ + K * ‖φ t x‖ := by
    have h := (hLip t ht).norm_sub_le (φ t x) 0
    rw [sub_zero] at h
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl h)
  -- the trajectory from `x`, against the trajectory from the origin
  have hφx : ‖φ t x‖ ≤ ‖φ t 0‖ + Real.exp (K * (b - a)) * ‖x‖ := by
    have h := (hφ.lipschitzWith_uniform hLip ht).norm_sub_le x 0
    rw [sub_zero, Real.coe_toNNReal _ (Real.exp_nonneg _)] at h
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl h)
  calc ‖v t (φ t x)‖ ≤ ‖v t 0‖ + K * ‖φ t x‖ := hv
    _ ≤ M₁.toNNReal + K * (M₂.toNNReal + Real.exp (K * (b - a)) * ‖x‖) := by
      gcongr
      · exact (hM₁ t ht).trans (Real.le_coe_toNNReal M₁)
      · exact hφx.trans (add_le_add ((hM₂ t ht).trans (Real.le_coe_toNNReal M₂)) le_rfl)
    _ = M₁.toNNReal + K * M₂.toNNReal + K * Real.exp (K * (b - a)) * ‖x‖ := by ring

/-- The reverse spatial distance bound has the same factor `exp (K * (t - a))`.
In particular, every time map is injective, including on incomplete spaces. -/
theorem antilipschitzWith (hφ : IsFlowOn v φ a b) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s))
    {t : ℝ} (ht : t ∈ Icc a b) : AntilipschitzWith (Real.exp (K * (t - a))).toNNReal (φ t) := by
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  have h := (hφ.isIntegralCurveOn x).dist_le_mul_exp (hφ.isIntegralCurveOn y) hLip ht
    (left_mem_Icc.mpr (ht.1.trans ht.2))
  simpa only [hφ.initial, abs_sub_comm a t, abs_of_nonneg (sub_nonneg.mpr ht.1),
    mul_comm (dist (φ t x) (φ t y)), Real.coe_toNNReal _ (Real.exp_nonneg _)] using h

/-- A flow of a uniformly spatially Lipschitz field is jointly continuous on `[a, b] × E`. -/
theorem continuousOn (hφ : IsFlowOn v φ a b) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) :
    ContinuousOn (uncurry φ) (Icc a b ×ˢ univ) := by
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' (uncurry φ)
    (Real.exp (K * (b - a))).toNNReal (fun t ht ↦ ?_)
    fun x _ ↦ (hφ.isIntegralCurveOn x).continuousOn
  exact (hφ.lipschitzWith_uniform hLip ht).lipschitzOnWith

/-- **Comparison of two flows.** Let `φ` be a flow of `u` and `ψ` a flow of `w` on `[a, b]`,
with `w` continuous in time and `K`-Lipschitz in space. If `s ↦ u s (φ s x)` is continuous on
`[a, b]`, for instance when `u` is jointly continuous on `[a, b] × E`, then for `t ∈ [a, b]` the
distance `dist (φ t x) (ψ t x)` is at most the difference `u - w` along the trajectory `φ · x`,
integrated against the weight `exp (K (t - s))`. No Lipschitz condition is placed on `u`. -/
theorem dist_le_integral {u w : ℝ → E → E} (hφ : IsFlowOn u φ a b) (hψ : IsFlowOn w ψ a b)
    (hwc : ∀ y, ContinuousOn (w · y) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (w s))
    {x : E} (hu : ContinuousOn (fun s ↦ u s (φ s x)) (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    dist (φ t x) (ψ t x) ≤
      ∫ s in a..t, Real.exp (K * (t - s)) * ‖u s (φ s x) - w s (φ s x)‖ := by
  have hw : ContinuousOn (uncurry w) (Icc a b ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' (uncurry w) K
      (fun s hs ↦ (hLip s hs).lipschitzOnWith) fun y _ ↦ hwc y
  have hwφ : ContinuousOn (fun s ↦ w s (φ s x)) (Icc a b) :=
    hw.comp (continuousOn_id.prodMk (hφ.isIntegralCurveOn x).continuousOn)
      fun s hs ↦ ⟨hs, mem_univ _⟩
  have h := (hφ.isIntegralCurveOn x).dist_le_mul_exp_add_integral (hψ.isIntegralCurveOn x)
    (fun s hs ↦ hLip s (Ico_subset_Icc_self hs)) (hu.sub hwφ).norm
    (fun s _ ↦ (dist_eq_norm _ _).le) ht
  simpa only [hφ.initial, hψ.initial, dist_self, zero_mul, zero_add, Pi.sub_apply] using h

/-- The distance between the trajectories from `x` of a flow `φ` of `u` and a flow `ψ` of `w` on
`[a, b]` is at most the integral of the difference of the two velocities, each taken along its own
trajectory, provided that this difference is continuous in time. No regularity in space is
placed on `u` or on `w`. -/
theorem dist_le_integral_norm_sub {u w : ℝ → E → E} (hφ : IsFlowOn u φ a b)
    (hψ : IsFlowOn w ψ a b) {x : E}
    (hc : ContinuousOn (fun s ↦ u s (φ s x) - w s (ψ s x)) (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    dist (φ t x) (ψ t x) ≤ ∫ s in a..t, ‖u s (φ s x) - w s (ψ s x)‖ := by
  -- Each trajectory is an integral curve of its velocity along it, a field constant in space.
  have h₁ : IsIntegralCurveOn (φ · x) (fun s _ ↦ u s (φ s x)) (Icc a b) :=
    fun s hs ↦ hφ.isIntegralCurveOn x s hs
  have h₂ : IsIntegralCurveOn (ψ · x) (fun s _ ↦ w s (ψ s x)) (Icc a b) :=
    fun s hs ↦ hψ.isIntegralCurveOn x s hs
  have h := h₁.dist_le_mul_exp_add_integral h₂ (K := 0) (fun _ _ ↦ LipschitzWith.const _)
    hc.norm (fun s _ ↦ (dist_eq_norm _ _).le) ht
  simpa only [hφ.initial, hψ.initial, dist_self, zero_mul, NNReal.coe_zero, Real.exp_zero,
    one_mul, zero_add] using h

/-- A trajectory of a flow of a field bounded by `V` on `[a, b]` moves by at most `V |t - s|`
between any two times `s, t ∈ [a, b]`. -/
theorem dist_le_mul_abs_sub {V : ℝ} (hφ : IsFlowOn v φ a b)
    (hV : ∀ s ∈ Icc a b, ∀ y, ‖v s y‖ ≤ V) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (x : E) : dist (φ t x) (φ s x) ≤ V * |t - s| := by
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV s hs x)
  have h := (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := V.toNNReal)
    (fun r hr ↦ hφ.isIntegralCurveOn x r hr) fun r hr ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hV0]
      exact hV r hr _
  simpa [Real.coe_toNNReal _ hV0, Real.dist_eq] using h.dist_le_mul t ht s hs

/-- A trajectory of a flow of a field bounded by `V` on `[a, b]` moves by at most `V (t - a)` by
time `t ∈ [a, b]`. -/
theorem norm_sub_le_mul {V : ℝ} (hφ : IsFlowOn v φ a b) (hV : ∀ s ∈ Icc a b, ∀ y, ‖v s y‖ ≤ V)
    {t : ℝ} (ht : t ∈ Icc a b) (x : E) : ‖φ t x - x‖ ≤ V * (t - a) := by
  have h := hφ.dist_le_mul_abs_sub hV (left_mem_Icc.2 (ht.1.trans ht.2)) ht x
  rwa [hφ.initial, dist_eq_norm, abs_of_nonneg (sub_nonneg.2 ht.1)] at h

section Measure

open _root_.MeasureTheory

variable {f : E → ℝ} {u w : ℝ → E → E} {V : ℝ}

/-- Along flows of two fields bounded by `V` on `[a, b]`, the weighted distance of the
trajectories from `x` is at most `|f x| 2 V (b - a)`. -/
private theorem norm_norm_mul_dist_le (hφ : IsFlowOn u φ a b) (hψ : IsFlowOn w ψ a b)
    (hu : ∀ s ∈ Icc a b, ∀ y, ‖u s y‖ ≤ V) (hw : ∀ s ∈ Icc a b, ∀ y, ‖w s y‖ ≤ V) {t : ℝ}
    (ht : t ∈ Icc a b) (x : E) :
    ‖‖f x‖ * dist (φ t x) (ψ t x)‖ ≤ ‖f x‖ * (2 * (V * (b - a))) := by
  have hV : 0 ≤ V := (norm_nonneg _).trans (hu t ht x)
  have hle : V * (t - a) ≤ V * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hV
  rw [Real.norm_of_nonneg (by positivity), dist_eq_norm, ← sub_sub_sub_cancel_right _ _ x]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  linarith [hφ.norm_sub_le_mul hu ht x, hψ.norm_sub_le_mul hw ht x]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- Along flows `φ` of `u` and `ψ` of `w`, two fields bounded by `V` on `[a, b]`, the distance
`x ↦ ‖φ t x - ψ t x‖` of the trajectories is integrable against `|f|` for an integrable `f`,
provided that the time maps at `t ∈ [a, b]` are measurable. -/
theorem integrable_norm_mul_dist [SecondCountableTopology E] (hφ : IsFlowOn u φ a b)
    (hψ : IsFlowOn w ψ a b) (hf : Integrable f μ) (hu : ∀ s ∈ Icc a b, ∀ y, ‖u s y‖ ≤ V)
    (hw : ∀ s ∈ Icc a b, ∀ y, ‖w s y‖ ≤ V) {t : ℝ} (ht : t ∈ Icc a b) (hmφ : Measurable (φ t))
    (hmψ : Measurable (ψ t)) :
    Integrable (fun x ↦ ‖f x‖ * dist (φ t x) (ψ t x)) μ :=
  (hf.norm.mul_const _).mono'
    (hf.aestronglyMeasurable.norm.mul (hmφ.dist hmψ).aestronglyMeasurable)
    (.of_forall (hφ.norm_norm_mul_dist_le hψ hu hw ht))

/-- Along flows `φ` of `u` and `ψ` of `w`, two fields bounded by `V` on `[a, b]`, the mean
distance `∫ |f x| ‖φ t x - ψ t x‖ dμ` of the trajectories, weighted by an integrable `|f|`, is
continuous in time on `[a, b]`, provided that the time maps are measurable. -/
theorem continuousOn_integral_norm_mul_dist [SecondCountableTopology E] (hφ : IsFlowOn u φ a b)
    (hψ : IsFlowOn w ψ a b) (hf : Integrable f μ) (hu : ∀ s ∈ Icc a b, ∀ y, ‖u s y‖ ≤ V)
    (hw : ∀ s ∈ Icc a b, ∀ y, ‖w s y‖ ≤ V) (hmφ : ∀ t ∈ Icc a b, Measurable (φ t))
    (hmψ : ∀ t ∈ Icc a b, Measurable (ψ t)) :
    ContinuousOn (fun t ↦ ∫ x, ‖f x‖ * dist (φ t x) (ψ t x) ∂μ) (Icc a b) :=
  continuousOn_of_dominated
    (fun t ht ↦ hf.aestronglyMeasurable.norm.mul ((hmφ t ht).dist (hmψ t ht)).aestronglyMeasurable)
    (fun _ ht ↦ .of_forall (hφ.norm_norm_mul_dist_le hψ hu hw ht)) (hf.norm.mul_const _)
    (.of_forall fun x ↦ continuousOn_const.mul (continuous_dist.comp_continuousOn
      ((hφ.isIntegralCurveOn x).continuousOn.prodMk (hψ.isIntegralCurveOn x).continuousOn)))

/-- Along flows `φ` of `u` and `ψ` of `w` on `[a, b]`, with a velocity difference
`(s, x) ↦ u s (φ s x) - w s (ψ s x)` jointly continuous on `[a, b] × E`, the mean distance at time
`t` of the trajectories, weighted by `|f|`, is at most the time integral of the weighted mean
difference `∫ |f x| ‖u s (φ s x) - w s (ψ s x)‖ dμ` of the velocities. -/
theorem ofReal_integral_norm_mul_dist_le [SFinite μ] (hφ : IsFlowOn u φ a b)
    (hψ : IsFlowOn w ψ a b) (hf : AEStronglyMeasurable f μ)
    (hg : ContinuousOn (fun q : ℝ × E ↦ u q.1 (φ q.1 q.2) - w q.1 (ψ q.1 q.2)) (Icc a b ×ˢ univ))
    {t : ℝ} (hint : Integrable (fun x ↦ ‖f x‖ * dist (φ t x) (ψ t x)) μ) (ht : t ∈ Icc a b) :
    ENNReal.ofReal (∫ x, ‖f x‖ * dist (φ t x) (ψ t x) ∂μ) ≤
      ∫⁻ s in Ioc a t, ∫⁻ x, ‖f x‖ₑ * ‖u s (φ s x) - w s (ψ s x)‖ₑ ∂μ := by
  set g : ℝ → E → E := fun s x ↦ u s (φ s x) - w s (ψ s x)
  have hIoc : Ioc a t ⊆ Icc a b := fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
  have hgx (x : E) : ContinuousOn (fun s ↦ g s x) (Icc a b) :=
    hg.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
  -- Along each trajectory, the distance at time `t` is at most the integral of `‖g s x‖`.
  have hpt (x : E) : ENNReal.ofReal (dist (φ t x) (ψ t x)) ≤ ∫⁻ s in Ioc a t, ‖g s x‖ₑ := by
    refine (ENNReal.ofReal_le_ofReal (hφ.dist_le_integral_norm_sub hψ (hgx x) ht)).trans
      (le_of_eq ?_)
    rw [intervalIntegral.integral_of_le ht.1, ofReal_integral_eq_lintegral_ofReal
      (((hgx x).norm.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) (.of_forall fun _ ↦ norm_nonneg _)]
    simp_rw [ofReal_norm]
  have hgm : AEMeasurable (fun q : E × ℝ ↦ ‖g q.2 q.1‖ₑ) (μ.prod (volume.restrict (Ioc a t))) := by
    have hc : ContinuousOn (fun q : E × ℝ ↦ ‖g q.2 q.1‖ₑ) (univ ×ˢ Ioc a t) :=
      continuous_eNorm.comp_continuousOn (hg.comp (continuousOn_snd.prodMk continuousOn_fst)
        fun q hq ↦ ⟨hIoc hq.2, mem_univ _⟩)
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
    exact hc.aemeasurable (MeasurableSet.univ.prod measurableSet_Ioc)
  calc ENNReal.ofReal (∫ x, ‖f x‖ * dist (φ t x) (ψ t x) ∂μ)
      = ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (dist (φ t x) (ψ t x)) ∂μ :=
        MeasureTheory.ofReal_integral_norm_mul_eq_lintegral_eNorm_mul hint
          (.of_forall fun _ ↦ dist_nonneg)
    _ ≤ ∫⁻ x, ‖f x‖ₑ * (∫⁻ s in Ioc a t, ‖g s x‖ₑ) ∂μ :=
        lintegral_mono fun x ↦ mul_le_mul_right (hpt x) _
    _ = ∫⁻ s in Ioc a t, ∫⁻ x, ‖f x‖ₑ * ‖g s x‖ₑ ∂μ := by
        rw [lintegral_congr fun x ↦ (lintegral_const_mul' _ _ eNorm_ne_top).symm]
        exact lintegral_lintegral_swap (hf.eNorm.comp_fst.mul hgm)

section Lp

open scoped ENNReal

variable [SecondCountableTopology E] [SFinite μ] {p : ℝ≥0∞}

/-- The `Lᵖ` distance between trajectories started at the same point is bounded by the time
integral of the `Lᵖ` field error along the first flow, weighted by `exp (K (b - t))`.
The first field is jointly continuous on the time interval; only the second needs a spatial
Lipschitz bound. The initial measure may be s-finite, and both sides may be infinite. -/
theorem eLpNorm_dist_le_lintegral (hφ : IsFlowOn u φ a b) (hψ : IsFlowOn w ψ a b)
    (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hw : ∀ x, ContinuousOn (w · x) (Icc a b))
    (hLip : ∀ t ∈ Icc a b, LipschitzWith K (w t)) (hφm : Measurable (uncurry φ))
    (hab : a ≤ b) (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (fun x ↦ dist (φ b x) (ψ b x)) p μ ≤
      ∫⁻ t in Ioo a b, ENNReal.ofReal (Real.exp (K * (b - t))) *
        eLpNorm (fun x ↦ u t (φ t x) - w t (φ t x)) p μ := by
  -- Clamp time to the interval to obtain globally measurable extensions of both fields.
  obtain ⟨c, hc, hmem, hfix⟩ := exists_continuous_retraction_Icc hab
  have hwc : ContinuousOn (uncurry w) (Icc a b ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' (uncurry w) K
      (fun t ht ↦ (hLip t ht).lipschitzOnWith) fun x _ ↦ hw x
  have huc : Continuous (fun q : ℝ × E ↦ u (c q.1) q.2) :=
    hu.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd)
      fun q ↦ ⟨hmem q.1, mem_univ _⟩
  have hwc' : Continuous (fun q : ℝ × E ↦ w (c q.1) q.2) :=
    hwc.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd)
      fun q ↦ ⟨hmem q.1, mem_univ _⟩
  let F : E → ℝ → ℝ := fun x t ↦
    Real.exp (K * (b - t)) * ‖u (c t) (φ t x) - w (c t) (φ t x)‖
  have hF : Measurable (uncurry F) := by
    exact (by fun_prop : Measurable fun q : E × ℝ ↦ Real.exp (K * (b - q.2))).mul
      ((huc.measurable.comp (measurable_snd.prodMk (hφm.comp measurable_swap))).sub
        (hwc'.measurable.comp (measurable_snd.prodMk (hφm.comp measurable_swap)))).norm
  have hφb : Measurable (φ b) := hφm.comp (measurable_const.prodMk measurable_id)
  have hψb := (hψ.lipschitzWith hLip (right_mem_Icc.mpr hab)).continuous.measurable
  calc eLpNorm (fun x ↦ dist (φ b x) (ψ b x)) p μ
      ≤ eLpNorm (fun x ↦ ∫ t in Ioo a b, F x t) p μ := by
        refine eLpNorm_mono_ae (hφb.dist hψb).aestronglyMeasurable (.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg dist_nonneg]
        refine (hφ.dist_le_integral hψ hw hLip
          (hu.comp (continuousOn_id.prodMk (hφ.isIntegralCurveOn x).continuousOn)
            fun t ht ↦ ⟨ht, mem_univ _⟩) (right_mem_Icc.mpr hab)).trans ?_
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
        have heq : (∫ t in Ioo a b, Real.exp (K * (b - t)) *
            ‖u t (φ t x) - w t (φ t x)‖) = ∫ t in Ioo a b, F x t :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
            simp only [F, hfix (Ioo_subset_Icc_self ht)]
        rw [heq]
        exact Real.le_norm_self _
    _ ≤ ∫⁻ t in Ioo a b, eLpNorm (fun x ↦ F x t) p μ :=
        eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF.aestronglyMeasurable hp hp_top
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hut : Continuous (u t) := hu.comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨Ioo_subset_Icc_self ht, mem_univ _⟩
        have hwt := (hLip t (Ioo_subset_Icc_self ht)).continuous
        have hφt : Measurable (φ t) := hφm.comp (measurable_const.prodMk measurable_id)
        have htm : Measurable (fun x ↦ u t (φ t x) - w t (φ t x)) := by fun_prop
        simpa only [F, hfix (Ioo_subset_Icc_self ht), Pi.smul_def, smul_eq_mul,
          Real.eNorm_of_nonneg (Real.exp_nonneg _), eLpNorm_norm _ htm.aestronglyMeasurable]
          using eLpNorm_const_smul (Real.exp (K * (b - t)))
            (fun x ↦ ‖u t (φ t x) - w t (φ t x)‖) p μ

end Lp

end Measure

end IsFlowOn

section Complete

variable [CompleteSpace E]

/-- Construct a flow whose time maps on the interval are bijective. -/
private theorem exists_isFlowOn_continuous_bijective
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) :
    ∃ φ : ℝ → E → E, IsFlowOn v φ a b ∧ Continuous (uncurry φ) ∧
      ∀ t ∈ Icc a b, Bijective (φ t) := by
  by_cases hab : a ≤ b
  · obtain ⟨clamp, hc, hmem, hfix⟩ := exists_continuous_retraction_Icc hab
    have ha := hfix (left_mem_Icc.mpr hab)
    have hv (x : E) : Continuous (fun t ↦ v (clamp t) x) :=
      (hcont x).comp_continuous hc hmem
    let sol := ODE.nonautonomousSolution (fun t ↦ v (clamp t)) hv (fun t ↦ hLip _ (hmem t))
    have hsol : Continuous (fun p : ℝ × E × ℝ ↦ sol p.1 p.2.1 p.2.2) :=
      ODE.continuous_nonautonomousSolution _ _ _
    refine ⟨fun t x ↦ sol a x (clamp t), ⟨fun x ↦ ?_, fun x t ht ↦ ?_⟩,
      hsol.comp (continuous_const.prodMk (continuous_snd.prodMk (hc.comp continuous_fst))), ?_⟩
    · simp only [ha, sol, ODE.nonautonomousSolution_self]
    · have h := (ODE.hasDerivAt_nonautonomousSolution _ hv (fun s ↦ hLip _ (hmem s))
        a x t).hasDerivWithinAt (s := Icc a b)
      simpa only [hfix ht] using
        (h.congr_of_mem (fun _ hs ↦ congrArg (sol a x) (hfix hs)) ht)
    · intro t ht
      simp only [hfix ht]
      have htrans (r s u : ℝ) (x : E) : sol s (sol r x s) u = sol r x u :=
        ODE.nonautonomousSolution_trans _ _ _ r s u x
      have hself (s : ℝ) (x : E) : sol s x s = x := ODE.nonautonomousSolution_self _ _ _ s x
      have hleft : LeftInverse (fun y ↦ sol t y a) (fun x ↦ sol a x t) :=
        fun x ↦ (htrans a t a x).trans (hself a x)
      have hright : RightInverse (fun y ↦ sol t y a) (fun x ↦ sol a x t) :=
        fun x ↦ (htrans t a t x).trans (hself t x)
      exact ⟨hleft.injective, hright.surjective⟩
  · have hempty := Icc_eq_empty hab
    exact ⟨fun _ x ↦ x, ⟨fun _ ↦ rfl, fun _ t ht ↦ (hempty.subset ht).elim⟩, continuous_snd,
      fun _ ht ↦ (hempty.subset ht).elim⟩

/-- A field continuous in time and uniformly Lipschitz in space on `[a, b]` has a flow
jointly continuous on all of `ℝ × E`. -/
theorem exists_isFlowOn (hcont : ∀ x, ContinuousOn (v · x) (Icc a b))
    (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) :
    ∃ φ : ℝ → E → E, IsFlowOn v φ a b ∧ Continuous (uncurry φ) := by
  obtain ⟨φ, hφ, hc, _⟩ := exists_isFlowOn_continuous_bijective hcont hLip
  exact ⟨φ, hφ, hc⟩

/-- Every time map of a flow for a continuous-in-time, uniformly spatially Lipschitz field
on a Banach space is bijective. -/
theorem IsFlowOn.bijective (hφ : IsFlowOn v φ a b) (hcont : ∀ x, ContinuousOn (v · x) (Icc a b))
    (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) {t : ℝ} (ht : t ∈ Icc a b) :
    Bijective (φ t) := by
  obtain ⟨ψ, hψ, _, hb⟩ := exists_isFlowOn_continuous_bijective hcont hLip
  exact (hφ.eqOn hψ hLip ht).symm ▸ hb t ht

/-- A time map of a flow on a Banach space is a homeomorphism whose inverse is
`exp (K * (t - a))`-Lipschitz. -/
theorem IsFlowOn.exists_homeomorph (hφ : IsFlowOn v φ a b)
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ e : E ≃ₜ E, (e : E → E) = φ t ∧ LipschitzWith (Real.exp (K * (t - a))).toNNReal e.symm := by
  have hanti := hφ.antilipschitzWith hLip ht
  have hemb := hanti.isEmbedding (hφ.lipschitzWith hLip ht).continuous
  let e := hemb.toHomeomorphOfSurjective (hφ.bijective hcont hLip ht).surjective
  have he : (e : E → E) = φ t := funext fun x ↦ by simp [e]
  refine ⟨e, he, hanti.to_rightInverse fun x ↦ ?_⟩
  rw [← he, e.apply_symm_apply]

/-- The time-dependent flow of a field with globally Lipschitz suspension is a flow on every
closed interval with that initial time. -/
theorem isFlowOn_timeDependentFlow (hv : LipschitzWith K (timeDependentSuspension v)) :
    IsFlowOn v (timeDependentFlow v hv a) a b :=
  ⟨timeDependentFlow_self v hv a,
    fun x t _ ↦ (hasDerivAt_timeDependentFlow v hv a t x).hasDerivWithinAt⟩

/-- On `[a, b]`, a flow of `v` agrees with the solutions of every field on the whole time axis that
is continuous in time, uniformly Lipschitz in space and equal to `v` on `[a, b]`. -/
theorem IsFlowOn.eq_nonautonomousSolution (hφ : IsFlowOn v φ a b) {w : ℝ → E → E}
    (hwc : ∀ x, Continuous (w · x)) (hw : ∀ t, LipschitzWith K (w t)) (hwv : EqOn w v (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) : φ t = fun x ↦ ODE.nonautonomousSolution w hwc hw a x t := by
  funext x
  have h := ODE.eqOn_nonautonomousSolution_of_hasDerivWithinAt w hwc hw ordConnected_Icc
    (left_mem_Icc.2 (ht.1.trans ht.2)) (γ := (φ · x))
    (fun s hs ↦ by simpa only [hwv hs] using hφ.isIntegralCurveOn x s hs) ht
  simpa only [hφ.initial] using h

section Differentiable

variable (hφ : IsFlowOn v φ a b) (hcont : ∀ x, ContinuousOn (v · x) (Icc a b))
  (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) (hd : ∀ s ∈ Icc a b, Differentiable ℝ (v s))
  (hdc : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (v p.1) p.2) (Icc a b ×ˢ univ))

include hφ hcont hLip hd hdc

/-- On `[a, b]`, a flow of a field which is `C¹` in space agrees with the solutions of a field with
the same regularity on the whole time axis, obtained by freezing the field outside `[a, b]`. -/
theorem IsFlowOn.exists_eq_nonautonomousSolution (hab : a ≤ b) :
    ∃ (w : ℝ → E → E) (hwc : ∀ x, Continuous (w · x)) (hw : ∀ t, LipschitzWith K (w t)),
      (∀ t, Differentiable ℝ (w t)) ∧ (Continuous fun p : ℝ × E ↦ fderiv ℝ (w p.1) p.2) ∧
      EqOn w v (Icc a b) ∧
      ∀ t ∈ Icc a b, φ t = fun x ↦ ODE.nonautonomousSolution w hwc hw a x t := by
  obtain ⟨clamp, hc, hmem, hfix⟩ := exists_continuous_retraction_Icc hab
  have hwc (x : E) : Continuous fun t ↦ v (clamp t) x := (hcont x).comp_continuous hc hmem
  have hwv : EqOn (fun t ↦ v (clamp t)) v (Icc a b) := fun t ht ↦ congrArg v (hfix ht)
  exact ⟨fun t ↦ v (clamp t), hwc, fun t ↦ hLip _ (hmem t), fun t ↦ hd _ (hmem t),
    hdc.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨hmem p.1, mem_univ _⟩, hwv, fun t ht ↦ hφ.eq_nonautonomousSolution hwc _ hwv ht⟩

/-- Each time map of a flow of a field which is `C¹` in space is differentiable. -/
theorem IsFlowOn.differentiable {t : ℝ} (ht : t ∈ Icc a b) : Differentiable ℝ (φ t) := by
  obtain ⟨w, hwc, hw, hwd, hwdc, -, hφw⟩ :=
    hφ.exists_eq_nonautonomousSolution hcont hLip hd hdc (ht.1.trans ht.2)
  rw [hφw t ht]
  exact ODE.differentiable_nonautonomousSolution hwc hw hwd hwdc a t

/-- **The variational equation of a flow on an interval.** The derivative `Dφ_t(x)` of a flow of a
field `v` which is `C¹` in space satisfies `d/dt Dφ_t(x) = Dv_t(φ_t x) ∘ Dφ_t(x)` on `[a, b]`. -/
theorem IsFlowOn.hasDerivWithinAt_fderiv {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    HasDerivWithinAt (fun s ↦ fderiv ℝ (φ s) x)
      (fderiv ℝ (v t) (φ t x) ∘L fderiv ℝ (φ t) x) (Icc a b) t := by
  obtain ⟨w, hwc, hw, hwd, hwdc, hwv, hφw⟩ :=
    hφ.exists_eq_nonautonomousSolution hcont hLip hd hdc (ht.1.trans ht.2)
  rw [← hwv ht, hφw t ht]
  exact (ODE.hasDerivAt_fderiv_nonautonomousSolution hwc hw hwd hwdc a x t).hasDerivWithinAt
    |>.congr (fun s hs ↦ by rw [hφw s hs]) (by rw [hφw t ht])

/-- The derivative of a flow of a field which is `C¹` in space is jointly continuous. -/
theorem IsFlowOn.continuousOn_fderiv :
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (φ p.1) p.2) (Icc a b ×ˢ univ) := by
  by_cases hab : a ≤ b
  · obtain ⟨w, hwc, hw, hwd, hwdc, -, hφw⟩ :=
      hφ.exists_eq_nonautonomousSolution hcont hLip hd hdc hab
    refine ((ODE.continuous_fderiv_nonautonomousSolution hwc hw hwd hwdc).comp
      (f := fun p : ℝ × E ↦ (a, p.2, p.1)) (by fun_prop)).continuousOn.congr fun p hp ↦ ?_
    simp only [hφw p.1 hp.1, Function.comp_apply]
  · simp [Icc_eq_empty hab]

end Differentiable

end Complete

end TauCeti

end
