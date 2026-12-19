/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
import TauCeti.Analysis.Calculus.ContDiff.SmoothJoin
import TauCeti.Geometry.Manifold.ContMDiff.SmoothJoin
import TauCeti.Geometry.Manifold.ExtChartAt.MapsTo
import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.Density
import TauCeti.Geometry.RicciFlow.ReducedAction.Family

/-!
# Comparing reduced distance with broken actions

The normalized sum of the actions of two meeting finite-action pieces bounds reduced
distance from above. Make each piece constant near the join in an extended chart.
Square-integrable coordinate velocity controls the action on the shrinking splice
interval, including when the original speed is unbounded near the join.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.30.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology intervalIntegral

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T : ℝ}

/-- Localize a left-hand curve and its square-integrable velocity in a chart ball. -/
private theorem exists_chart_ball_left_of_intervalIntegrable
    {α : ℝ → M} {c b : ℝ} (hc : c ∈ Ioo 0 b)
    (hαcont : ContinuousOn α (Icc 0 c)) (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo 0 c))
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume 0 c)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - b ^ 2) T)) :
    let e := extChartAt I (α c)
    let f := e ∘ α
    ∃ l ∈ Ioo 0 c, ∃ R : ℝ,
      Metric.closedBall (e (α c)) R ⊆ e.target ∧ MapsTo α (Icc l c) e.source ∧
      MapsTo f (Icc l c) (Metric.closedBall (e (α c)) R) ∧
      ContinuousOn f (Icc l c) ∧ ContDiffOn ℝ 1 f (Ioo l c) ∧
      IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume l c := by
  let p := α c
  let e := extChartAt I p
  obtain ⟨r, hr, hrI, R, _, hRball, hsrc', hpos'⟩ :=
    (hαcont c ⟨hc.1.le, le_rfl⟩).exists_closedBall_mapsTo_extChartAt (I := I) (Ioi_mem_nhds hc.1)
  let l := c - r
  have hl : l < c := by dsimp [l]; linarith
  rw [Real.closedBall_eq_Icc] at hrI hsrc' hpos'
  have hl0 : 0 < l := hrI ⟨le_rfl, by linarith⟩
  have hsub : Icc l c ⊆ Icc (c - r) (c + r) ∩ Icc 0 c := fun s hs ↦
    ⟨⟨hs.1, by linarith [hs.2]⟩, hl0.le.trans hs.1, hs.2⟩
  have hsrc : MapsTo α (Icc l c) e.source := hsrc'.mono_left hsub
  have hlocint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume l c :=
    hαint.mono_set (by
      simpa only [uIcc_of_le hl.le, uIcc_of_le hc.1.le] using (Icc_subset_Icc_left hl0.le))
  have hpos := hpos'.mono_left hsub
  obtain ⟨hf, hreg, hkin⟩ :=
    continuousOn_and_contDiffOn_and_intervalIntegrable_sq_norm_deriv_extChartAt_comp
      hl0.le hl.le hc.2.le p (hαcont.mono (Icc_subset_Icc_left hl0.le))
      (hα.mono (Ioo_subset_Ioo_left hl0.le)) hlocint hg (isCompact_closedBall _ _) hRball hsrc hpos
  exact ⟨l, ⟨hl0, hl⟩, R, hRball, hsrc, hpos, hf, hreg, hkin⟩

/-- Make a finite-action piece constant near its right endpoint, changing its action by
arbitrarily little. -/
private theorem exists_const_near_right_abs_action_sub_le
    {α : ℝ → M} {c b ε : ℝ} (hc : c ∈ Ioo 0 b) (hε : 0 < ε)
    (hαcont : ContinuousOn α (Icc 0 c)) (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo 0 c))
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume 0 c)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - b ^ 2) T)) :
    ∃ α', α' 0 = α 0 ∧ α' =ᶠ[𝓝 c] (fun _ ↦ α c) ∧ ContinuousOn α' (Icc 0 c) ∧
      ContMDiffOn 𝓘(ℝ) I 1 α' (Ioo 0 c) ∧
      IntervalIntegrable (regularizedReducedActionDensity g T α') volume 0 c ∧
      |regularizedReducedAction I g T α' 0 c - regularizedReducedAction I g T α 0 c| ≤ ε := by
  let p := α c
  obtain ⟨l, hl, R, hRball, hsrc, hpos, hf, hreg, hkin⟩ :=
    exists_chart_ball_left_of_intervalIntegrable hc hαcont hα hαint hg
  have hl0 := hl.1
  have hlocint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume l c :=
    hαint.mono_set (by simpa only [uIcc_of_le hl.2.le, uIcc_of_le hc.1.le] using
      Icc_subset_Icc_left hl0.le)
  obtain ⟨A, hA, C, _, hbound⟩ := exists_regularizedReducedActionChartDensity_quadratic_bounds
    (hc.1.trans hc.2).le p (isCompact_closedBall _ _) hRball hg
  obtain ⟨d, hd, hdl, k, heqL, heqR, hk, hkpos, hFt⟩ :=
    hf.exists_contDiffAt_eqOn_left_eqOn_right_const_add_integral_le
      (C := C) hl.2 hε hreg hkin hlocint (convex_closedBall _ _) hpos hA.le
  let t := c - 2 * d
  have htc : t < c := by dsimp [t]; linarith
  have ht0 : 0 < t := hl0.trans hdl
  obtain ⟨α', hleft, hright, hα'cont, hα'd, hα'germ⟩ :=
    exists_eqOn_left_eventuallyEq_const_contMDiffAt_of_eqOn_extChartAt
      hl0 hdl hd hαcont hα hsrc heqL heqR hk (hkpos.mono_right hRball)
  have hnewcont := continuousOn_regularizedReducedActionDensity (hc.1.trans hc.2).le
    (fun s (hs : s ∈ Icc t c) ↦ hα'd s ⟨ht0.trans_le hs.1, hs.2⟩)
    (Icc_subset_Icc ht0.le hc.2.le) hg
  have hnewint := hnewcont.intervalIntegrable_of_Icc (μ := volume) htc.le
  obtain ⟨hα'int, herr⟩ := intervalIntegrable_and_abs_regularizedReducedAction_sub_le_of_eqOn_Icc
    ht0.le htc.le le_rfl hαint hnewint (hleft.mono (fun _ hs ↦ hs.2))
    (fun s hs ↦ by rw [le_antisymm hs.2 hs.1]; exact hright.eq_of_nhds)
  refine ⟨α', hleft ht0.le, hright, hα'cont, fun s hs ↦
    (hα'd s ⟨hs.1, hs.2.le⟩).contMDiffWithinAt, hα'int, ?_⟩
  have hnew := abs_integral_regularizedReducedActionDensity_le_of_chart htc.le
    (Icc_subset_Icc ht0.le hc.2.le) p hRball (fun s hs ↦ hk s ⟨hdl.trans_le hs.1, hs.2⟩)
    (hkpos.mono_left (Icc_subset_Icc_left hdl.le))
    (fun s hs ↦ hα'germ s ⟨hdl.trans hs.1, hs.2⟩) hnewint
      (fun s hs y hy v ↦ (hbound s hs y hy v).2)
  exact herr.trans ((add_le_add_left hnew _).trans hFt)

/-- Localize a right-hand curve and its square-integrable velocity in a chart ball. -/
private theorem exists_chart_ball_right_of_intervalIntegrable
    {β : ℝ → M} {c b : ℝ} (hc : c ∈ Ioo 0 b)
    (hβcont : ContinuousOn β (Icc c b)) (hβ : ContMDiffOn 𝓘(ℝ) I 1 β (Ioo c b))
    (hβint : IntervalIntegrable (regularizedReducedActionDensity g T β) volume c b)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - b ^ 2) T)) :
    let e := extChartAt I (β c)
    let f := e ∘ β
    ∃ u ∈ Ioo c b, ∃ R : ℝ,
      Metric.closedBall (e (β c)) R ⊆ e.target ∧ MapsTo β (Icc c u) e.source ∧
      MapsTo f (Icc c u) (Metric.closedBall (e (β c)) R) ∧
      ContinuousOn f (Icc c u) ∧ ContDiffOn ℝ 1 f (Ioo c u) ∧
      IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume c u := by
  let p := β c
  let e := extChartAt I p
  obtain ⟨r, hr, hrI, R, _, hRball, hsrc', hpos'⟩ :=
    (hβcont c ⟨le_rfl, hc.2.le⟩).exists_closedBall_mapsTo_extChartAt (I := I) (Iio_mem_nhds hc.2)
  let u := c + r
  have hu : c < u := by dsimp [u]; linarith
  rw [Real.closedBall_eq_Icc] at hrI hsrc' hpos'
  have hub : u < b := hrI ⟨by linarith, le_rfl⟩
  have hsub : Icc c u ⊆ Icc (c - r) (c + r) ∩ Icc c b := fun s hs ↦
    ⟨⟨by linarith [hs.1], hs.2⟩, hs.1, hs.2.trans hub.le⟩
  have hsrc : MapsTo β (Icc c u) e.source := hsrc'.mono_left hsub
  have hpos := hpos'.mono_left hsub
  have hlocint : IntervalIntegrable (regularizedReducedActionDensity g T β) volume c u :=
    hβint.mono_set (by simpa only [uIcc_of_le hu.le, uIcc_of_le hc.2.le] using
      Icc_subset_Icc_right hub.le)
  obtain ⟨hf, hreg, hkin⟩ :=
    continuousOn_and_contDiffOn_and_intervalIntegrable_sq_norm_deriv_extChartAt_comp
      hc.1.le hu.le hub.le p (hβcont.mono (Icc_subset_Icc_right hub.le))
      (hβ.mono (Ioo_subset_Ioo_right hub.le)) hlocint hg (isCompact_closedBall _ _) hRball hsrc hpos
  exact ⟨u, ⟨hu, hub⟩, R, hRball, hsrc, hpos, hf, hreg, hkin⟩

/-- Make a finite-action piece constant near its left endpoint, changing its action by
arbitrarily little. -/
private theorem exists_const_near_left_abs_action_sub_le
    {β : ℝ → M} {c b ε : ℝ} (hc : c ∈ Ioo 0 b) (hε : 0 < ε)
    (hβcont : ContinuousOn β (Icc c b)) (hβ : ContMDiffOn 𝓘(ℝ) I 1 β (Ioo c b))
    (hβint : IntervalIntegrable (regularizedReducedActionDensity g T β) volume c b)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - b ^ 2) T)) :
    ∃ β', β' b = β b ∧ β' =ᶠ[𝓝 c] (fun _ ↦ β c) ∧ ContinuousOn β' (Icc c b) ∧
      ContMDiffOn 𝓘(ℝ) I 1 β' (Ioo c b) ∧
      IntervalIntegrable (regularizedReducedActionDensity g T β') volume c b ∧
      |regularizedReducedAction I g T β' c b - regularizedReducedAction I g T β c b| ≤ ε := by
  obtain ⟨u, hu, R, hRball, hsrc, hpos, hf, hreg, hkin⟩ :=
    exists_chart_ball_right_of_intervalIntegrable hc hβcont hβ hβint hg
  have hb : 0 ≤ b := (hc.1.trans hc.2).le
  obtain ⟨A, hA, C, _, hbound⟩ := exists_regularizedReducedActionChartDensity_quadratic_bounds
    hb (β c) (isCompact_closedBall _ _) hRball hg
  have hlocint : IntervalIntegrable (regularizedReducedActionDensity g T β) volume c u :=
    hβint.mono_set (by simpa only [uIcc_of_le hu.1.le, uIcc_of_le hc.2.le] using
      Icc_subset_Icc_right hu.2.le)
  obtain ⟨d, hd, hdu, k, heqL, heqR, hk, hkpos, hsmall⟩ :=
    hf.exists_contDiffAt_eqOn_left_const_eqOn_right_add_integral_le
      (C := C) hu.1 hε hreg hkin hlocint (convex_closedBall _ _) hpos hA.le
  let t := c + 2 * d
  have hct : c < t := by dsimp [t]; linarith
  have htb : t < b := hdu.trans hu.2
  obtain ⟨β', hright, hleft, hβ'cont, hβ'd, hgerm⟩ :=
    exists_eqOn_right_eventuallyEq_const_contMDiffAt_of_eqOn_extChartAt
      hd hdu hu.2 hβcont hβ hsrc heqL heqR hk (hkpos.mono_right hRball)
  have hslab := Icc_subset_Icc hc.1.le htb.le
  have hnewcont := continuousOn_regularizedReducedActionDensity hb
    (fun s (hs : s ∈ Icc c t) ↦ hβ'd s ⟨hs.1, hs.2.trans_lt htb⟩) hslab hg
  have hnewint := hnewcont.intervalIntegrable_of_Icc (μ := volume) hct.le
  obtain ⟨hint, haction⟩ := intervalIntegrable_and_abs_regularizedReducedAction_sub_le_of_eqOn_Icc
    le_rfl hct.le htb.le hβint hnewint
    (fun s hs ↦ by rw [le_antisymm hs.2 hs.1]; exact hleft.eq_of_nhds)
    (hright.mono (fun _ hs ↦ hs.1))
  have htail := abs_integral_regularizedReducedActionDensity_le_of_chart hct.le hslab (β c) hRball
    (fun s hs ↦ hk s ⟨hs.1, hs.2.trans_lt hdu⟩) (hkpos.mono_left (Icc_subset_Icc_right hdu.le))
    (fun s hs ↦ hgerm s ⟨hs.1, hs.2.trans hdu⟩) hnewint (fun s hs y hy v ↦ (hbound s hs y hy v).2)
  exact ⟨β', hright htb.le, hleft, hβ'cont,
    fun s hs ↦ (hβ'd s ⟨hs.1.le, hs.2⟩).contMDiffWithinAt, hint,
    haction.trans ((add_le_add_left htail _).trans hsmall)⟩
omit [I.Boundaryless] in
/-- Two pieces with the same constant germ at their meeting time give an admissible
path by joining them at that time. Its action is the sum of the two actions. -/
private theorem exists_isReducedActionPath_action_eq_add_of_eventuallyEq_const
    {α β : ℝ → M} {c b : ℝ} {p : M} (hc : c ∈ Ioo 0 b)
    (ha : α =ᶠ[𝓝 c] fun _ ↦ p) (hb : β =ᶠ[𝓝 c] fun _ ↦ p)
    (hαcont : ContinuousOn α (Icc 0 c)) (hβcont : ContinuousOn β (Icc c b))
    (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo 0 c)) (hβ : ContMDiffOn 𝓘(ℝ) I 1 β (Ioo c b))
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume 0 c)
    (hβint : IntervalIntegrable (regularizedReducedActionDensity g T β) volume c b) :
    ∃ γ, IsReducedActionPath I g T b (α 0) (β b) γ ∧
      regularizedReducedAction I g T γ 0 b =
        regularizedReducedAction I g T α 0 c + regularizedReducedAction I g T β c b := by
  let γ : ℝ → M := fun s ↦ if s < c then α s else β s
  have hleft : EqOn γ α (Icc 0 c) := by
    intro s hs
    rcases hs.2.lt_or_eq with h | rfl
    · simp [γ, h]
    · simpa [γ] using hb.eq_of_nhds.trans ha.eq_of_nhds.symm
  have hright : EqOn γ β (Icc c b) := fun s hs ↦ by simp [γ, hs.1.not_gt]
  have hcont := (hαcont.congr hleft).union_of_isClosed (hβcont.congr hright)
    isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc hc.1.le hc.2.le] at hcont
  have hdiff : ContMDiffOn 𝓘(ℝ) I 1 γ (Ioo 0 b) := by
    intro s hs
    apply ContMDiffAt.contMDiffWithinAt
    rcases lt_trichotomy s c with h | rfl | h
    · exact (hα.contMDiffAt (Ioo_mem_nhds hs.1 h)).congr_of_eventuallyEq
        (hleft.eventuallyEq_of_mem (Icc_mem_nhds hs.1 h))
    · have hγ : γ =ᶠ[𝓝 s] fun _ ↦ p := by
        filter_upwards [ha, hb] with t ht ht'
        simp [γ, ht, ht']
      exact contMDiffAt_const.congr_of_eventuallyEq hγ
    · exact (hβ.contMDiffAt (Ioo_mem_nhds h hs.2)).congr_of_eventuallyEq
        (hright.eventuallyEq_of_mem (Icc_mem_nhds h hs.2))
  have hleft' : EqOn γ α (uIcc 0 c) := uIcc_of_le hc.1.le ▸ hleft
  have hright' : EqOn γ β (uIcc c b) := uIcc_of_le hc.2.le ▸ hright
  have hL := hαint.regularizedReducedActionDensity_congr_uIcc hleft'.symm
  have hR := hβint.regularizedReducedActionDensity_congr_uIcc hright'.symm
  refine ⟨γ, ⟨(hc.1.trans hc.2).le, hleft ⟨le_rfl, hc.1.le⟩,
    hright ⟨hc.2.le, le_rfl⟩, hcont, hdiff, hL.trans hR⟩, ?_⟩
  rw [← hleft'.regularizedReducedAction_congr_uIcc (g := g) (T := T),
    ← hright'.regularizedReducedAction_congr_uIcc (g := g) (T := T)]
  simp only [regularizedReducedAction_def]
  exact (intervalIntegral.integral_add_adjacent_intervals hL hR).symm

/-- Meeting finite-action curve pieces can be joined to give an admissible path with
arbitrarily small absolute action error. Differentiability is needed only in the
interior of each piece. -/
theorem exists_isReducedActionPath_abs_regularizedReducedAction_sub_add_le
    {α β : ℝ → M} {c b ε : ℝ} (hc : c ∈ Ioo 0 b) (hε : 0 < ε) (heq : α c = β c)
    (hαcont : ContinuousOn α (Icc 0 c)) (hβcont : ContinuousOn β (Icc c b))
    (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo 0 c)) (hβ : ContMDiffOn 𝓘(ℝ) I 1 β (Ioo c b))
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume 0 c)
    (hβint : IntervalIntegrable (regularizedReducedActionDensity g T β) volume c b)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - b ^ 2) T)) :
    ∃ γ, IsReducedActionPath I g T b (α 0) (β b) γ ∧
      |regularizedReducedAction I g T γ 0 b -
        (regularizedReducedAction I g T α 0 c + regularizedReducedAction I g T β c b)| ≤ ε := by
  have hε' : 0 < ε / 2 := half_pos hε
  obtain ⟨α', ha0, hac, hα'cont, hα', hα'int, hαerr⟩ :=
    exists_const_near_right_abs_action_sub_le hc hε' hαcont hα hαint hg
  obtain ⟨β', hbb, hbc, hβ'cont, hβ', hβ'int, hβerr⟩ :=
    exists_const_near_left_abs_action_sub_le hc hε' hβcont hβ hβint hg
  obtain ⟨γ, hγ, haction⟩ := exists_isReducedActionPath_action_eq_add_of_eventuallyEq_const
    hc hac (heq.symm ▸ hbc) hα'cont hβ'cont hα' hβ' hα'int hβ'int
  refine ⟨γ, ha0 ▸ hbb ▸ hγ, ?_⟩
  rw [haction, add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hαerr hβerr).trans_eq (add_halves ε))

/-- Reduced distance is bounded above by the normalized sum of the actions of two meeting
finite-action curve pieces. -/
theorem reducedDistance_le_regularizedReducedAction_add_div {α β : ℝ → M} {c τ : ℝ}
    (hc : c ∈ Ioo 0 (Real.sqrt τ)) (heq : α c = β c)
    (hαcont : ContinuousOn α (Icc 0 c)) (hβcont : ContinuousOn β (Icc c (Real.sqrt τ)))
    (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo 0 c))
    (hβ : ContMDiffOn 𝓘(ℝ) I 1 β (Ioo c (Real.sqrt τ)))
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume 0 c)
    (hβint : IntervalIntegrable (regularizedReducedActionDensity g T β) volume c (Real.sqrt τ))
    (hg : IsSmoothMetricFamilyOn g (Icc (T - τ) T)) (hslab : Icc (T - τ) T ⊆ S) :
    reducedDistance I g S T (α 0) (β (Real.sqrt τ)) τ ≤
      (((regularizedReducedAction I g T α 0 c +
        regularizedReducedAction I g T β c (Real.sqrt τ)) / (2 * Real.sqrt τ) : ℝ) : EReal) := by
  have hτ := Real.sqrt_pos.mp (hc.1.trans hc.2)
  let b := Real.sqrt τ
  let B := regularizedReducedAction I g T α 0 c + regularizedReducedAction I g T β c b
  have hb : 0 < 2 * b := mul_pos two_pos (Real.sqrt_pos.mpr hτ)
  apply EReal.le_of_forall_lt_ratCast_imp_le
  intro q hq
  have hq' : B / (2 * b) < (q : ℝ) := EReal.coe_lt_coe_iff.mp hq
  let ε := (q : ℝ) * (2 * b) - B
  have hε : 0 < ε := sub_pos.mpr ((div_lt_iff₀ hb).mp hq')
  have hg' : IsSmoothMetricFamilyOn g (Icc (T - b ^ 2) T) := by
    simpa only [b, Real.sq_sqrt hτ.le] using hg
  obtain ⟨γ, hγ, haction⟩ :=
    exists_isReducedActionPath_abs_regularizedReducedAction_sub_add_le
      hc hε heq hαcont hβcont hα hβ hαint hβint hg'
  refine (hγ.reducedDistance_le hτ hslab).trans (EReal.coe_le_coe_iff.mpr ?_)
  apply (div_le_iff₀ hb).mpr
  have h := (abs_le.mp haction).2
  dsimp only [ε] at h
  linarith only [h]

end TauCeti.Manifold
