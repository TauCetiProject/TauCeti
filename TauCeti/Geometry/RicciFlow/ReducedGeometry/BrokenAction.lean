/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
import TauCeti.Analysis.Calculus.ContDiff.SmoothJoin
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.ContMDiff.SmoothJoin
import TauCeti.Geometry.Manifold.ExtChartAt.MapsTo
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.Density
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Order.NeighborhoodBasis

/-!
# Comparing reduced distance with broken actions

Two admissible pieces with a shared constant germ at the meeting time join to an admissible
path whose action is exactly the sum of the two actions.

Two meeting finite-action pieces (pieces with interval-integrable square-time action densities)
that are continuous on their closed intervals and `C¹` in their interiors can be joined with
arbitrarily small action error when the metric and scalar curvature are jointly continuous
on the backward time slab. If this slab lies in the time domain, the normalized
sum of the two actions bounds reduced distance from above.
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

/-- Restrict a curve with integrable action density near the right endpoint to a coordinate
ball inside the prescribed neighbourhood. -/
private theorem exists_chart_ball_of_intervalIntegrable
    {α : ℝ → M} {a c b δ : ℝ} (hac : a < c) (hδ : 0 < δ)
    (hslab : Icc a c ⊆ Icc (-b) b)
    (hαcont : ContinuousOn α (Icc a c)) (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo a c))
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume a c)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - b ^ 2) T))
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - b ^ 2) T ×ˢ univ)) :
    let e := extChartAt I (α c)
    let f := e ∘ α
    ∃ l ∈ Ioo a c, ∃ R : ℝ, c - δ ≤ l ∧
      Metric.closedBall (e (α c)) R ⊆ e.target ∧ MapsTo α (Icc l c) e.source ∧
      MapsTo f (Icc l c) (Metric.closedBall (e (α c)) R) ∧
      ContinuousOn f (Icc l c) ∧ ContDiffOn ℝ 1 f (Ioo l c) ∧
      IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume l c ∧
      IntervalIntegrable (regularizedReducedActionDensity g T α) volume l c ∧
      ∃ A > (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Icc (-b) b,
        ∀ y ∈ Metric.closedBall (e (α c)) R, ∀ v : E,
        |regularizedReducedActionChartDensity g T (α c) (s, y, v)| ≤ A * ‖v‖ ^ 2 + C := by
  let p := α c
  let e := extChartAt I p
  obtain ⟨r, hr, R, _, hRball, hsrc', hpos'⟩ :=
    (hαcont c (right_mem_Icc.2 hac.le)).exists_closedBall_mapsTo_extChartAt
      (I := I) BoundarylessManifold.isInteriorPoint
  let l := max (c - r) (max ((a + c) / 2) (c - δ))
  have hl : l ∈ Ioo a c :=
    ⟨(by linarith : a < (a + c) / 2).trans_le
      ((le_max_left _ _).trans (le_max_right _ _)),
      max_lt (by linarith) (max_lt (by linarith) (sub_lt_self _ hδ))⟩
  have hδl : c - δ ≤ l := (le_max_right _ _).trans (le_max_right _ _)
  have hsub : Icc l c ⊆ Icc a c := Icc_subset_Icc_left hl.1.le
  rw [Real.closedBall_eq_Icc] at hsrc' hpos'
  have hlocal : Icc l c ⊆ Icc (c - r) (c + r) ∩ Icc a c :=
    fun _ hs ↦ ⟨Icc_subset_Icc (le_max_left _ _) (by linarith) hs, hsub hs⟩
  have hsrc : MapsTo α (Icc l c) e.source := hsrc'.mono_left hlocal
  have hlocint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume l c :=
    hαint.mono_set (by simpa only [uIcc_of_le hl.2.le, uIcc_of_le hac.le] using hsub)
  have hpos := hpos'.mono_left hlocal
  have hK := isCompact_closedBall (e p) R
  have hcont := hαcont.mono hsub
  have hf := (continuousOn_extChartAt p).comp hcont hsrc
  have hreg := (hα.mono (Ioo_subset_Ioo_left hl.1.le)).contDiffOn_extChartAt_comp
    (hsrc.mono_left Ioo_subset_Icc_self)
  obtain ⟨A, hA, C, _, hbound⟩ := exists_regularizedReducedActionChartDensity_quadratic_bounds
    p hK hRball hg hR
  have hkin : IntervalIntegrable (fun s ↦ ‖deriv (e ∘ α) s‖ ^ 2) volume l c :=
    intervalIntegrable_norm_deriv_sq_extChartAt_comp
      (by simpa only [uIcc_of_le hl.2.le] using hsub.trans hslab) p
      (by simpa only [uIcc_of_le hl.2.le] using hcont) hlocint hg hR
      (by simpa only [uIcc_of_le hl.2.le] using hsrc)
  exact ⟨l, hl, R, hδl, hRball, hsrc, hpos, hf, hreg, hkin, hlocint,
    A, hA, C, fun s hs y hy v ↦ (hbound s hs y hy v).2⟩

omit [I.Boundaryless] in
/-- Bound the action change when a modification takes place on one closed subinterval. -/
private theorem intervalIntegrable_and_abs_action_sub_le_of_chart_splice
    {α α' : ℝ → M} {k : ℝ → E} {a t c b A C ε : ℝ} {p : M} {K : Set E}
    (hat : a ≤ t) (htc : t ≤ c)
    (hslab : Icc t c ⊆ Icc (-b) b)
    (hK : K ⊆ (extChartAt I p).target)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - b ^ 2) T))
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - b ^ 2) T ×ˢ univ))
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume a c)
    (hleft : EqOn α' α (Ioo a t))
    (hα'd : ∀ s ∈ Icc t c, ContMDiffAt 𝓘(ℝ) I 1 α' s)
    (hk : ContDiffOn ℝ 1 k (Icc t c)) (hkpos : MapsTo k (Icc t c) K)
    (hgerm : ∀ s ∈ Ioo t c, α' =ᶠ[𝓝 s] (extChartAt I p).symm ∘ k)
    (hbound : ∀ s ∈ Icc (-b) b, ∀ y ∈ K, ∀ v : E,
      |regularizedReducedActionChartDensity g T p (s, y, v)| ≤ A * ‖v‖ ^ 2 + C)
    (hsmall : (A * (∫ s in t..c, ‖deriv k s‖ ^ 2) + C * (c - t)) +
      (∫ s in t..c, |regularizedReducedActionDensity g T α s|) ≤ ε) :
    IntervalIntegrable (regularizedReducedActionDensity g T α') volume a c ∧
      |regularizedReducedAction I g T α' a c - regularizedReducedAction I g T α a c| ≤ ε := by
  have htime := (Real.mapsTo_sub_sq_Icc_neg_self (T := T) (b := b)).mono_left hslab
  have hnewcont := continuousOn_regularizedReducedActionDensity hg htime hα'd hR
  have hnewint := hnewcont.intervalIntegrable_of_Icc (μ := volume) htc
  obtain ⟨hint, herr⟩ := intervalIntegrable_and_abs_regularizedReducedAction_sub_le_of_eqOn_Ioo
    hat htc le_rfl hαint hnewint hleft (by simp)
  have hks : ContDiffOn ℝ 1 k (uIcc t c) := by simpa only [uIcc_of_le htc] using hk
  have hki := hks.intervalIntegrable_comp_deriv le_rfl (continuous_norm.pow 2) (μ := volume)
  have hmajor := abs_integral_regularizedReducedActionDensity_le_of_chart htc p hki
    (fun s hs ↦ hK (hkpos (Ioo_subset_Icc_self hs))) hgerm
    (fun s hs ↦ hbound s (hslab (Ioo_subset_Icc_self hs)) (k s)
      (hkpos (Ioo_subset_Icc_self hs)) (deriv k s))
  exact ⟨hint, herr.trans ((add_le_add_left hmajor _).trans hsmall)⟩

/-- Budget formed from the squared speed, width and absolute density of a terminal splice. -/
private def spliceBudget (A C : ℝ) (w v : ℝ → ℝ) (c t : ℝ) : ℝ :=
  A * (∫ s in t..c, w s) + C * (c - t) + ∫ s in t..c, |v s|

/-- A terminal splice can be chosen with arbitrarily small budget. -/
private theorem exists_spliceBudget_lt {a c A C ε : ℝ} {w v : ℝ → ℝ}
    (hac : a < c) (hε : 0 < ε)
    (hw : IntervalIntegrable w volume a c) (hv : IntervalIntegrable v volume a c) :
    ∃ t ∈ Ioo a c, spliceBudget A C w v c t < ε := by
  have hcont : ContinuousOn (spliceBudget A C w v c) (Icc a c) := by
    rw [← uIcc_of_le hac.le]
    have hwidth : ContinuousOn (fun t : ℝ ↦ C * (c - t)) (uIcc a c) := by fun_prop
    have hw' : IntegrableOn w (uIcc a c) := (intervalIntegrable_iff' (by finiteness)).mp hw
    have hv' : IntegrableOn (fun s ↦ |v s|) (uIcc a c) :=
      (intervalIntegrable_iff' (by finiteness)).mp hv.abs
    exact (((intervalIntegral.continuousOn_primitive_interval_left hw').const_mul A).add
      hwidth).add (intervalIntegral.continuousOn_primitive_interval_left hv')
  have hsmall : spliceBudget A C w v c c < ε := by simpa [spliceBudget] using hε
  have hleft := (hcont c (right_mem_Icc.2 hac.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hac)
  exact (Filter.Tendsto.eventually_lt_const hsmall hleft).exists_mem_Ioo_left hac

/-- Make a finite-action piece constant near its right endpoint, changing its action by
arbitrarily little. -/
private theorem exists_const_near_right_abs_action_sub_le
    {α : ℝ → M} {a c b ε δ : ℝ} (hac : a < c) (hε : 0 < ε) (hδ : 0 < δ)
    (hslab : Icc a c ⊆ Icc (-b) b)
    (hαcont : ContinuousOn α (Icc a c)) (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo a c))
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume a c)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - b ^ 2) T))
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - b ^ 2) T ×ˢ univ)) :
    ∃ α', α' a = α a ∧ EqOn α' α (Iic (c - δ)) ∧
      α' =ᶠ[𝓝 c] (fun _ ↦ α c) ∧ ContinuousOn α' (Icc a c) ∧
      ContMDiffOn 𝓘(ℝ) I 1 α' (Ioo a c) ∧
      IntervalIntegrable (regularizedReducedActionDensity g T α') volume a c ∧
      |regularizedReducedAction I g T α' a c - regularizedReducedAction I g T α a c| ≤ ε := by
  let p := α c
  obtain ⟨l, hl', R, hδl, hRball, hsrc, hpos, hf, hreg, hkin, hlocint,
    A, hA, C, hbound⟩ := exists_chart_ball_of_intervalIntegrable
      hac hδ hslab hαcont hα hαint hg hR
  have hf' := hf.mono Ioc_subset_Icc_self
  obtain ⟨B, _, hsplice⟩ :=
    hf'.exists_contDiffAt_eqOn_left_eqOn_right_const_of_intervalIntegrable_norm_deriv_sq
      le_rfl hreg hkin
  let w := fun s ↦ ‖deriv (extChartAt I p ∘ α) s‖ ^ 2
  let v := regularizedReducedActionDensity g T α
  obtain ⟨x, hx, hFx⟩ := exists_spliceBudget_lt (A := A * B) (C := C)
    hl'.2 hε (w := w) (v := v) hkin hlocint
  let d := (c - x) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hx.2)
  let t := c - 2 * d
  have htx : t = x := by dsimp [t, d]; ring
  have hdl : l < t := htx.symm ▸ hx.1
  obtain ⟨k, heqL, heqR, hk, hkseg, henergy⟩ := hsplice d hd hdl
  have hkpos : MapsTo k (Icc l c) (Metric.closedBall (extChartAt I p p) R) := fun s hs ↦
    (convex_closedBall _ _).segment_subset (hpos hs) (hpos (right_mem_Icc.2 hl'.2.le)) (hkseg s)
  have htc : t < c := by dsimp [t]; linarith
  have hat : a < t := hl'.1.trans hdl
  have hFt : A * (∫ s in t..c, ‖deriv k s‖ ^ 2) + C * (c - t) +
      (∫ s in t..c, |v s|) ≤ ε := by
    refine (add_le_add_left
      (add_le_add_left (mul_le_mul_of_nonneg_left henergy hA.le) _) _).trans ?_
    have htbound : spliceBudget (A * B) C w v c t ≤ ε := by simpa only [htx] using hFx.le
    simpa only [spliceBudget, w, p, mul_assoc] using htbound
  obtain ⟨α', hleft, hright, hα'cont, hα'd, hα'germ⟩ :=
    exists_eqOn_left_eventuallyEq_const_contMDiffAt_of_eqOn_extChartAt
      hat hdl htc (hαcont a (left_mem_Icc.2 hac.le)) (hα.mono (Ioo_subset_Ioo_right htc.le))
      (hsrc.mono_left (Icc_subset_Icc_right htc.le))
      (heqL.mono fun _ hs ↦ hs.2) (heqR.eventuallyEq_of_mem (Ici_mem_nhds (sub_lt_self c hd)))
      (fun s hs ↦ hk s ⟨hs.1, hs.2.le⟩) (hkpos.mono Ioo_subset_Icc_self hRball)
  obtain ⟨hα'int, herr⟩ := intervalIntegrable_and_abs_action_sub_le_of_chart_splice
    (p := p) hat.le htc.le ((Icc_subset_Icc_left hat.le).trans hslab) hRball
    hg hR hαint (hleft.mono fun _ hs ↦ hs.2.le)
    (fun s hs ↦ hα'd s ⟨hat.trans_le hs.1, hs.2⟩)
    (fun s hs ↦ (hk s ⟨hdl.trans_le hs.1, hs.2⟩).contDiffWithinAt)
    (hkpos.mono_left (Icc_subset_Icc_left hdl.le))
    (fun s hs ↦ hα'germ s ⟨hdl.trans hs.1, hs.2⟩) hbound hFt
  exact ⟨α', hleft hat.le, hleft.mono (Iic_subset_Iic.mpr (hδl.trans hdl.le)), hright, hα'cont,
    fun s hs ↦ (hα'd s ⟨hs.1, hs.2.le⟩).contMDiffWithinAt, hα'int, herr⟩

/-- Make a finite-action piece constant near its left endpoint, changing its action by
arbitrarily little. -/
private theorem exists_const_near_left_abs_action_sub_le
    {β : ℝ → M} {c b ε δ : ℝ} (hc : c ∈ Ioo 0 b) (hε : 0 < ε) (hδ : 0 < δ)
    (hβcont : ContinuousOn β (Icc c b)) (hβ : ContMDiffOn 𝓘(ℝ) I 1 β (Ioo c b))
    (hβint : IntervalIntegrable (regularizedReducedActionDensity g T β) volume c b)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - b ^ 2) T))
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - b ^ 2) T ×ˢ univ)) :
    ∃ β', β' b = β b ∧ EqOn β' β (Ici (c + δ)) ∧
      β' =ᶠ[𝓝 c] (fun _ ↦ β c) ∧ ContinuousOn β' (Icc c b) ∧
      ContMDiffOn 𝓘(ℝ) I 1 β' (Ioo c b) ∧
      IntervalIntegrable (regularizedReducedActionDensity g T β') volume c b ∧
      |regularizedReducedAction I g T β' c b - regularizedReducedAction I g T β c b| ≤ ε := by
  let γ := fun s ↦ β (-s)
  have hneg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun s : ℝ ↦ -s) :=
    (contDiff_id.neg : ContDiff ℝ 1 (fun s : ℝ ↦ -s)).contMDiff
  have hcont : ContinuousOn γ (Icc (-b) (-c)) :=
    hβcont.comp continuous_neg.continuousOn fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hreg : ContMDiffOn 𝓘(ℝ) I 1 γ (Ioo (-b) (-c)) :=
    hβ.comp hneg.contMDiffOn fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hint : IntervalIntegrable (regularizedReducedActionDensity g T γ) volume (-b) (-c) := by
    simpa only [γ, intervalIntegrable_regularizedReducedActionDensity_comp_neg_iff, neg_neg]
      using hβint
  obtain ⟨γ', hleft, hagree, hright, hγ'cont, hγ', hint', herr⟩ :=
    exists_const_near_right_abs_action_sub_le (neg_lt_neg hc.2) hε hδ
      (Icc_subset_Icc_right ((neg_nonpos.mpr hc.1.le).trans (hc.1.trans hc.2).le))
      hcont hreg hint hg hR
  refine ⟨fun s ↦ γ' (-s), by simpa [γ] using hleft, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : -s ∈ Iic (-c - δ) := mem_Iic.mpr (by linarith [mem_Ici.mp hs])
    simpa only [γ, neg_neg] using hagree hs'
  · simpa only [γ, Function.comp_def, neg_neg] using hright.comp_tendsto
      (continuous_neg.continuousAt (x := c)).tendsto
  · exact hγ'cont.comp continuous_neg.continuousOn fun s hs ↦ ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
  · exact hγ'.comp hneg.contMDiffOn fun s hs ↦ ⟨neg_lt_neg hs.2, neg_lt_neg hs.1⟩
  · apply (intervalIntegrable_regularizedReducedActionDensity_comp_neg_iff γ').mpr
    exact hint'
  · simpa only [γ, regularizedReducedAction_comp_neg, neg_neg] using herr

omit [I.Boundaryless] in
/-- Two pieces with the same constant germ at their meeting time give an admissible
path by joining them at that time. Its action is the sum of the two actions. -/
theorem exists_isReducedActionPath_regularizedReducedAction_eq_add_of_eventuallyEq_const
    {α β : ℝ → M} {c b : ℝ} {p : M} (hc : c ∈ Ioo 0 b)
    (ha : α =ᶠ[𝓝 c] fun _ ↦ p) (hb : β =ᶠ[𝓝 c] fun _ ↦ p)
    (hαcont : ContinuousOn α (Icc 0 c)) (hβcont : ContinuousOn β (Icc c b))
    (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo 0 c)) (hβ : ContMDiffOn 𝓘(ℝ) I 1 β (Ioo c b))
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume 0 c)
    (hβint : IntervalIntegrable (regularizedReducedActionDensity g T β) volume c b) :
    ∃ γ, IsReducedActionPath I g T b (α 0) (β b) γ ∧
      EqOn γ α (Icc 0 c) ∧ EqOn γ β (Icc c b) ∧ γ =ᶠ[𝓝 c] (fun _ ↦ p) ∧
      regularizedReducedAction I g T γ 0 b =
        regularizedReducedAction I g T α 0 c + regularizedReducedAction I g T β c b := by
  let γ := (Iic c).piecewise α β
  have hjoin := ha.eq_of_nhds.trans hb.eq_of_nhds.symm
  have hleft : EqOn γ α (Icc 0 c) := fun s hs ↦ by simp [γ, hs.2]
  have hright : EqOn γ β (Icc c b) := by
    intro s hs
    rcases hs.1.lt_or_eq with h | rfl
    · simp [γ, h.not_ge]
    · simpa [γ] using hjoin
  have hcont := hαcont.piecewise_Iic_Icc hβcont (fun _ ↦ hjoin)
  have hγconst : γ =ᶠ[𝓝 c] fun _ ↦ p := by
    filter_upwards [ha, hb] with t ht ht'
    by_cases h : t ≤ c
    · simp [γ, h, ht]
    · simp [γ, h, ht']
  have hdiff : ContMDiffOn 𝓘(ℝ) I 1 γ (Ioo 0 b) := by
    intro s hs
    apply ContMDiffAt.contMDiffWithinAt
    rcases lt_trichotomy s c with h | rfl | h
    · exact (hα.contMDiffAt (Ioo_mem_nhds hs.1 h)).congr_of_eventuallyEq
        (hleft.eventuallyEq_of_mem (Icc_mem_nhds hs.1 h))
    · exact contMDiffAt_const.congr_of_eventuallyEq hγconst
    · exact (hβ.contMDiffAt (Ioo_mem_nhds h hs.2)).congr_of_eventuallyEq
        (hright.eventuallyEq_of_mem (Icc_mem_nhds h hs.2))
  have hleft' : EqOn γ α (uIoo 0 c) := uIoo_of_le hc.1.le ▸ hleft.mono Ioo_subset_Icc_self
  have hright' : EqOn γ β (uIoo c b) := uIoo_of_le hc.2.le ▸ hright.mono Ioo_subset_Icc_self
  have hL := hαint.regularizedReducedActionDensity_congr_uIoo hleft'.symm
  have hR := hβint.regularizedReducedActionDensity_congr_uIoo hright'.symm
  refine ⟨γ, ⟨(hc.1.trans hc.2).le, hleft ⟨le_rfl, hc.1.le⟩,
    hright ⟨hc.2.le, le_rfl⟩, hcont, hdiff, hL.trans hR⟩, hleft, hright, hγconst, ?_⟩
  rw [← hleft'.regularizedReducedAction_congr_uIoo (g := g) (T := T),
    ← hright'.regularizedReducedAction_congr_uIoo (g := g) (T := T)]
  exact (hL.regularizedReducedAction_add_adjacent_intervals hR).symm

/-- Two meeting pieces with interval-integrable square-time action densities, continuous on
their closed intervals and `C¹` in their interiors, can be joined with arbitrarily small
absolute action error. The path agrees with both pieces outside the prescribed neighbourhood
of the join and is constant near the join. -/
theorem exists_isReducedActionPath_abs_regularizedReducedAction_sub_add_le
    {α β : ℝ → M} {c b ε δ : ℝ} (hc : c ∈ Ioo 0 b) (hε : 0 < ε) (hδ : 0 < δ)
    (heq : α c = β c)
    (hαcont : ContinuousOn α (Icc 0 c)) (hβcont : ContinuousOn β (Icc c b))
    (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo 0 c)) (hβ : ContMDiffOn 𝓘(ℝ) I 1 β (Ioo c b))
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume 0 c)
    (hβint : IntervalIntegrable (regularizedReducedActionDensity g T β) volume c b)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - b ^ 2) T))
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - b ^ 2) T ×ˢ univ)) :
    ∃ γ, IsReducedActionPath I g T b (α 0) (β b) γ ∧
      EqOn γ α (Icc 0 (c - δ)) ∧ EqOn γ β (Icc (c + δ) b) ∧ γ =ᶠ[𝓝 c] (fun _ ↦ α c) ∧
      |regularizedReducedAction I g T γ 0 b -
        (regularizedReducedAction I g T α 0 c + regularizedReducedAction I g T β c b)| ≤ ε := by
  have hε' : 0 < ε / 2 := half_pos hε
  obtain ⟨α', ha0, haeq, hac, hα'cont, hα', hα'int, hαerr⟩ :=
    exists_const_near_right_abs_action_sub_le hc.1 hε' hδ
      (Icc_subset_Icc (neg_nonpos.mpr (hc.1.trans hc.2).le) hc.2.le) hαcont hα hαint hg hR
  obtain ⟨β', hbb, hbeq, hbc, hβ'cont, hβ', hβ'int, hβerr⟩ :=
    exists_const_near_left_abs_action_sub_le hc hε' hδ hβcont hβ hβint hg hR
  obtain ⟨γ, hγ, hleft, hright, hconst, haction⟩ :=
    exists_isReducedActionPath_regularizedReducedAction_eq_add_of_eventuallyEq_const
    hc hac (heq.symm ▸ hbc) hα'cont hβ'cont hα' hβ' hα'int hβ'int
  refine ⟨γ, ha0 ▸ hbb ▸ hγ, ?_, ?_, hconst, ?_⟩
  · exact (hleft.mono (Icc_subset_Icc_right (sub_le_self _ hδ.le))).trans
      (haeq.mono fun _ hs ↦ hs.2)
  · exact (hright.mono (Icc_subset_Icc_left (le_add_of_nonneg_right hδ.le))).trans
      (hbeq.mono fun _ hs ↦ hs.1)
  rw [haction, add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hαerr hβerr).trans_eq (add_halves ε))

/-- Reduced distance is bounded above by the normalized sum of the actions of two meeting
pieces with interval-integrable square-time densities that are continuous on their closed
intervals and `C¹` in their interiors. The metric and scalar curvature must be jointly
continuous on the backward slab `[T - τ, T]`, contained in `S`. For a smooth metric family,
these hypotheses follow from `IsSmoothMetricFamilyOn.isContinuousMetricFamilyOn` and
`continuousOn_scalarCurvature_Icc`. -/
theorem reducedDistance_le_regularizedReducedAction_add_div {α β : ℝ → M} {c τ : ℝ}
    (hc : c ∈ Ioo 0 (Real.sqrt τ)) (heq : α c = β c)
    (hαcont : ContinuousOn α (Icc 0 c)) (hβcont : ContinuousOn β (Icc c (Real.sqrt τ)))
    (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo 0 c))
    (hβ : ContMDiffOn 𝓘(ℝ) I 1 β (Ioo c (Real.sqrt τ)))
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume 0 c)
    (hβint : IntervalIntegrable (regularizedReducedActionDensity g T β) volume c (Real.sqrt τ))
    (hg : IsContinuousMetricFamilyOn g (Icc (T - τ) T))
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc (T - τ) T ×ˢ univ))
    (hslab : Icc (T - τ) T ⊆ S) :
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
  have hg' : IsContinuousMetricFamilyOn g (Icc (T - b ^ 2) T) := by
    simpa only [b, Real.sq_sqrt hτ.le] using hg
  have hR' : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - b ^ 2) T ×ˢ univ) := by
    simpa only [b, Real.sq_sqrt hτ.le] using hR
  obtain ⟨γ, hγ, _, _, _, haction⟩ :=
    exists_isReducedActionPath_abs_regularizedReducedAction_sub_add_le
      hc hε one_pos heq hαcont hβcont hα hβ hαint hβint hg' hR'
  refine (hγ.reducedDistance_le hτ hslab).trans (EReal.coe_le_coe_iff.mpr ?_)
  apply (div_le_iff₀ hb).mpr
  have h := (abs_le.mp haction).2
  dsimp only [ε] at h
  linarith only [h]

end TauCeti.Manifold
