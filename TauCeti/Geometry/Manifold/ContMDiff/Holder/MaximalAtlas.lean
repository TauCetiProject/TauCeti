/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiff.Holder.Comp.PositiveOrder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Local Hölder regularity in atlas charts

`TauCeti.contMDiffHolderAt_iff_of_mem_maximalAtlas` transports local `C^{k,α}`
regularity into and out of charts of class `C^{k+1}`. For `α ≤ 1`, a map continuous at the
point is locally `C^{k,α}` there exactly when its representative in any such pair of charts
is locally `C^{k,α}` at the corresponding chart point.

`TauCeti.contMDiffHolder_iff_maximalAtlas` is the global form. For `α ≤ 1` and a finite-dimensional
source model, a map is `C^{k,α}` exactly when it is continuous and, in every pair of charts `e`,
`e'` of the maximal atlases, its representative is `C^k` on the whole overlap
`e.extend I '' (e.source ∩ f ⁻¹' e'.source)` with `k`th derivative `α`-Hölder on every compact
subset of the overlap. Derivatives are taken within the overlap, and boundary and corners are
allowed. The passage from Hölder bounds near each point to a bound on a compact set is the Lebesgue
number argument `IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter`.
-/

public section

open IsManifold Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {k : ℕ} {α : ℝ≥0} {f : M → N} {x : M}
  {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N H'}

/-- For `α ≤ 1`, local `C^{k,α}` regularity at `x` is equivalent to local `C^{k,α}`
regularity of the map in any pair of `C^{k+1}` charts containing `x` and `f x`.
The chart ranges are regarded as open subsets of the model spaces. The chart test also requires
continuity of `f` at `x`, since a chart's values outside its source do not determine `f`. -/
theorem contMDiffHolderAt_iff_of_mem_maximalAtlas (hα : α ≤ 1)
    (he : e ∈ maximalAtlas I (k + 1 : ℕ) M) (he' : e' ∈ maximalAtlas J (k + 1 : ℕ) N)
    (hx : x ∈ e.source) (hfx : f x ∈ e'.source) :
    ContMDiffHolderAt I J k α f x ↔
      ContinuousAt f x ∧ ContMDiffHolderAt I J k α (e' ∘ f ∘ e.symm) (e x) := by
  have hin : ContMDiffAt I I (k + 1 : ℕ) e x := contMDiffAt_of_mem_maximalAtlas he hx
  have hinv : ContMDiffAt I I (k + 1 : ℕ) e.symm (e x) :=
    contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)
  have hout : ContMDiffAt J J (k + 1 : ℕ) e' (f x) := contMDiffAt_of_mem_maximalAtlas he' hfx
  have houtv : ContMDiffAt J J (k + 1 : ℕ) e'.symm (e' (f x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas he' (e'.map_source hfx)
  constructor
  · intro hf
    refine ⟨hf.continuousAt, ?_⟩
    have hout' : ContMDiffAt J J (k + 1 : ℕ) e' ((f ∘ e.symm) (e x)) := by
      simpa only [Function.comp_apply, e.left_inv hx] using hout
    have hf' : ContMDiffHolderAt I J k α f (e.symm (e x)) := by
      simpa only [e.left_inv hx] using hf
    exact hout'.comp_contMDiffHolderAt hα (hf'.comp_contMDiffAt hα hinv)
  · rintro ⟨hc, hf⟩
    have houtv' : ContMDiffAt J J (k + 1 : ℕ) e'.symm (((e' ∘ f ∘ e.symm) ∘ e) x) := by
      simpa only [Function.comp_apply, e.left_inv hx] using houtv
    have hcomp : ContMDiffHolderAt I J k α (e'.symm ∘ ((e' ∘ f ∘ e.symm) ∘ e)) x :=
      houtv'.comp_contMDiffHolderAt hα (hf.comp_contMDiffAt hα hin)
    apply hcomp.congr_of_eventuallyEq
    have htarget : ∀ᶠ y in 𝓝 x, e'.symm (e' (f y)) = f y :=
      hc (e'.eventually_left_inverse hfx)
    filter_upwards [e.eventually_left_inverse hx, htarget] with y hy hfy
    simp only [Function.comp_apply, hy, hfy]

/-! ### The global criterion -/

/-- Two subsets of `R` that are neighbourhoods of `y` within `R` give the same iterated derivatives
within them at `y`. -/
private theorem iteratedFDerivWithin_eq_of_mem_nhdsWithin {F : E → E'} {R s t : Set E} {y : E}
    (hs : s ⊆ R) (ht : t ⊆ R) (hsy : s ∈ 𝓝[R] y) (hty : t ∈ 𝓝[R] y) :
    iteratedFDerivWithin ℝ k F s y = iteratedFDerivWithin ℝ k F t y := by
  refine iteratedFDerivWithin_congr_set ?_ k
  filter_upwards [mem_nhdsWithin_iff_eventually.mp hsy, mem_nhdsWithin_iff_eventually.mp hty]
    with w hw hw'
  exact ⟨fun h ↦ hw' (hs h), fun h ↦ hw (ht h)⟩

omit [NormedSpace ℝ E] in
/-- The points of a ball in `R` form a neighbourhood within `R` of each of them. -/
private theorem inter_ball_mem_nhdsWithin {R : Set E} {y z : E} {r : ℝ}
    (hy : y ∈ Metric.ball z r) : R ∩ Metric.ball z r ∈ 𝓝[R] y :=
  Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hy))

omit [ChartedSpace H M] [ChartedSpace H' N] in
/-- The overlap of the domain of a chart `e` with the preimage of the domain of a chart `e'` under a
continuous map, read in `e`, is relatively open in the range of the model with corners. -/
private theorem extend_image_mem_nhdsWithin (hf : Continuous f) {z : E}
    (hz : z ∈ e.extend I '' (e.source ∩ f ⁻¹' e'.source)) :
    e.extend I '' (e.source ∩ f ⁻¹' e'.source) ∈ 𝓝[range I] z := by
  obtain ⟨x, hx, rfl⟩ := hz
  rw [← e.map_extend_nhds hx.1]
  exact Filter.image_mem_map ((e.open_source.inter (e'.open_source.preimage hf)).mem_nhds hx)

/-- A `C^{k,α}` map read in charts of the maximal atlases is, on a ball around each point of the
overlap, `C^k` with `α`-Hölder `k`th derivative. -/
private theorem ContMDiffHolder.exists_ball_of_mem_maximalAtlas (hα : α ≤ 1)
    (hf : ContMDiffHolder I J k α f) (he : e ∈ maximalAtlas I (k + 1 : ℕ) M)
    (he' : e' ∈ maximalAtlas J (k + 1 : ℕ) N) {z : E}
    (hz : z ∈ e.extend I '' (e.source ∩ f ⁻¹' e'.source)) :
    ContDiffWithinAt ℝ k (e'.extend J ∘ f ∘ (e.extend I).symm)
        (e.extend I '' (e.source ∩ f ⁻¹' e'.source)) z ∧
      ∃ r > 0, ∃ C : ℝ≥0, HolderOnWith C α
        (iteratedFDerivWithin ℝ k (e'.extend J ∘ f ∘ (e.extend I).symm)
          (e.extend I '' (e.source ∩ f ⁻¹' e'.source)))
        (e.extend I '' (e.source ∩ f ⁻¹' e'.source) ∩ Metric.ball z r) := by
  have hrange : e.extend I '' (e.source ∩ f ⁻¹' e'.source) ⊆ range I := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨e x, rfl⟩
  have hcont : Continuous f := hf.contMDiff.continuous
  have hz' := hz
  obtain ⟨x, ⟨hx, hfx⟩, rfl⟩ := hz'
  obtain ⟨-, r, hr, C, -, hd, hH⟩ := contMDiffHolderAt_iff.1
    ((contMDiffHolderAt_iff_of_mem_maximalAtlas hα he he' hx hfx).1 (contMDiffHolder_iff.1 hf x)).2
  -- In the model space, the extended charts are `I` and `J`, so this is the representative.
  have hrep : writtenInExtChartAt I J (e x) (e' ∘ f ∘ e.symm) =
      e'.extend J ∘ f ∘ (e.extend I).symm := by
    ext y
    simp [writtenInExtChartAt]
  have hc : extChartAt I (e x) (e x) = e.extend I x := by simp
  simp only [hrep, hc] at hd hH
  refine ⟨(hd _ ⟨⟨e x, rfl⟩, Metric.mem_ball_self hr⟩).mono_of_mem_nhdsWithin
    (nhdsWithin_mono _ hrange (inter_ball_mem_nhdsWithin (Metric.mem_ball_self hr))),
    r, hr, C, ?_⟩
  refine (hH.mono (inter_subset_inter_left _ hrange)).congr fun y hy ↦ ?_
  exact iteratedFDerivWithin_eq_of_mem_nhdsWithin inter_subset_left hrange
    (inter_ball_mem_nhdsWithin hy.2) (extend_image_mem_nhdsWithin hcont hy.1)

/-- **Chart independence of the class `C^{k,α}`.** Let `α ≤ 1`, let `M` and `N` be `C^n` manifolds
with `k + 1 ≤ n`, possibly with boundary and corners, and let the model vector space of `M` be
finite-dimensional. A map `f : M → N` is `C^{k,α}` exactly when it is continuous and, for all charts
`e` and `e'` of the maximal `C^n` atlases, the representative `e'.extend J ∘ f ∘ (e.extend I).symm`
is `C^k` on the overlap `S = e.extend I '' (e.source ∩ f ⁻¹' e'.source)` and its `k`th derivative
within `S` is `α`-Hölder on every compact subset of `S`. For smooth manifolds take `n = ∞`. -/
theorem contMDiffHolder_iff_maximalAtlas [FiniteDimensional ℝ E] {n : ℕ∞ω} [IsManifold I n M]
    [IsManifold J n N] (hn : (k + 1 : ℕ) ≤ n) (hα : α ≤ 1) :
    ContMDiffHolder I J k α f ↔ Continuous f ∧
      ∀ e ∈ maximalAtlas I n M, ∀ e' ∈ maximalAtlas J n N,
        ContDiffOn ℝ k (e'.extend J ∘ f ∘ (e.extend I).symm)
          (e.extend I '' (e.source ∩ f ⁻¹' e'.source)) ∧
        ∀ K ⊆ e.extend I '' (e.source ∩ f ⁻¹' e'.source), IsCompact K →
          ∃ C : ℝ≥0, HolderOnWith C α
            (iteratedFDerivWithin ℝ k (e'.extend J ∘ f ∘ (e.extend I).symm)
              (e.extend I '' (e.source ∩ f ⁻¹' e'.source))) K := by
  constructor
  · intro hf
    refine ⟨hf.contMDiff.continuous, fun e he e' he' ↦ ?_⟩
    have key {z : E} (hz : z ∈ e.extend I '' (e.source ∩ f ⁻¹' e'.source)) :=
      hf.exists_ball_of_mem_maximalAtlas hα (maximalAtlas_subset_of_le hn he)
        (maximalAtlas_subset_of_le hn he') hz
    refine ⟨fun z hz ↦ (key hz).1, fun K hKS hK ↦ ?_⟩
    refine hK.exists_holderOnWith_of_forall_mem_nhds_inter Subset.rfl fun z hz ↦ ?_
    obtain ⟨r, hr, C, hC⟩ := (key (hKS hz)).2
    exact ⟨Metric.ball z r, Metric.ball_mem_nhds z hr, C, hC.mono fun y hy ↦ ⟨hKS hy.2, hy.1⟩⟩
  · rintro ⟨hc, h⟩
    refine contMDiffHolder_iff.2 fun x ↦ ?_
    obtain ⟨hd, hK⟩ := h _ (chart_mem_maximalAtlas x) _ (chart_mem_maximalAtlas (f x))
    set S := (chartAt H x).extend I '' ((chartAt H x).source ∩ f ⁻¹' (chartAt H' (f x)).source)
      with hS
    have hxS : extChartAt I x x ∈ S := ⟨x, ⟨mem_chart_source H x, mem_chart_source H' (f x)⟩, rfl⟩
    have hrange : S ⊆ range I := by
      rintro _ ⟨y, -, rfl⟩
      exact ⟨chartAt H x y, rfl⟩
    -- A relative closed ball around the chart image of `x` is a compact subset of the overlap.
    obtain ⟨r, hr, hrS⟩ := Metric.mem_nhdsWithin_iff.1 (extend_image_mem_nhdsWithin hc hxS)
    have hsub : range I ∩ Metric.closedBall (extChartAt I x x) (r / 2) ⊆ S := fun y hy ↦
      hrS ⟨Metric.closedBall_subset_ball (half_lt_self hr) hy.2, hy.1⟩
    obtain ⟨C, hC⟩ := hK _ hsub
      ((isCompact_closedBall (extChartAt I x x) (r / 2)).inter_left I.isClosed_range)
    have hball : range I ∩ Metric.ball (extChartAt I x x) (r / 2) ⊆
        range I ∩ Metric.closedBall (extChartAt I x x) (r / 2) :=
      inter_subset_inter_right _ Metric.ball_subset_closedBall
    refine contMDiffHolderAt_iff.2 ⟨hc.continuousAt, r / 2, half_pos hr, C, fun y hy ↦ ?_,
      hd.mono (hball.trans hsub), (hC.mono hball).congr fun y hy ↦ ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hsub (hball hy)
      have hpx : p ∈ (extChartAt I x).source := by simpa only [extChartAt_source] using hp.1
      refine ⟨(extChartAt I x).map_source hpx, ?_⟩
      have hinv : (extChartAt I x).symm ((chartAt H x).extend I p) = p :=
        (extChartAt I x).left_inv hpx
      rw [mem_preimage, mem_preimage, hinv, extChartAt_source]
      exact hp.2
    · exact iteratedFDerivWithin_eq_of_mem_nhdsWithin hrange inter_subset_left
        (extend_image_mem_nhdsWithin hc (hsub (hball hy))) (inter_ball_mem_nhdsWithin hy.2)

end TauCeti
