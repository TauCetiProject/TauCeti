/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Analysis.Sobolev.WeakDeriv.Connected
import TauCeti.Geometry.Manifold.Measure.Atlas

/-!
# Sobolev maps with vanishing weak differential

Let `f : M → N` be a continuous map between manifolds with a weak differential `Df`
(`TauCeti.HasWeakMFDerivMap`). If `Df = 0` almost everywhere, then `f` is locally constant, hence
constant when `M` is connected. In a chart, a representative of `f` has weak derivative `0`, so it
is almost everywhere constant on a ball (`TauCeti.HasWeakFDerivOn.exists_ae_eq_const`), and constant
there by continuity. The source may have a boundary: near a boundary point the representative is
constant on the convex set of interior points of a ball, and hence on its closure.

No integrability is assumed beyond that of a weak differential, so the result applies to every
continuous map of class `W^{1,1}_loc` (`TauCeti.IsSobolevMap`). Classical differentiability almost
everywhere would not suffice: the Cantor function is continuous with derivative `0` almost
everywhere, and it is not constant.

## Main results

* `TauCeti.HasWeakMFDerivMap.ae_eq_zero_iff_isLocallyConstant`: the weak differential of a
  continuous map vanishes almost everywhere exactly when the map is locally constant.
* `TauCeti.HasWeakMFDerivMap.apply_eq_of_ae_eq_zero`: on a connected source, a continuous map whose
  weak differential vanishes almost everywhere is constant.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Manifold Topology

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

/-- A function with weak derivative `0` on a preconnected open set `V` is constant on every set
between `V` and its closure on which it is continuous. -/
private theorem eqOn_const_of_hasWeakFDerivOn_zero {u : E → E'} {V : Opens E}
    (hu : HasWeakFDerivOn volume V u 0) (hV : IsPreconnected (V : Set E)) {s : Set E}
    (hs : ContinuousOn u s) (hVs : (V : Set E) ⊆ s) (hsV : s ⊆ closure V) :
    ∃ c, EqOn u (fun _ ↦ c) s := by
  obtain ⟨c, hc⟩ := hu.exists_ae_eq_const hV
  have hV' : EqOn u (fun _ ↦ c) V :=
    Measure.eqOn_open_of_ae_eq hc V.isOpen (hs.mono hVs) continuousOn_const
  exact ⟨c, hV'.of_subset_closure hs continuousOn_const hVs hsV⟩

variable [IsManifold I 1 M]

/-- **A continuous map with vanishing weak differential is locally constant.** -/
theorem HasWeakMFDerivMap.isLocallyConstant_of_ae_eq_zero (h : HasWeakMFDerivMap I J f Df)
    (hf : Continuous f) (h0 : ∀ᶠ x in Manifold.ae I M, Df x = 0) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  -- On a ball `B` around the image of `x`, the points of the range of the model lie in the domain
  -- `S` of the chart representative of `f`.
  let S : Set E := (extChartAt I x).target ∩
    (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source)
  have hSx : S ∈ 𝓝[range I] extChartAt I x x := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
    have hc := (continuousAt_extChartAt_symm (I := I) x).continuousWithinAt (s := range I)
    refine hc.preimage_mem_nhdsWithin ?_
    rw [extChartAt_to_inv]
    exact hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := J) (f x))
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhdsWithin_iff.mp hSx
  set B := Metric.ball (extChartAt I x x) ε
  -- The representative has weak derivative `0` on the convex open set `V` of interior points of
  -- the model range in `B`.
  let V : Opens E := ⟨B ∩ interior (range I), Metric.isOpen_ball.inter isOpen_interior⟩
  have hVS : (V : Set E) ⊆ B ∩ range I := inter_subset_inter_right _ interior_subset
  have hVD : V ≤ chartDomain I J f x := fun y hy ↦ by
    refine mem_chartDomain.mpr ?_
    exact interior_maximal (hVS.trans hεS) V.isOpen hy
  have h0' : HasWeakMFDerivMap I J f fun _ ↦ 0 := h.congr_ae_deriv h0
  have hzero : HasWeakFDerivOn volume V (writtenInExtChartAt I J x f) 0 := by
    refine ((hasWeakMFDerivMap_iff.mp h0' x).mono hVD).congr_ae_deriv
      (Eventually.of_forall fun y ↦ ?_)
    rw [chartTangentHom_apply]
    exact (congrArg _ (ContinuousLinearMap.zero_comp _)).trans (ContinuousLinearMap.comp_zero _)
  have hcont : ContinuousOn (writtenInExtChartAt I J x f) (B ∩ range I) := by
    refine ContinuousOn.mono ?_ hεS
    exact (continuousOn_extChartAt (f x)).comp (hf.comp_continuousOn
      ((continuousOn_extChartAt_symm x).mono inter_subset_left)) fun _ hy ↦ hy.2
  have hconv : Convex ℝ (V : Set E) :=
    (convex_ball _ _).inter I.convex_range.interior
  obtain ⟨c, hc⟩ := eqOn_const_of_hasWeakFDerivOn_zero hzero hconv.isPreconnected hcont hVS
    fun y hy ↦ Metric.isOpen_ball.inter_closure ⟨hy.1, I.range_subset_closure_interior hy.2⟩
  -- So it is constant on all of `B ∩ range I`, and `f` is constant near `x`.
  have hxB : extChartAt I x x ∈ B ∩ range I :=
    ⟨Metric.mem_ball_self hε, mem_range_self _⟩
  have hnear : ∀ᶠ z in 𝓝 x, extChartAt I x z ∈ B :=
    (continuousAt_extChartAt x).eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [hnear, extChartAt_source_mem_nhds (I := I) x,
    hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := J) (f x))] with z hz hzs hfz
  have key := (hc ⟨hz, mem_range_self _⟩).trans (hc hxB).symm
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv,
    (extChartAt I x).left_inv hzs] at key
  exact (extChartAt J (f x)).injOn hfz (mem_extChartAt_source (f x)) key

/-- **A continuous map of a connected manifold with vanishing weak differential is constant.** For
two disjoint balls mapped to two different points the differential vanishes and the map is not
constant, so connectedness is needed. -/
theorem HasWeakMFDerivMap.apply_eq_of_ae_eq_zero [PreconnectedSpace M]
    (h : HasWeakMFDerivMap I J f Df) (hf : Continuous f)
    (h0 : ∀ᶠ x in Manifold.ae I M, Df x = 0) (x y : M) : f x = f y :=
  (h.isLocallyConstant_of_ae_eq_zero hf h0).apply_eq_of_preconnectedSpace x y

/-- The weak differential of a continuous map vanishes almost everywhere exactly when the map is
locally constant. -/
theorem HasWeakMFDerivMap.ae_eq_zero_iff_isLocallyConstant [IsManifold J 1 N]
    (h : HasWeakMFDerivMap I J f Df) (hf : Continuous f) :
    (∀ᶠ x in Manifold.ae I M, Df x = 0) ↔ IsLocallyConstant f := by
  refine ⟨h.isLocallyConstant_of_ae_eq_zero hf, fun hloc ↦ ?_⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact Eventually.of_forall isEmptyElim
  have : CompleteSpace E' :=
    (hasWeakMFDerivMap_iff.mp h x₀).completeSpace
  have hev := (IsLocallyConstant.iff_eventually_eq f).mp hloc
  have hsm : ContMDiff I J 1 f := fun x ↦ contMDiffAt_const.congr_of_eventuallyEq (hev x)
  filter_upwards [h.ae_eq hf hsm.hasWeakMFDerivMap_mfderiv] with x hx
  rw [hx]
  exact (hasMFDerivAt_const (f x) x |>.congr_of_eventuallyEq (hev x)).mfderiv

end TauCeti
