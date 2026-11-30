/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.MeasureTheory.Function.LocallyAEConst
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Values of weakly differentiable maps on connected domains

Let `u : E → F` have a weak derivative on a connected open subset `Ω` of a finite-dimensional real
normed space `E`, with respect to an additive Haar measure. Such a map cannot jump between
separated pieces of its range, even though it need not be continuous:

* if its weak derivative vanishes, `u` agrees almost everywhere with a constant
  (`TauCeti.HasWeakFDerivOn.exists_ae_eq_const`);
* if `F` is finite-dimensional and `u` takes values almost everywhere in the union of a compact
  set `s` and a closed set `t` disjoint from it, then `u` takes values almost everywhere in `s` or
  almost everywhere in `t` (`TauCeti.HasWeakFDerivOn.ae_mem_or_ae_mem`);
* if `u` takes values almost everywhere in a compact set `K`, its essential range, the support of
  the image measure `map u (μ.restrict Ω)`, is preconnected
  (`TauCeti.HasWeakFDerivOn.isPreconnected_support_map`), so `u` takes values almost everywhere
  in a single connected component of `K`
  (`TauCeti.HasWeakFDerivOn.exists_ae_mem_connectedComponentIn`).

For instance, a weakly differentiable map into a compact group of matrices takes values
almost everywhere in one connected component of the group. Nothing is assumed of the integrability
exponent: the weak derivative is only locally integrable.

The first statement is proved by mollification: on a ball, the mollifications of `u` have
vanishing derivative, so they are constant, and they converge to `u` in `L¹`. For the second,
compose `u` with a smooth compactly supported function `f` equal to `1` on `s` and `0` on `t`.
By the weak chain rule for Lipschitz maps (`TauCeti.HasWeakFDerivOn.contDiff_comp_of_lipschitzWith`)
the composition `f ∘ u` has weak derivative `Df(u) ∘ Du`, which vanishes almost everywhere since
`f` attains its extreme values `1` and `0` on `s` and `t`. Hence `f ∘ u` is almost everywhere
constant, equal to `1` or to some other value. The third statement applies the second to the
pieces of a separation of the essential range.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
  §4.2.2 (the chain rule for `C¹` maps with bounded derivative).
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3 (gauge
  transformations of critical Sobolev regularity).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Convolution ENNReal NNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-! ### Vanishing weak derivative -/

omit [NormedSpace ℝ F] in
/-- A function that is the limit in `L¹(s)` of constants, on a set `s` of positive measure, is
almost everywhere constant on `s`: a subsequence of the constants converges almost everywhere. -/
private theorem exists_ae_eq_const_of_tendsto_setLIntegral {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {s : Set α} (hs : ν s ≠ 0) {v : α → F}
    (hv : AEStronglyMeasurable v (ν.restrict s)) {c : ℕ → F}
    (hc : Tendsto (fun n => ∫⁻ y in s, ‖c n - v y‖ₑ ∂ν) atTop (𝓝 0)) :
    ∃ c₀ : F, ∀ᵐ y ∂ν.restrict s, v y = c₀ := by
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (μ := ν.restrict s)
    (f := fun n _ => c n) (g := v) one_ne_zero (hc.congr fun n => (eLpNorm_one_eq_lintegral_eNorm
      (aestronglyMeasurable_const.sub hv)).symm)).exists_seq_tendsto_ae
  have : (ae (ν.restrict s)).NeBot := ae_restrict_neBot.2 hs
  obtain ⟨y₀, hy₀⟩ := hae.exists
  exact ⟨v y₀, hae.mono fun y hy => tendsto_nhds_unique hy hy₀⟩

/-- A map with vanishing weak derivative is almost everywhere constant on every ball whose
concentric closed ball of twice the radius lies in its domain: its mollifications are constant on
the ball and converge to it in `L¹`. -/
private theorem exists_ae_eq_const_ball_of_hasWeakFDerivOn_zero {v : E → F}
    (hv : HasWeakFDerivOn μ Ω v 0) {x : E} {r : ℝ} (hr : 0 < r)
    (hxr : closedBall x (2 * r) ⊆ Ω) :
    ∃ c : F, ∀ᵐ y ∂μ.restrict (ball x r), v y = c := by
  have : CompleteSpace F := hv.completeSpace
  let Ω' : Opens E := ⟨ball x (2 * r), isOpen_ball⟩
  have hΩ'Ω : (Ω' : Set E) ⊆ Ω := ball_subset_closedBall.trans hxr
  have hvK : IntegrableOn v (closedBall x (2 * r)) μ :=
    hv.locallyIntegrableOn.integrableOn_compact_subset hxr (isCompact_closedBall x _)
  have hvΩ' : IntegrableOn v Ω' μ := hvK.mono_set ball_subset_closedBall
  have h0 : IntegrableOn (0 : E → E →L[ℝ] F) Ω' μ :=
    (hv.locallyIntegrableOn_deriv.integrableOn_compact_subset hxr
      (isCompact_closedBall x _)).mono_set ball_subset_closedBall
  have hvext : Integrable ((Ω' : Set E).indicator v) μ :=
    hvΩ'.integrable_indicator Ω'.isOpen.measurableSet
  -- Mollifiers of outer radius less than `r`.
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (half_pos hr)
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking (half_pos hr)
  let w : ℕ → E → F := fun n =>
    (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (Ω' : Set E).indicator v
  -- Each mollification has vanishing derivative on `ball x r`, hence is constant there.
  have hderiv (n : ℕ) (y : E) (hy : y ∈ ball x r) : HasFDerivAt (w n) (0 : E →L[ℝ] F) y := by
    have hr' : (φ n).rOut < r :=
      (ContDiffBump.rOut_shrinking_le (half_pos hr) n).trans_lt (half_lt_self hr)
    have hball : closedBall y (φ n).rOut ⊆ Ω' := fun z hz => by
      have hzy := mem_closedBall.1 hz
      have hyx := mem_ball.1 hy
      exact mem_ball.2 (by linarith [dist_triangle z y x])
    have h := (hv.mono hΩ'Ω).hasFDerivAt_indicator_convolution_normed
      (memLp_one_iff_integrable.2 hvΩ') (memLp_one_iff_integrable.2 h0) le_rfl le_rfl (φ n) y
      hball
    simpa only [convolution_flip, indicator_zero', convolution_zero, Pi.zero_apply] using h
  have hconst (n : ℕ) (y : E) (hy : y ∈ ball x r) : w n y = w n x :=
    isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
      (fun z hz => (hderiv n z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hderiv n z hz).fderiv) hy (mem_ball_self hr)
  -- The constants `w n x` converge to `v` in `L¹(ball x r)`.
  have hL : Tendsto (fun n => ∫⁻ y in ball x r, ‖w n x - v y‖ₑ ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_setLIntegral_enorm_normed_convolution_sub hφ hvext.locallyIntegrable
        (isCompact_closedBall x r)) (fun _ => zero_le) fun n => ?_
    calc ∫⁻ y in ball x r, ‖w n x - v y‖ₑ ∂μ
        = ∫⁻ y in ball x r, ‖w n y - (Ω' : Set E).indicator v y‖ₑ ∂μ :=
          setLIntegral_congr_fun measurableSet_ball fun y hy => by
            have hyΩ' : y ∈ (Ω' : Set E) := ball_subset_ball (by linarith) hy
            rw [hconst n y hy, indicator_of_mem hyΩ']
      _ ≤ _ := lintegral_mono_set ball_subset_closedBall
  exact exists_ae_eq_const_of_tendsto_setLIntegral (measure_ball_pos μ x hr).ne'
    (hvK.mono_set (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))).1
    hL

/-- **A map with vanishing weak derivative on a connected domain is constant.** If `v` has weak
derivative `0` on a preconnected open set `Ω`, then `v` agrees almost everywhere on `Ω` with a
constant. -/
theorem HasWeakFDerivOn.exists_ae_eq_const {v : E → F} (hv : HasWeakFDerivOn μ Ω v 0)
    (hΩ : IsPreconnected (Ω : Set E)) : ∃ c : F, ∀ᵐ x ∂μ.restrict Ω, v x = c :=
  hΩ.exists_ae_eq_const_of_forall_nhds (HereditarilyLindelofSpace.isLindelof _) fun x hx => by
    obtain ⟨r, hr, hxr⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
    obtain ⟨c, hc⟩ := exists_ae_eq_const_ball_of_hasWeakFDerivOn_zero hv (div_pos hr three_pos)
      ((closedBall_subset_ball (by linarith)).trans hxr)
    exact ⟨c, ball x (r / 3), ball_mem_nhds x (div_pos hr three_pos), hc⟩

/-! ### Values in separated sets -/

variable [FiniteDimensional ℝ F] {u : E → F} {Du : E → E →L[ℝ] F}

/-- A smooth compactly supported function with values in `[0, 1]` that is `1` exactly on the
compact set `s` and vanishes on the closed set `t` disjoint from it. -/
private theorem exists_contDiff_hasCompactSupport_eq_one_iff {s t : Set F} (hs : IsCompact s)
    (ht : IsClosed t) (hst : Disjoint s t) :
    ∃ f : F → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ range f ⊆ Icc 0 1 ∧
      (∀ y, y ∈ s ↔ f y = 1) ∧ ∀ y ∈ t, f y = 0 := by
  obtain ⟨f, hf, hfr, hfs, hf1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_thickening.inter ht.isOpen_compl) hs.isClosed
    (subset_inter (self_subset_thickening one_pos s) hst.subset_compl_right)
  refine ⟨f, hf, HasCompactSupport.intro (hs.cthickening (r := 1)) fun y hy => ?_, hfr, hf1,
    fun y hy => ?_⟩
  · rw [← Function.notMem_support, hfs]
    exact fun h => hy (thickening_subset_cthickening 1 s h.1)
  · rw [← Function.notMem_support, hfs]
    exact fun h => h.2 hy

/-- **A weakly differentiable map does not jump between separated sets.** Let `u` have a weak
derivative on a preconnected open set `Ω` and take values almost everywhere in `s ∪ t`, where `s`
is compact, `t` is closed and `s` and `t` are disjoint. Then `u` takes values almost everywhere in
`s` or almost everywhere in `t`. -/
theorem HasWeakFDerivOn.ae_mem_or_ae_mem (hu : HasWeakFDerivOn μ Ω u Du)
    (hΩ : IsPreconnected (Ω : Set E)) {s t : Set F} (hs : IsCompact s) (ht : IsClosed t)
    (hst : Disjoint s t) (hmem : ∀ᵐ x ∂μ.restrict Ω, u x ∈ s ∪ t) :
    (∀ᵐ x ∂μ.restrict Ω, u x ∈ s) ∨ ∀ᵐ x ∂μ.restrict Ω, u x ∈ t := by
  obtain ⟨f, hf, hfc, hfr, hf1, hf0⟩ := exists_contDiff_hasCompactSupport_eq_one_iff hs ht hst
  obtain ⟨K, hfK⟩ := hf.lipschitzWith_of_hasCompactSupport hfc one_ne_zero
  -- `f` attains its maximum `1` on `s` and its minimum `0` on `t`, so `Df` vanishes there.
  have hDf (y : F) (hy : y ∈ s ∪ t) : fderiv ℝ f y = 0 := by
    rcases hy with hy | hy
    · refine IsLocalMax.fderiv_eq_zero (.of_forall fun z => ?_)
      rw [(hf1 y).1 hy]
      exact (hfr (mem_range_self z)).2
    · refine IsLocalMin.fderiv_eq_zero (.of_forall fun z => ?_)
      rw [hf0 y hy]
      exact (hfr (mem_range_self z)).1
  -- Hence `f ∘ u` has vanishing weak derivative, so it is almost everywhere constant.
  have hfu : HasWeakFDerivOn μ Ω (fun x => f (u x)) 0 :=
    (hu.contDiff_comp_of_lipschitzWith hf hfK).congr_ae_deriv <| hmem.mono fun x hx => by
      simp only [hDf (u x) hx, ContinuousLinearMap.zero_comp, Pi.zero_apply]
  obtain ⟨c, hc⟩ := hfu.exists_ae_eq_const hΩ
  by_cases hc1 : c = 1
  · refine .inl (hc.mono fun x hx => (hf1 (u x)).2 (hx.trans hc1))
  · refine .inr ((hc.and hmem).mono fun x ⟨hx, hxm⟩ => hxm.resolve_left fun hxs => hc1 ?_)
    rw [← hx, (hf1 (u x)).1 hxs]

/-- **The essential range of a weakly differentiable map on a connected domain is preconnected.**
If `u` has a weak derivative on a preconnected open set `Ω` and takes values almost everywhere in
a compact set, then the support of the image measure `map u (μ.restrict Ω)`, the smallest closed
set in which `u` takes values almost everywhere, is preconnected. -/
theorem HasWeakFDerivOn.isPreconnected_support_map [MeasurableSpace F] [BorelSpace F]
    (hu : HasWeakFDerivOn μ Ω u Du)
    (hΩ : IsPreconnected (Ω : Set E)) {K : Set F} (hK : IsCompact K)
    (hmem : ∀ᵐ x ∂μ.restrict Ω, u x ∈ K) :
    IsPreconnected (Measure.map u (μ.restrict Ω)).support := by
  set S := (Measure.map u (μ.restrict Ω)).support
  have hum : AEMeasurable u (μ.restrict Ω) :=
    hu.locallyIntegrableOn.aestronglyMeasurable.aemeasurable
  -- `S` lies in every closed set in which `u` takes values almost everywhere.
  have hsub {c : Set F} (hc : IsClosed c) (h : ∀ᵐ x ∂μ.restrict Ω, u x ∈ c) : S ⊆ c :=
    Measure.support_subset_of_isClosed hc ((ae_map_iff hum hc.measurableSet).2 h)
  have hS : ∀ᵐ x ∂μ.restrict Ω, u x ∈ S := ae_of_ae_map hum Measure.support_mem_ae
  refine (isPreconnected_iff_subset_of_fully_disjoint_closed Measure.isClosed_support).2
    fun a b ha hb hSab hab => ?_
  have hSa : IsCompact (S ∩ a) :=
    hK.of_isClosed_subset (Measure.isClosed_support.inter ha)
      (inter_subset_left.trans (hsub hK.isClosed hmem))
  have hmem' : ∀ᵐ x ∂μ.restrict Ω, u x ∈ S ∩ a ∪ S ∩ b := hS.mono fun x hx => by
    rcases hSab hx with h | h
    exacts [.inl ⟨hx, h⟩, .inr ⟨hx, h⟩]
  rcases hu.ae_mem_or_ae_mem hΩ hSa (Measure.isClosed_support.inter hb)
    (hab.mono inter_subset_right inter_subset_right) hmem' with h | h
  · exact .inl (hsub ha (h.mono fun x hx => hx.2))
  · exact .inr (hsub hb (h.mono fun x hx => hx.2))

/-- **A weakly differentiable map into a compact set stays in one connected component.** If `u`
has a weak derivative on a nonempty preconnected open set `Ω` and takes values almost everywhere
in a compact set `K`, then for some `y ∈ K` it takes values almost everywhere in the connected
component of `y` in `K`. -/
theorem HasWeakFDerivOn.exists_ae_mem_connectedComponentIn (hu : HasWeakFDerivOn μ Ω u Du)
    (hΩ : IsPreconnected (Ω : Set E)) (hΩne : (Ω : Set E).Nonempty) {K : Set F}
    (hK : IsCompact K) (hmem : ∀ᵐ x ∂μ.restrict Ω, u x ∈ K) :
    ∃ y ∈ K, ∀ᵐ x ∂μ.restrict Ω, u x ∈ connectedComponentIn K y := by
  borelize F
  set ν := Measure.map u (μ.restrict Ω)
  have hum : AEMeasurable u (μ.restrict Ω) :=
    hu.locallyIntegrableOn.aestronglyMeasurable.aemeasurable
  have hSK : ν.support ⊆ K :=
    Measure.support_subset_of_isClosed hK.isClosed ((ae_map_iff hum hK.measurableSet).2 hmem)
  -- The essential range is nonempty, since `μ Ω > 0`.
  obtain ⟨y, hy⟩ : ν.support.Nonempty := by
    refine ne_empty_iff_nonempty.1 fun h => (Ω.isOpen.measure_pos μ hΩne).ne' ?_
    have hν := congrArg (fun m : Measure F => m univ) (Measure.support_eq_empty_iff.1 h)
    simpa only [ν, Measure.map_apply_of_aemeasurable hum MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] using hν
  refine ⟨y, hSK hy, (ae_of_ae_map hum Measure.support_mem_ae).mono fun x hx => ?_⟩
  exact (hu.isPreconnected_support_map hΩ hK hmem).subset_connectedComponentIn hy hSK hx

end TauCeti
