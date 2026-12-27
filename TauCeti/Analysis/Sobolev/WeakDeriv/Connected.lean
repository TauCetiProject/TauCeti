/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.LocallyAEConst
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

/-!
# Values of weakly differentiable maps on connected domains

Let `u : E → F` have a weak derivative on a connected open subset `Ω` of a finite-dimensional real
normed space `E`, with respect to an additive Haar measure. Such a map cannot jump between
separated pieces of its range, even though it need not be continuous:

* if its weak derivative vanishes, `u` agrees almost everywhere with a constant
  (`TauCeti.HasWeakFDerivOn.exists_ae_eq_const`); without connectedness, it agrees almost
  everywhere with a locally constant function
  (`TauCeti.HasWeakFDerivOn.exists_isLocallyConstant_ae_eq`). It suffices that its weak
  derivatives along the vectors of a basis vanish, such as its first weak partial derivatives
  (`Module.Basis.exists_ae_eq_const_of_hasWeakLineDerivOn_zero`,
  `Module.Basis.exists_isLocallyConstant_ae_eq_of_hasWeakLineDerivOn_zero`);
* if `F` is finite-dimensional and `u` takes values almost everywhere in the union of a compact
  set `s` and a closed set `t` disjoint from it, then `u` takes values almost everywhere in `s` or
  almost everywhere in `t` (`TauCeti.HasWeakFDerivOn.ae_mem_or_ae_mem`);
* if `u` takes values almost everywhere in a compact set `K`, its essential range, the support of
  the image measure `map u (μ.restrict Ω)`, is preconnected
  (`TauCeti.HasWeakFDerivOn.isPreconnected_support_map`), so `u` takes values almost everywhere
  in a single connected component of `K`
  (`TauCeti.HasWeakFDerivOn.exists_ae_mem_connectedComponentIn`);
* if `Ω = E ≠ 0`, the weak derivative of `u` vanishes and `u` lies in `L^q` for some `q ≠ ∞`, then
  `u` vanishes almost everywhere (`TauCeti.HasWeakFDerivOn.ae_eq_zero_of_memLp`).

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
  have hL : Tendsto (fun n => ∫⁻ y in ball x r, ‖w n x - v y‖ₑ ∂μ) atTop (𝓝 0) :=
    (tendsto_setLIntegral_enorm_normed_convolution_indicator_sub hφ hvext.locallyIntegrable
      ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall)
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith)))).congr
      fun n => setLIntegral_congr_fun measurableSet_ball fun y hy =>
        congrArg (‖· - v y‖ₑ) (hconst n y hy)
  exact exists_ae_eq_const_of_tendsto_lintegral_enorm_sub
    (Measure.restrict_eq_zero.not.2 (measure_ball_pos μ x hr).ne')
    (hvK.mono_set (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))).1
    hL

/-- A map with vanishing weak derivative is almost everywhere constant near each point of its
domain. -/
private theorem forall_mem_exists_nhds_ae_eq_const_of_hasWeakFDerivOn_zero {v : E → F}
    (hv : HasWeakFDerivOn μ Ω v 0) :
    ∀ x ∈ (Ω : Set E), ∃ c : F, ∃ U ∈ 𝓝 x, ∀ᵐ y ∂μ.restrict U, v y = c := fun x hx => by
  obtain ⟨r, hr, hxr⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  obtain ⟨c, hc⟩ := exists_ae_eq_const_ball_of_hasWeakFDerivOn_zero hv (div_pos hr three_pos)
    ((closedBall_subset_ball (by linarith)).trans hxr)
  exact ⟨c, ball x (r / 3), ball_mem_nhds x (div_pos hr three_pos), hc⟩

/-- **A map with vanishing weak derivative is locally constant.** If `v` has weak derivative `0`
on an open set `Ω`, then `v` agrees almost everywhere on `Ω` with a function that is locally
constant on `Ω`, hence constant on each connected component of `Ω`. -/
theorem HasWeakFDerivOn.exists_isLocallyConstant_ae_eq {v : E → F}
    (hv : HasWeakFDerivOn μ Ω v 0) :
    ∃ g : E → F, IsLocallyConstant ((Ω : Set E).domRestrict g) ∧ v =ᵐ[μ.restrict Ω] g :=
  IsOpen.exists_isLocallyConstant_ae_eq_of_forall_nhds Ω.isOpen
    (HereditarilyLindelofSpace.isLindelof _)
    (forall_mem_exists_nhds_ae_eq_const_of_hasWeakFDerivOn_zero hv)

/-- **A map with vanishing weak derivative on a connected domain is constant.** If `v` has weak
derivative `0` on a preconnected open set `Ω`, then `v` agrees almost everywhere on `Ω` with a
constant. -/
theorem HasWeakFDerivOn.exists_ae_eq_const {v : E → F} (hv : HasWeakFDerivOn μ Ω v 0)
    (hΩ : IsPreconnected (Ω : Set E)) : ∃ c : F, ∀ᵐ x ∂μ.restrict Ω, v x = c :=
  hΩ.exists_ae_eq_const_of_forall_nhds (HereditarilyLindelofSpace.isLindelof _)
    (forall_mem_exists_nhds_ae_eq_const_of_hasWeakFDerivOn_zero hv)

/-- **An `L^q` function on the whole space with vanishing weak derivative is zero** when `E ≠ 0`
and `q ≠ ∞`: it is almost everywhere constant, and the only constant in `L^q` of the infinite
measure `μ` is zero. -/
theorem HasWeakFDerivOn.ae_eq_zero_of_memLp [Nontrivial E] {v : E → F} {q : ℝ≥0∞}
    (hv : HasWeakFDerivOn μ ⊤ v 0) (hq : q ≠ ∞) (hvq : MemLp v q μ) : v =ᵐ[μ] 0 := by
  obtain ⟨c, hc⟩ := hv.exists_ae_eq_const isPreconnected_univ
  rw [Opens.coe_top, Measure.restrict_univ] at hc
  obtain rfl : c = 0 := ((memLp_const_iff hq).1 (hvq.ae_eq hc)).resolve_right (by simp)
  exact hc

/-- **A map whose weak partial derivatives vanish is locally constant.** If the weak derivatives
of `v` along every vector of a basis `b` of `E` vanish on an open set `Ω`, for instance its first
weak partial derivatives along the coordinate basis, then `v` agrees almost everywhere on `Ω` with
a function that is locally constant on `Ω`. -/
theorem _root_.Module.Basis.exists_isLocallyConstant_ae_eq_of_hasWeakLineDerivOn_zero
    {ι : Type*} (b : Module.Basis ι ℝ E) {v : E → F}
    (h : ∀ i, HasWeakLineDerivOn μ Ω v 0 (b i)) :
    ∃ g : E → F, IsLocallyConstant ((Ω : Set E).domRestrict g) ∧ v =ᵐ[μ.restrict Ω] g := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · -- An empty basis spans the zero space, on which every map is constant.
    have : Subsingleton E := b.repr.toEquiv.subsingleton
    exact ⟨v, .of_constant _ fun x y => congrArg v (Subsingleton.elim _ _), ae_eq_refl _⟩
  · have := (h i).completeSpace
    -- The derivative `0 : E → E →L[ℝ] F` applied to `b i` is the zero map `0 : E → F`.
    have hv : HasWeakFDerivOn μ Ω v 0 := b.hasWeakFDerivOn_of_forall (h i).locallyIntegrableOn h
    exact hv.exists_isLocallyConstant_ae_eq

/-- **A map whose weak partial derivatives vanish on a connected domain is constant.** If the weak
derivatives of `v` along every vector of a basis `b` of `E` vanish on a preconnected open set `Ω`,
for instance its first weak partial derivatives along the coordinate basis, then `v` agrees almost
everywhere on `Ω` with a constant. -/
theorem _root_.Module.Basis.exists_ae_eq_const_of_hasWeakLineDerivOn_zero
    {ι : Type*} (b : Module.Basis ι ℝ E) {v : E → F}
    (h : ∀ i, HasWeakLineDerivOn μ Ω v 0 (b i)) (hΩ : IsPreconnected (Ω : Set E)) :
    ∃ c : F, ∀ᵐ x ∂μ.restrict Ω, v x = c := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · -- An empty basis spans the zero space, on which every map is constant.
    have : Subsingleton E := b.repr.toEquiv.subsingleton
    exact ⟨v 0, .of_forall fun x => congrArg v (Subsingleton.elim _ _)⟩
  · have := (h i).completeSpace
    -- The derivative `0 : E → E →L[ℝ] F` applied to `b i` is the zero map `0 : E → F`.
    have hv : HasWeakFDerivOn μ Ω v 0 := b.hasWeakFDerivOn_of_forall (h i).locallyIntegrableOn h
    exact hv.exists_ae_eq_const hΩ

/-! ### Values in separated sets -/

variable [FiniteDimensional ℝ F] {u : E → F} {Du : E → E →L[ℝ] F}

/-- **A weakly differentiable map does not jump between separated sets.** Let `u` have a weak
derivative on a preconnected open set `Ω` and take values almost everywhere in `s ∪ t`, where `s`
is compact, `t` is closed and `s` and `t` are disjoint. Then `u` takes values almost everywhere in
`s` or almost everywhere in `t`. -/
theorem HasWeakFDerivOn.ae_mem_or_ae_mem (hu : HasWeakFDerivOn μ Ω u Du)
    (hΩ : IsPreconnected (Ω : Set E)) {s t : Set F} (hs : IsCompact s) (ht : IsClosed t)
    (hst : Disjoint s t) (hmem : ∀ᵐ x ∂μ.restrict Ω, u x ∈ s ∪ t) :
    (∀ᵐ x ∂μ.restrict Ω, u x ∈ s) ∨ ∀ᵐ x ∂μ.restrict Ω, u x ∈ t := by
  obtain ⟨f, hf, hfc, hfr, hf1, hf0⟩ :=
    hs.exists_contDiff_hasCompactSupport_eq_one_iff (n := 1) ht hst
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
  obtain ⟨y, hy⟩ : ν.support.Nonempty := ne_empty_iff_nonempty.1 fun h =>
    (Ω.isOpen.measure_pos μ hΩne).ne' <| Measure.restrict_eq_zero.1 <|
      (Measure.map_eq_zero_iff hum).1 (Measure.support_eq_empty_iff.1 h)
  refine ⟨y, hSK hy, (ae_of_ae_map hum Measure.support_mem_ae).mono fun x hx => ?_⟩
  exact (hu.isPreconnected_support_map hΩ hK hmem).subset_connectedComponentIn hy hSK hx

end TauCeti
