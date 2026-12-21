/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.BumpFunction.Rescale
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Holder
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Uniform approximation by normalized bumps

Convolution with normalized smooth bumps whose radii tend to zero approximates uniformly
continuous Banach-valued functions uniformly. On a set `s`, uniform continuity on a fixed
thickening of `s` suffices, with no measurability assumption elsewhere. On a compact set,
continuity on a neighbourhood suffices
(`ContDiffBump.tendstoUniformlyOn_normed_convolution_of_continuousOn`).
For uniformly continuous functions, this upgrades the pointwise convergence of Mathlib's
`ContDiffBump.convolution_tendsto_right_of_continuous` to uniform convergence, and allows
simultaneous approximation of the derivatives of a compactly supported smooth function.
For translation-invariant measures, mollifying a locally integrable function gives a smooth one
(`ContDiffBump.contDiff_normed_convolution`); for a function locally integrable on an open set,
the mollification is smooth at every point whose closed ball of radius `ρ.rOut` lies in the set
(`ContDiffBump.contDiffAt_normed_convolution`).
Normalized-bump convolution also preserves an almost-everywhere bound on a function
(`ContDiffBump.norm_normed_convolution_le`), and the increments of the mollification of a bounded
function are controlled by the `L¹` modulus of continuity of the bump
(`ContDiffBump.norm_normed_convolution_add_sub_le`). It also preserves almost-everywhere
membership in a closed convex set (`ContDiffBump.normed_convolution_mem_of_convex`), the
Lipschitz constant of a function, since it averages the differences of translates
(`ContDiffBump.dist_normed_convolution_le_of_dist_sub_le`), and upper bounds on second
differences (`ContDiffBump.normed_convolution_sub_two_mul_add_le`).
For `K`-Lipschitz data, the pointwise approximation error is at most `K * ρ.rOut`
(`LipschitzWith.dist_normed_convolution_le`).
The convolution at a point only reads the function on the ball of radius `ρ.rOut` around it
(`ContDiffBump.normed_convolution_eq_of_eqOn`), so it commutes with every available derivative
of a `C^N` function whenever open sets are measurable, with no support or growth condition
(`ContDiffBump.iteratedFDeriv_normed_convolution`).

Integrals against the mollifications of a uniformly continuous function converge, along any filter
of bump indices with radii tending to zero, to the integral against the function
(`ContDiffBump.tendsto_integral_normed_convolution_smul`).

A measure `ν` on an open set `Ω`, finite on compact sets, is mollified to the smooth functions
`x ↦ ∫ ρ (x - t) dν(t)`. By Fubini, pairing such a mollification with a continuous `g` of compact
support is pairing `ν` with `ρ ⋆ g`
(`ContDiffBump.integral_integral_normed_sub_smul_eq_integral_normed_convolution`), so as the bumps
shrink the mollified measures converge to `ν` against every such `g` with support in `Ω`
(`ContDiffBump.tendsto_integral_integral_normed_sub_smul`): they converge vaguely.

Along an arbitrary filter of bump indices, convolution with normalized bumps also converges
uniformly on a neighbourhood filter of a point of continuity of the function, and averages
`∫ ρ_i (c - t) • g t dt` of an almost-everywhere strongly measurable function `g` tend to `g c`
at every point `c` of continuity (`ContDiffBump.tendsto_integral_normed_sub_smul`). Integrating
a function `H` on a product `X × G` against normalized bumps in the second variable tends to the
integral of `H (·, 0)` when `H` is continuous on `X × ball 0 δ` for some `δ > 0` and, on that
tube, vanishes outside `K × G` for a compact set `K` of finite measure
(`ContDiffBump.tendsto_integral_prod_normed_smul`).

The file also bounds the topological support of `ρ.normed μ ⋆ g` by the Minkowski sum
`closedBall 0 ρ.rOut + tsupport g`, which for compactly supported `g` is the closed
`ρ.rOut`-thickening of `tsupport g` (`ContDiffBump.tsupport_normed_convolution_subset_cthickening`),
and provides the standard shrinking sequence of bumps
`ContDiffBump.shrinking`, of radii `R / (n + 1)` and `R / (2 * (n + 1))`. These bumps are all
rescalings of the first one (`ContDiffBump.shrinking_apply_eq`), so integrals against their
normalized forms reduce to one kernel (`ContDiffBump.integral_shrinking_normed_smul`).
For a compactly supported function, the entire sequence of convolutions can be supported in
one compact subset of any prescribed neighbourhood of its support
(`HasCompactSupport.exists_shrinking_normed_convolution_tsupport_subset`).
Mollifying a continuous function `h` with `‖h‖ ≤ M` along these bumps approximates it in `L¹` of
any finite measure by smooth functions with `‖ψ‖ ≤ M`, supported in a given closed thickening of
the support of `h` (`Continuous.exists_contDiff_norm_le_lintegral_sub_le`).

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
* `ContDiffBump.normed_convolution_sub_two_mul_add_le` is adapted from
  `PDE.Analysis.second_difference_convolution_le` of PDEAtlas
  (https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
  `PDE/Analysis/Convolution/SecondDifference.lean`, Apache-2.0.
-/

public section

open ContinuousLinearMap MeasureTheory Filter Metric
open scoped Convolution Topology Pointwise NNReal ENNReal ContDiff

namespace ContDiffBump

section Shrinking

variable {X : Type*} {c : X} {R : ℝ}

/-- The bumps of outer radius `R / (n + 1)` and inner radius half of that. Their radii shrink to
zero while the outer radius stays twice the inner one, as Lebesgue differentiation along
normalized bump convolutions requires. -/
noncomputable def shrinking (hR : 0 < R) (n : ℕ) : ContDiffBump c where
  rIn := R / (2 * (n + 1))
  rOut := R / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_left hR (by positivity) (by linarith)

/-- The inner radius of `ContDiffBump.shrinking`. -/
@[simp]
theorem rIn_shrinking (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rIn = R / (2 * (n + 1)) :=
  (rfl)

/-- The outer radius of `ContDiffBump.shrinking`. -/
@[simp]
theorem rOut_shrinking (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut = R / (n + 1) :=
  (rfl)

/-- The outer radius of `ContDiffBump.shrinking` is at most `R`. -/
theorem rOut_shrinking_le (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut ≤ R := by
  rw [rOut_shrinking]
  exact div_le_self hR.le (by simp)

/-- The outer radius of `ContDiffBump.shrinking` is twice its inner radius. -/
theorem rOut_shrinking_eq_two_mul_rIn (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut = 2 * (shrinking hR n : ContDiffBump c).rIn := by
  simp only [rOut_shrinking, rIn_shrinking]
  field_simp

/-- The radii of `ContDiffBump.shrinking` tend to zero. -/
theorem tendsto_rOut_shrinking (hR : 0 < R) :
    Tendsto (fun n : ℕ => (shrinking hR n : ContDiffBump c).rOut) atTop (𝓝 0) := by
  simp only [rOut_shrinking]
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Subtracting a point of the support of a normalized bump centred at `0` moves a point by at most
`ρ.rOut`, so a point of `s` stays in the closed `ρ.rOut`-thickening of `s`. -/
theorem sub_mem_cthickening_of_mem_tsupport_normed {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [HasContDiffBump G] [MeasurableSpace G] {μ : Measure G}
    (ρ : ContDiffBump (0 : G)) {s : Set G} {x t : G} (hx : x ∈ s)
    (ht : t ∈ tsupport (ρ.normed μ)) : x - t ∈ cthickening ρ.rOut s := by
  refine mem_cthickening_of_dist_le _ x _ _ hx ?_
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  exact mem_closedBall_zero_iff.1 (ρ.tsupport_normed_subset μ ht)

/-- Given a neighbourhood `Ω` of a compact set `K`, there is a shrinking sequence of bumps
with `x - tsupport ((φ n).normed μ)` inside `Ω` for every `x ∈ K` and every `n`. -/
theorem exists_seq_sub_tsupport_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [MeasurableSpace E] {μ : Measure E} {K Ω : Set E}
    (hK : IsCompact K) (hΩ : Ω ∈ 𝓝ˢ K) :
    ∃ φ : ℕ → ContDiffBump (0 : E),
      Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) ∧
      ∀ n, ∀ x ∈ K, ∀ y ∈ tsupport ((φ n).normed μ), x - y ∈ Ω := by
  obtain ⟨δ, hδ, hδΩ⟩ := (hasBasis_nhdsSet_cthickening hK).mem_iff.1 hΩ
  refine ⟨shrinking hδ, tendsto_rOut_shrinking hδ, fun n x hx y hy ↦ ?_⟩
  exact hδΩ (cthickening_mono (rOut_shrinking_le hδ n) _
    ((shrinking hδ n).sub_mem_cthickening_of_mem_tsupport_normed hx hy))

/-- `ContDiffBump.shrinking hR n` is `ContDiffBump.shrinking hR 0` rescaled by the factor `n + 1`,
so all the bumps of the sequence are rescalings of one kernel. -/
theorem shrinking_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] (hR : 0 < R) (n : ℕ) (x : E) :
    (shrinking hR n : ContDiffBump (0 : E)) x =
      (shrinking hR 0 : ContDiffBump (0 : E)) (((n : ℝ) + 1) • x) := by
  rw [apply_eq_apply_smul_of_rOut_div_rIn_eq _ (shrinking hR 0)
    (by simp only [rOut_shrinking, rIn_shrinking]; field_simp)]
  congr 2
  simp only [rIn_shrinking]
  field_simp
  norm_num

/-- Integrating against the normalized bump `ContDiffBump.shrinking hR n` is integrating against
the normalized bump `ContDiffBump.shrinking hR 0` after rescaling the variable by `(n + 1)⁻¹`. -/
theorem integral_shrinking_normed_smul {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hR : 0 < R) (n : ℕ) (f : G → F) :
    ∫ t, (shrinking (c := (0 : G)) hR n).normed μ t • f t ∂μ =
      ∫ s, (shrinking (c := (0 : G)) hR 0).normed μ s • f (((n : ℝ) + 1)⁻¹ • s) ∂μ := by
  have hc : (shrinking (c := (0 : G)) hR 0).rIn / (shrinking (c := (0 : G)) hR n).rIn =
      (n : ℝ) + 1 := by
    simp only [rIn_shrinking]
    field_simp
    norm_num
  simpa only [hc] using integral_normed_smul_eq_of_rOut_div_rIn_eq (μ := μ)
    (shrinking (c := (0 : G)) hR n) (shrinking (c := (0 : G)) hR 0)
    (by simp only [rOut_shrinking, rIn_shrinking]; field_simp) f

end Shrinking

section Local

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [HasContDiffBump G]
  [MeasurableSpace G] {μ : Measure G} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The normalized-bump convolution of `g` at `x` only depends on the values of `g` on the ball
of radius `ρ.rOut` around `x`. -/
theorem normed_convolution_eq_of_eqOn (ρ : ContDiffBump (0 : G)) {g₁ g₂ : G → F} {x : G}
    (h : Set.EqOn g₁ g₂ (ball x ρ.rOut)) :
    (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g₁) x = (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g₂) x := by
  simp only [convolution_def]
  congr 1 with t
  by_cases ht : ρ.normed μ t = 0
  · simp [ht]
  · rw [h (by simpa [dist_eq_norm] using ρ.support_normed_subset μ ht)]

/-- Convolution with a nonnegative normalized bump averages the differences of translates: if
`dist (g (x - t)) (g (y - t)) ≤ B` for every `t` in the support `ball 0 ρ.rOut` of the bump, then
the convolutions at `x` and `y` are within `B` of each other. -/
theorem dist_normed_convolution_le_of_dist_sub_le [OpensMeasurableSpace G]
    [SecondCountableTopologyEither G F] {g : G → F} (hg : Continuous g)
    (ρ : ContDiffBump (0 : G)) {x y : G} {B : ℝ}
    (hB : ∀ t ∈ Metric.ball (0 : G) ρ.rOut, dist (g (x - t)) (g (y - t)) ≤ B) :
    dist ((ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x) ((ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) y) ≤ B := by
  simp only [convolution_def, lsmul_apply]
  refine ρ.dist_integral_normed_smul_le ?_ hB
  exact ((hg.comp (continuous_const.sub continuous_id)).sub
    (hg.comp (continuous_const.sub continuous_id))).aestronglyMeasurable

end Local

section FiniteDim

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] {μ : Measure G}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : G → F}

/-- The support of a normalized-bump convolution lies in the closed radius-neighborhood
of the support of the other factor, expressed as a Minkowski sum. -/
theorem tsupport_normed_convolution_subset (ρ : ContDiffBump (0 : G)) :
    tsupport (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) ⊆ closedBall 0 ρ.rOut + tsupport g := by
  apply closure_minimal
  · exact (support_convolution_subset _).trans
      (Set.add_subset_add ((ρ.support_normed_subset μ).trans ball_subset_closedBall) subset_closure)
  · exact (isClosed_tsupport g).add_left_of_isCompact (isCompact_closedBall _ _)

/-- For `g` with compact support, the support of a normalized-bump convolution `ρ.normed μ ⋆ g`
lies in the closed `ρ.rOut`-thickening of the support of `g`. -/
theorem tsupport_normed_convolution_subset_cthickening (ρ : ContDiffBump (0 : G))
    (hg : HasCompactSupport g) :
    tsupport (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) ⊆ cthickening ρ.rOut (tsupport g) := by
  have := ρ.tsupport_normed_convolution_subset (μ := μ) (g := g)
  rwa [hg.isCompact.closedBall_add ρ.rOut_pos.le, zero_vadd] at this

/-- Shrinking normalized-bump convolutions and the original function have a common compact
support inside any neighbourhood of the original support, for every measure. -/
theorem _root_.HasCompactSupport.exists_shrinking_normed_convolution_tsupport_subset
    (hg : HasCompactSupport g) {U : Set G} (hU : U ∈ 𝓝ˢ (tsupport g)) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (K : Set G), IsCompact K ∧ K ⊆ U ∧ tsupport g ⊆ K ∧
      ∀ n : ℕ, tsupport ((shrinking (c := (0 : G)) hδ n).normed μ ⋆[lsmul ℝ ℝ, μ] g) ⊆ K := by
  obtain ⟨δ, hδ, hδU⟩ := (hasBasis_nhdsSet_cthickening hg.isCompact).mem_iff.1 hU
  refine ⟨δ, hδ, _, hg.isCompact.cthickening, hδU, self_subset_cthickening _, fun n ↦ ?_⟩
  exact ((shrinking hδ n).tsupport_normed_convolution_subset_cthickening hg).trans
    (cthickening_mono (rOut_shrinking_le hδ n) _)

/-- Every available Fréchet derivative of a `C^N` function commutes with normalized-bump
convolution: `Dᵏ (ρ ⋆ f) = ρ ⋆ Dᵏ f` for `k ≤ N`. The kernel has compact support, so this
holds whenever open sets are measurable, without a support or growth condition on `f`. -/
theorem iteratedFDeriv_normed_convolution [OpensMeasurableSpace G]
    {f : G → F} {N : WithTop ℕ∞} {k : ℕ} (hf : ContDiff ℝ N f) (ρ : ContDiffBump (0 : G))
    (hk : (k : WithTop ℕ∞) ≤ N) :
    iteratedFDeriv ℝ k (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] f) =
      ρ.normed μ ⋆[lsmul ℝ ℝ, μ] iteratedFDeriv ℝ k f := by
  have hL : (compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ G) F F).comp
      (lsmul ℝ ℝ) = lsmul ℝ ℝ := by
    ext a m
    simp
  rw [← hL]
  exact (ρ.hasCompactSupport_normed' μ).iteratedFDeriv_convolution_right_of_integrable
    (lsmul ℝ ℝ) (ρ.integrable_normed' μ) (hf.of_le hk : ContDiff ℝ (k : ℕ∞) f) le_rfl

variable [BorelSpace G]

/-- For translation-invariant measures, mollification smooths locally integrable functions. -/
theorem contDiff_normed_convolution [μ.IsAddLeftInvariant] (ρ : ContDiffBump (0 : G))
    (hg : LocallyIntegrable g μ) {n : ℕ∞} : ContDiff ℝ n (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) := by
  by_cases h : ∫ t, ρ t ∂μ = 0
  · rw [ρ.normed_eq_zero_of_integral_eq_zero h, zero_convolution]
    exact contDiff_const
  -- The bump is one on its inner ball, so integrability gives a finite open neighbourhood.
  have hfin := (Integrable.of_integral_ne_zero h).measure_ge_lt_top one_pos
  have : IsLocallyFiniteMeasure μ := by
    refine isLocallyFiniteMeasure_of_vaddInvariant G isOpen_ball ⟨0, mem_ball_self ρ.rIn_pos⟩ ?_
    exact ((measure_mono fun t ht ↦ (ρ.one_of_mem_closedBall
      (ball_subset_closedBall ht)).ge).trans_lt hfin).ne
  have : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddRightInvariant μ
  exact (ρ.hasCompactSupport_normed' μ).contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed hg

/-- Mollification smooths a function that is only locally integrable on an open set `U`, at every
point `x` whose closed ball of radius `ρ.rOut` lies in `U`: near `x` the mollification only reads
the function on a compact subset of `U`. -/
theorem contDiffAt_normed_convolution [μ.IsAddLeftInvariant] (ρ : ContDiffBump (0 : G))
    {U : Set G} (hU : IsOpen U) (hg : LocallyIntegrableOn g U μ) {x : G}
    (hx : closedBall x ρ.rOut ⊆ U) {n : ℕ∞} :
    ContDiffAt ℝ n (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x := by
  obtain ⟨δ, hδ, hδU⟩ := TauCeti.exists_pos_closedBall_add_subset hU ρ.rOut_pos.le hx
  have hgK : Integrable ((closedBall x (δ + ρ.rOut)).indicator g) μ :=
    (hg.integrableOn_compact_subset hδU (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  refine (ρ.contDiff_normed_convolution hgK.locallyIntegrable).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x hδ] with y hy
  refine ρ.normed_convolution_eq_of_eqOn fun z hz ↦ (Set.indicator_of_mem ?_ g).symm
  rw [mem_ball] at hy
  exact ball_subset_closedBall <|
    ball_subset_ball' (by linarith : ρ.rOut + dist y x ≤ δ + ρ.rOut) hz

/-- On a product `X × G`, multiplying a function `H` that is continuous on `X × ball 0 δ` and
vanishes there outside `k × G` (with `k` compact) by a normalized bump of outer radius below `δ` in
the second coordinate yields an integrable function on `X × G`. -/
private theorem integrable_prod_normed_smul [IsLocallyFiniteMeasure μ] {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasureOnCompacts ν] {H : X × G → F} {k : Set X} (hk : IsCompact k)
    {δ : ℝ} (hHk : ∀ x y, x ∉ k → y ∈ ball (0 : G) δ → H (x, y) = 0)
    (hH : ContinuousOn H (Set.univ ×ˢ ball (0 : G) δ))
    {ρ : ContDiffBump (0 : G)} (hρ : ρ.rOut < δ) :
    Integrable (fun q : X × G ↦ ρ.normed μ q.2 • H q) (ν.prod μ) := by
  let f : X × G → F := fun q ↦ ρ.normed μ q.2 • H q
  have hs : tsupport f ⊆ Prod.snd ⁻¹' closedBall (0 : G) ρ.rOut :=
    (tsupport_smul_subset_left (ρ.normed μ ∘ Prod.snd) H).trans
      ((tsupport_comp_subset_preimage _ continuous_snd).trans
        (Set.preimage_mono (ρ.tsupport_normed_subset μ)))
  have hc : Continuous f := continuous_of_tsupport fun q hq ↦
    ((ρ.continuous_normed.comp continuous_snd).continuousOn.smul hH).continuousAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨Set.mem_univ _, closedBall_subset_ball hρ (hs hq)⟩)
  refine hc.integrable_of_support_subset_isCompact (hk.prod (isCompact_closedBall _ ρ.rOut))
    fun q hq ↦ ⟨?_, hs (subset_closure hq)⟩
  have hy := closedBall_subset_ball hρ (hs (subset_closure hq))
  exact by_contra fun hx ↦ hq (by simp [f, hHk _ _ hx hy])

variable [μ.IsAddHaarMeasure]

/-- Convolution with a nonnegative normalized bump preserves an almost-everywhere bound on the
norm. -/
theorem norm_normed_convolution_le (ρ : ContDiffBump (0 : G)) {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖g x‖ ≤ M)
    (x : G) : ‖(ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x‖ ≤ M := by
  simpa only [convolution_def, lsmul_apply, Real.norm_of_nonneg (ρ.nonneg_normed _),
    ρ.integral_normed, one_mul] using
    TauCeti.norm_integral_kernel_smul_sub_le (μ := μ) ρ.integrable_normed
      ((μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hM)

/-- Translating a normalized bump with Lipschitz constant `L` by `h` changes it in `L¹` by at most
`L ‖h‖ μ(B(0, rOut + ‖h‖))`. -/
theorem integral_norm_normed_add_sub_le (φ : ContDiffBump (0 : G)) {L : ℝ≥0}
    (hL : LipschitzWith L (φ.normed μ)) (h : G) :
    ∫ y, ‖φ.normed μ (y + h) - φ.normed μ y‖ ∂μ ≤
      L * ‖h‖ * μ.real (ball (0 : G) (φ.rOut + ‖h‖)) := by
  have hbd : ∀ y, ‖φ.normed μ (y + h) - φ.normed μ y‖ ≤
      (ball (0 : G) (φ.rOut + ‖h‖)).indicator (fun _ => (L : ℝ) * ‖h‖) y := by
    intro y
    by_cases hy : y ∈ ball (0 : G) (φ.rOut + ‖h‖)
    · rw [Set.indicator_of_mem hy, ← dist_eq_norm]
      simpa [dist_eq_norm] using hL.dist_le_mul (y + h) y
    · rw [Set.indicator_of_notMem hy]
      have hy' : φ.rOut + ‖h‖ ≤ ‖y‖ := by simpa using hy
      have h1 : φ.normed μ y = 0 := by
        rw [← Function.notMem_support, φ.support_normed_eq]
        simp only [mem_ball, dist_zero_right, not_lt]
        linarith [norm_nonneg h]
      have h2 : φ.normed μ (y + h) = 0 := by
        rw [← Function.notMem_support, φ.support_normed_eq]
        simp only [mem_ball, dist_zero_right, not_lt]
        have := norm_sub_norm_le y (-h)
        rw [norm_neg, sub_neg_eq_add] at this
        linarith
      simp [h1, h2]
  calc ∫ y, ‖φ.normed μ (y + h) - φ.normed μ y‖ ∂μ
      ≤ ∫ y, (ball (0 : G) (φ.rOut + ‖h‖)).indicator (fun _ => (L : ℝ) * ‖h‖) y ∂μ :=
        integral_mono ((φ.integrable_normed.comp_add_right h).sub φ.integrable_normed).norm
          ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const
            measure_ball_lt_top.ne)) hbd
    _ = L * ‖h‖ * μ.real (ball (0 : G) (φ.rOut + ‖h‖)) := by
        rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_comm]

/-- Mollifying a function bounded by `Λ` with a normalized bump of Lipschitz constant `L` changes
it under a translation by `h` by at most `Λ L ‖h‖ μ(B(0, rOut + ‖h‖))`. -/
theorem norm_normed_convolution_add_sub_le (φ : ContDiffBump (0 : G)) {L : ℝ≥0}
    (hL : LipschitzWith L (φ.normed μ)) (hg : AEStronglyMeasurable g μ) {Λ : ℝ≥0}
    (hgΛ : ∀ᵐ y ∂μ, ‖g y‖ ≤ Λ) (x h : G) :
    ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) (x + h) - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x‖ ≤
      Λ * (L * ‖h‖ * μ.real (ball (0 : G) (φ.rOut + ‖h‖))) := by
  have hg' := memLp_top_of_bound hg Λ hgΛ
  have hconv : φ.normed μ ⋆[lsmul ℝ ℝ, μ] g = φ.normed μ ⋆[lsmul ℝ ℝ, μ] ⇑(hg'.toLp g) :=
    convolution_congr (lsmul ℝ ℝ) EventuallyEq.rfl hg'.coeFn_toLp.symm
  have hnorm : ‖hg'.toLp g‖ ≤ Λ := by
    rw [Lp.norm_toLp g hg']
    refine ENNReal.toReal_le_of_le_ofReal Λ.coe_nonneg ?_
    rw [eLpNorm_exponent_top hg]
    exact eLpNormEssSup_le_of_ae_bound hgΛ
  rw [hconv]
  refine (norm_convolution_lsmul_add_sub_le φ.integrable_normed (hg'.toLp g) x h).trans ?_
  rw [mul_comm]
  exact mul_le_mul hnorm (φ.integral_norm_normed_add_sub_le hL h)
    (integral_nonneg fun _ => norm_nonneg _) Λ.coe_nonneg

variable [CompleteSpace F]

/-- Averages against normalized bumps `ρ i` of outer radii tending to `0`, centred at `c`,
recover the value at `c` of an almost-everywhere strongly measurable function continuous at `c`:
`∫ (ρ i).normed μ (c - t) • g t dt → g c`. -/
theorem tendsto_integral_normed_sub_smul {ι : Type*} {l : Filter ι}
    {ρ : ι → ContDiffBump (0 : G)} (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0))
    (hmg : AEStronglyMeasurable g μ) {c : G} (hc : ContinuousAt g c) :
    Tendsto (fun i ↦ ∫ t, (ρ i).normed μ (c - t) • g t ∂μ) l (𝓝 (g c)) := by
  have := convolution_tendsto_right (μ := μ) (g := fun _ ↦ g) (k := fun _ ↦ c)
    (φ := ρ) hρ (Eventually.of_forall fun _ ↦ hmg) (hc.tendsto.comp tendsto_snd)
    tendsto_const_nhds
  simpa [convolution_eq_swap] using this

/-- Normalized bumps of shrinking radius approximate a function uniformly on a set `s` when the
function is uniformly continuous on a `δ`-neighbourhood of `s`. Only the values on that
neighbourhood matter, so the function need not be continuous or measurable elsewhere. -/
theorem tendstoUniformlyOn_normed_convolution {ι : Type*} {l : Filter ι}
    {ρ : ι → ContDiffBump (0 : G)} (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) {s : Set G}
    {δ : ℝ} (hδ : 0 < δ) (hg : UniformContinuousOn g (thickening δ s)) :
    TendstoUniformlyOn (fun i => (ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) g l s := by
  set g' : G → F := (thickening δ s).indicator g
  have hmg' : AEStronglyMeasurable g' μ :=
    (aestronglyMeasurable_indicator_iff isOpen_thickening.measurableSet).2
      (hg.continuousOn.aestronglyMeasurable isOpen_thickening.measurableSet)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨η, hη, hgη⟩ := Metric.uniformContinuousOn_iff.1 hg (ε / 2) (by positivity)
  filter_upwards [hρ.eventually (gt_mem_nhds (lt_min hη hδ))] with i hi x hx
  have heq : Set.EqOn g g' (ball x (ρ i).rOut) := fun y hy =>
    (Set.indicator_of_mem
      (mem_thickening_iff.2 ⟨x, hx, (mem_ball.1 hy).trans (hi.trans_le (min_le_right _ _))⟩)
      g).symm
  have hgx : g x = g' x := (Set.indicator_of_mem (self_subset_thickening hδ s hx) g).symm
  rw [dist_comm, (ρ i).normed_convolution_eq_of_eqOn heq, hgx]
  refine ((ρ i).dist_normed_convolution_le (μ := μ) hmg' fun y hy => ?_).trans_lt
    (half_lt_self hε)
  have hyx : dist y x < min η δ := (mem_ball.1 hy).trans hi
  rw [← heq hy, ← hgx]
  exact (hgη y (mem_thickening_iff.2 ⟨x, hx, hyx.trans_le (min_le_right _ _)⟩) x
    (self_subset_thickening hδ s hx) (hyx.trans_le (min_le_left _ _))).le

/-- Normalized bumps of shrinking radius approximate `g` uniformly on a compact set `K` if `g`
is continuous on a neighbourhood `U` of `K`. -/
theorem tendstoUniformlyOn_normed_convolution_of_continuousOn {ι : Type*} {l : Filter ι}
    {ρ : ι → ContDiffBump (0 : G)} (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) {U K : Set G}
    (hK : IsCompact K) (hU : U ∈ 𝓝ˢ K) (hg : ContinuousOn g U) :
    TendstoUniformlyOn (fun i => (ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) g l K := by
  obtain ⟨δ, hδ, hδU⟩ := (hasBasis_nhdsSet_cthickening hK).mem_iff.1 hU
  exact tendstoUniformlyOn_normed_convolution hρ hδ
    ((hK.cthickening.uniformContinuousOn_of_continuous (hg.mono hδU)).mono
      (thickening_subset_cthickening δ K))

omit [CompleteSpace F] in
/-- **Normalized bumps in the second factor of a product.** Let `H : X × G → F` be continuous on
`X × ball 0 δ` and vanish there for `x` outside a compact set of finite measure.
Along any filter of normalized bumps
`ρ i` with outer radii tending to `0`, `∫ (ρ i).normed μ y • H (x, y) d(x, y) → ∫ H (x, 0) dx`.
Apply local uniform convergence at `0` to the function `g y = ∫ H (x, -y) dx`, which is
continuous on the ball. No conditions on `H` outside the tube are needed. -/
theorem tendsto_integral_prod_normed_smul {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X}
    {l : Filter ι} {ρ : ι → ContDiffBump (0 : G)}
    (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0)) {H : X × G → F} {k : Set X} (hk : IsCompact k)
    (hνk : ν k ≠ ⊤) {δ : ℝ} (hδ : 0 < δ)
    (hHk : ∀ x y, x ∉ k → y ∈ ball (0 : G) δ → H (x, y) = 0)
    (hH : ContinuousOn H (Set.univ ×ˢ ball (0 : G) δ)) :
    Tendsto (fun i ↦ ∫ q, (ρ i).normed μ q.2 • H q ∂ν.prod μ)
      l (𝓝 (∫ x, H (x, 0) ∂ν)) := by
  by_cases hF : CompleteSpace F
  swap
  · simp only [integral_of_not_completeSpace hF]
    exact tendsto_const_nhds
  -- Fubini only needs the finite restriction to a measurable hull of the support.
  let s := toMeasurable ν k
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  have hks : k ⊆ s := subset_toMeasurable _ _
  have : IsFiniteMeasure (ν.restrict s) :=
    isFiniteMeasure_restrict.2 (by simpa only [s, measure_toMeasurable] using hνk)
  set g : G → F := fun y ↦ ∫ x in s, H (x, -y) ∂ν
  have hg : ContinuousOn g (ball 0 δ) :=
    continuousOn_integral_of_compact_support (f := fun y x ↦ H (x, -y)) hk
      (hH.comp (continuous_snd.prodMk continuous_fst.neg).continuousOn fun q hq ↦
        ⟨Set.mem_univ _, by simpa using hq.1⟩) fun y x hy hx ↦ hHk x _ hx (by simpa using hy)
  have hconv := (tendstoUniformlyOn_normed_convolution_of_continuousOn (μ := μ) hρ
    (isCompact_singleton (x := 0)) (by rw [nhdsSet_singleton]; exact ball_mem_nhds _ hδ)
    hg).tendsto_at (Set.mem_singleton 0)
  have hg0 : g 0 = ∫ x, H (x, 0) ∂ν := by
    simp only [g, neg_zero]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      hHk x 0 (fun hxk ↦ hx (hks hxk)) (mem_ball_self hδ)
  rw [hg0] at hconv
  refine hconv.congr' ?_
  filter_upwards [hρ.eventually (gt_mem_nhds hδ)] with i hi
  have hz : ∀ q : X × G, q ∉ s ×ˢ Set.univ → (ρ i).normed μ q.2 • H q = 0 := by
    rintro ⟨x, y⟩ hq
    by_cases hy : (ρ i).normed μ y = 0
    · simp [hy]
    rw [hHk x y (fun hx ↦ hq ⟨hks hx, Set.mem_univ _⟩)
      (ball_subset_ball hi.le ((ρ i).support_normed_subset μ hy)), smul_zero]
  rw [convolution_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← Measure.restrict_prod_eq_prod_univ_of_measurableSet ν μ hs,
    integral_prod_symm _ (integrable_prod_normed_smul hk hHk hH hi)]
  simp only [zero_sub, lsmul_apply, g, neg_neg, integral_smul]

/-- Normalized bumps of shrinking radius approximate a uniformly continuous function
uniformly on the whole space. -/
theorem tendstoUniformly_normed_convolution {ι : Type*} {l : Filter ι}
    {ρ : ι → ContDiffBump (0 : G)} (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0))
    (hg : UniformContinuous g) :
    TendstoUniformly (fun i => (ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) g l :=
  tendstoUniformlyOn_univ.1 <| tendstoUniformlyOn_normed_convolution hρ one_pos
    hg.uniformContinuousOn

/-- As normalized bumps shrink to `0`, integrals against the mollifications of a uniformly
continuous function `g` converge to the integral against `g`: `∫ (ρᵢ ⋆ g) w → ∫ g w` whenever `w`
is integrable. -/
theorem tendsto_integral_normed_convolution_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [SMul F H] [IsBoundedSMul F H] (hg : UniformContinuous g) {ι : Type*}
    {l : Filter ι} {ρ : ι → ContDiffBump (0 : G)}
    (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) {w : G → H} (hw : Integrable w μ) :
    Tendsto (fun i => ∫ x, ((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) x • w x ∂μ) l
      (𝓝 (∫ x, g x • w x ∂μ)) := by
  by_cases hgw : Integrable (fun x => g x • w x) μ
  · exact (tendstoUniformly_normed_convolution (μ := μ) hρ hg).tendsto_integral_smul_of_integrable
      (Eventually.of_forall fun i =>
        ((ρ i).contDiff_normed_convolution hg.continuous.locallyIntegrable
          (n := ⊤)).continuous.aestronglyMeasurable.smul hw.1)
      hw hgw
  · rw [integral_undef hgw]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendstoUniformly_iff.1
      (tendstoUniformly_normed_convolution (μ := μ) hρ hg) 1 one_pos] with i hi
    symm
    refine integral_undef fun hgi => hgw ?_
    refine integrable_of_norm_sub_le (hg.continuous.aestronglyMeasurable.smul hw.1) hgi
      hw.norm (.of_forall fun x => ?_)
    rw [← dist_eq_norm, dist_comm]
    have h := dist_pair_smul (g x) (((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) x) (w x)
    rw [dist_zero_right] at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (hi x).le)

/-- **Mollifying a measure is dual to mollifying a test function.** Let `ν` be a measure on an
open set `Ω`, finite on compact sets, and `g` a continuous function with compact support whose
closed `ρ.rOut`-neighbourhood lies in `Ω`. Then pairing the mollification
`x ↦ ∫ ρ (x - t) dν(t)` of `ν` with `g` is pairing `ν` with the mollification `ρ ⋆ g`:
`∫ (∫ ρ (x - t) dν(t)) • g x dx = ∫ (ρ ⋆ g) dν`. -/
theorem integral_integral_normed_sub_smul_eq_integral_normed_convolution
    {Ω : TopologicalSpace.Opens G} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν]
    (hg : Continuous g) (hgc : HasCompactSupport g) (ρ : ContDiffBump (0 : G))
    (hρΩ : cthickening ρ.rOut (tsupport g) ⊆ Ω) :
    ∫ x, (∫ t, ρ.normed μ (x - t) ∂ν) • g x ∂μ = ∫ t, (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) t ∂ν := by
  -- Only the `t` in the closed `ρ.rOut`-neighbourhood `s` of the support of `g` contribute.
  set s : Set Ω := (↑) ⁻¹' cthickening ρ.rOut (tsupport g)
  have hs : IsCompact s :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hρΩ)).2
      hgc.isCompact.cthickening
  have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.2 hs.measure_lt_top.ne
  have hρg (t : Ω) (ht : t ∉ s) : (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦
      ht (ρ.tsupport_normed_convolution_subset_cthickening hgc h)
  obtain ⟨M, hM⟩ := ρ.continuous_normed.bounded_above_of_compact_support
    (ρ.hasCompactSupport_normed' μ)
  have hint : Integrable (Function.uncurry fun x (t : Ω) ↦ ρ.normed μ (x - t) • g x)
      (μ.prod (ν.restrict s)) := by
    refine Integrable.mono' (((hg.integrable_of_hasCompactSupport hgc).norm.const_mul M).comp_fst
      _) ((ρ.continuous_normed.comp (continuous_fst.sub
        (continuous_subtypeVal.comp continuous_snd))).smul
          (hg.comp continuous_fst)).aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Function.uncurry_apply_pair, norm_smul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hρg]
  calc ∫ x, (∫ t, ρ.normed μ (x - t) ∂ν) • g x ∂μ
      = ∫ x, ∫ t in s, ρ.normed μ (x - t) • g x ∂ν ∂μ := by
        congr 1 with x
        rw [integral_smul_const]
        by_cases hx : g x = 0
        · simp [hx]
        refine congrArg (· • g x)
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
        by_contra h
        have := ρ.sub_mem_cthickening_of_mem_tsupport_normed (subset_tsupport _ hx)
          (subset_tsupport _ h)
        exact ht (by rwa [sub_sub_cancel] at this)
    _ = ∫ t in s, ∫ x, ρ.normed μ (x - t) • g x ∂μ ∂ν := integral_integral_swap hint
    _ = ∫ t in s, (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) t ∂ν := by
        refine setIntegral_congr_fun hs.isClosed.measurableSet fun t _ ↦ ?_
        simp only [convolution_eq_swap, lsmul_apply]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only
        rw [← neg_sub, ρ.normed_neg]

/-- **Mollified measures converge vaguely.** Let `ν` be a measure on an open set `Ω`, finite on
compact sets, and let `ρ i` be normalized bumps whose outer radii tend to `0`. The mollifications
`x ↦ ∫ ρ i (x - t) dν(t)` of `ν` converge to `ν` against every continuous `g` with compact support
in `Ω`: `∫ (∫ ρ i (x - t) dν(t)) • g x dx → ∫ g dν`. -/
theorem tendsto_integral_integral_normed_sub_smul {Ω : TopologicalSpace.Opens G}
    {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν] (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgΩ : tsupport g ⊆ Ω) {ι : Type*} {l : Filter ι} {ρ : ι → ContDiffBump (0 : G)}
    (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, (∫ t, (ρ i).normed μ (x - t) ∂ν) • g x ∂μ) l
      (𝓝 (∫ t, g t ∂ν)) := by
  -- A compact neighbourhood `K` of the support of `g` in `Ω`, and its preimage `s` in `Ω`.
  obtain ⟨δ, hδ, hδΩ⟩ := hgc.isCompact.exists_cthickening_subset_open Ω.isOpen hgΩ
  set s : Set Ω := (↑) ⁻¹' cthickening δ (tsupport g)
  have hs : IsCompact s :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hδΩ)).2
      hgc.isCompact.cthickening
  have hgs (t : Ω) (ht : t ∉ s) : g t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ ht (self_subset_cthickening _ h)
  -- The mollifications of `g` converge to `g` uniformly, so their integrals over `s` converge.
  have hlim := (((tendstoUniformly_normed_convolution (μ := μ) hρ
    (hgc.uniformContinuous_of_continuous hg)).comp Subtype.val).tendstoUniformlyOn
      (s := s)).tendsto_setIntegral_of_continuousOn (μ := ν) hs hs.isClosed.measurableSet
    (.of_forall fun i ↦ (((ρ i).contDiff_normed_convolution hg.locallyIntegrable
      (n := 0)).continuous.comp continuous_subtypeVal).continuousOn)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hgs]
  refine hlim.congr' ?_
  filter_upwards [hρ.eventually (gt_mem_nhds hδ)] with i hi
  have hiΩ := (cthickening_mono hi.le _).trans hδΩ
  rw [integral_integral_normed_sub_smul_eq_integral_normed_convolution hg hgc (ρ i) hiΩ]
  -- For `ρ.rOut < δ`, the mollification `ρ ⋆ g` vanishes off `s`.
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) fun t ht ↦ ?_
  exact image_eq_zero_of_notMem_tsupport (f := (ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g)
    fun h ↦ ht (cthickening_mono hi.le _
      ((ρ i).tsupport_normed_convolution_subset_cthickening hgc h))

/-- Normalized bumps of radius tending to zero along a filter approximate a function that is
continuous at `x` uniformly on a neighbourhood filter of `x`. This upgrades Mathlib's joint
convergence `ContDiffBump.convolution_tendsto_right` to the form needed for limit theorems of
derivatives such as `hasFDerivAt_of_tendstoUniformlyOnFilter`. -/
theorem tendstoUniformlyOnFilter_normed_convolution {ι : Type*} {l : Filter ι} {x : G}
    {ρ : ι → ContDiffBump (0 : G)} (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0))
    (hgm : AEStronglyMeasurable g μ) (hgx : ContinuousAt g x) :
    TendstoUniformlyOnFilter (fun i => (ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) g l (𝓝 x) := by
  have hconv : Tendsto (fun p : ι × G => ((ρ p.1).normed μ ⋆[lsmul ℝ ℝ, μ] g) p.2)
      (l ×ˢ 𝓝 x) (𝓝 (g x)) :=
    ContDiffBump.convolution_tendsto_right (hρ.comp tendsto_fst)
      (Eventually.of_forall fun _ => hgm) (hgx.tendsto.comp tendsto_snd) tendsto_snd
  have hdist : Tendsto (fun p : ι × G =>
      dist (((ρ p.1).normed μ ⋆[lsmul ℝ ℝ, μ] g) p.2) (g p.2)) (l ×ˢ 𝓝 x) (𝓝 0) := by
    simpa only [dist_self, Function.comp_apply] using hconv.dist (hgx.tendsto.comp tendsto_snd)
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  simpa only [dist_comm] using (tendsto_order.1 hdist).2 ε hε

/-- Mollifying a locally integrable function with values almost everywhere in a closed convex set
`s` by a normalized bump keeps its values in `s`: the mollification at `x` is the mean of
`g (x - ·)` for the probability measure with density `φ.normed μ`. -/
theorem normed_convolution_mem_of_convex (φ : ContDiffBump (0 : G)) {s : Set F}
    (hs : Convex ℝ s) (hsc : IsClosed s) (hg : LocallyIntegrable g μ) (hgs : ∀ᵐ x ∂μ, g x ∈ s)
    (x : G) : (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x ∈ s := by
  have hexists := (φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left
    (lsmul ℝ ℝ) φ.continuous_normed hg x
  have heq : (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x = ∫ t, g (x - t) ∂φ.normedMeasure μ := by
    rw [convolution_def, φ.integral_normedMeasure]
    simp only [lsmul_apply]
  have hae : ∀ᵐ t ∂φ.normedMeasure μ, g (x - t) ∈ s :=
    (φ.normedMeasure_absolutelyContinuous μ).ae_le
      ((μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hgs)
  rw [heq]
  refine hs.integral_mem hsc hae ?_
  simpa only [φ.integrable_normedMeasure_iff, ConvolutionExistsAt, lsmul_apply] using hexists

/-- Mollifying a locally integrable function with values almost everywhere in `[a, b]` by a
normalized bump keeps its values in `[a, b]`. -/
theorem normed_convolution_mem_Icc (φ : ContDiffBump (0 : G)) {w : G → ℝ} {a b : ℝ}
    (hw : LocallyIntegrable w μ) (hwab : ∀ᵐ x ∂μ, w x ∈ Set.Icc a b) (x : G) :
    (φ.normed μ ⋆[lsmul ℝ ℝ, μ] w) x ∈ Set.Icc a b :=
  φ.normed_convolution_mem_of_convex (convex_Icc a b) isClosed_Icc hw hwab x

/-- Convolution with a normalized bump averages second differences: if
`g (x + w - q) - 2 * g (x - q) + g (x - w - q) ≤ B` for every `q` in the support
`ball 0 φ.rOut` of `φ`, then the convolution `φ.normed μ ⋆ g` satisfies the same bound on its
second difference at `x` in direction `w`. -/
theorem normed_convolution_sub_two_mul_add_le (φ : ContDiffBump (0 : G)) {g : G → ℝ}
    (hg : LocallyIntegrable g μ) {x w : G} {B : ℝ}
    (hB : ∀ q ∈ ball (0 : G) φ.rOut,
      g (x + w - q) - 2 * g (x - q) + g (x - w - q) ≤ B) :
    (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) (x + w) -
        2 * (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x +
        (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) (x - w) ≤ B := by
  set ρ := φ.normed μ
  have hint (p : G) : Integrable (fun q ↦ ρ q * g (p - q)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hg p
  have hdiff : Integrable (fun q ↦ ρ q * g (x + w - q) - 2 * (ρ q * g (x - q))) μ :=
    (hint _).sub ((hint _).const_mul 2)
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_sub (hint _) ((hint _).const_mul 2),
    ← integral_add hdiff (hint _)]
  calc
    _ ≤ ∫ q, ρ q * B ∂μ := by
      refine integral_mono (hdiff.add (hint _)) (φ.integrable_normed.mul_const _) fun q ↦ ?_
      by_cases hq : ρ q = 0
      · simp [hq]
      have hq' : q ∈ ball (0 : G) φ.rOut := φ.support_normed_subset μ hq
      have h' := mul_le_mul_of_nonneg_left (hB q hq') (φ.nonneg_normed (μ := μ) q)
      linarith
    _ = B := by rw [integral_mul_const, φ.integral_normed, one_mul]

end FiniteDim

end ContDiffBump

/-- Convolution with a nonnegative normalized bump preserves the Lipschitz constant,
including for Banach-valued functions. -/
theorem LipschitzWith.normed_convolution {G F : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [HasContDiffBump G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ : Measure G} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopologyEither G F]
    {g : G → F} {K : ℝ≥0} (hg : LipschitzWith K g) (ρ : ContDiffBump (0 : G)) :
    LipschitzWith K (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ ρ.dist_normed_convolution_le_of_dist_sub_le hg.continuous
    fun t _ ↦ by simpa only [dist_sub_right] using hg.dist_le_mul (x - t) (y - t)

/-- A normalized bump of outer radius `r` changes a Lipschitz function by at most `K * r`. -/
theorem LipschitzWith.dist_normed_convolution_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) (φ : ContDiffBump (0 : E)) (x : E) :
    dist ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x) (f x) ≤ K * φ.rOut := by
  simp only [convolution_def, lsmul_apply]
  conv_lhs => rhs; rw [← φ.integral_normed_smul μ (f x)]
  refine φ.dist_integral_normed_smul_le
    (((hf.continuous.comp (continuous_const.sub continuous_id)).sub
      continuous_const).aestronglyMeasurable) fun t ht ↦ ?_
  refine (hf.dist_le_mul (x - t) x).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  simpa using (mem_ball.1 ht).le

/-- **Smooth bounded approximation in `L¹`.** In `L¹` of a finite measure `ν`, a continuous
function `h` with `‖h x‖ ≤ M` is approximated by smooth functions with `‖ψ x‖ ≤ M`, supported in
any closed thickening of the support of `h`: its mollifications with the normalized bumps
`ContDiffBump.shrinking` converge to it everywhere, hence in `L¹(ν)` by dominated convergence. -/
theorem Continuous.exists_contDiff_norm_le_lintegral_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ν : Measure E}
    [IsFiniteMeasure ν] {h : E → F} (hhc : Continuous h) {M : ℝ} (hhM : ∀ x, ‖h x‖ ≤ M)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ψ : E → F, ContDiff ℝ ∞ ψ ∧ (∀ x, ‖ψ x‖ ≤ M) ∧ tsupport ψ ⊆ cthickening δ (tsupport h) ∧
      ∫⁻ x, ‖ψ x - h x‖ₑ ∂ν ≤ ε := by
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hδ
  set ψ : ℕ → E → F := fun n => (φ n).normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] h
  have hψd (n : ℕ) : ContDiff ℝ ∞ (ψ n) :=
    (φ n).contDiff_normed_convolution hhc.locallyIntegrable
  have hψs (n : ℕ) : tsupport (ψ n) ⊆ cthickening δ (tsupport h) := by
    refine (φ n).tsupport_normed_convolution_subset.trans ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine mem_cthickening_of_dist_le _ b _ _ hb ?_
    rw [dist_eq_norm, add_sub_cancel_right, ← dist_zero_right]
    exact (mem_closedBall.1 ha).trans (ContDiffBump.rOut_shrinking_le hδ n)
  have hψM (n : ℕ) (x : E) : ‖ψ n x‖ ≤ M := (φ n).norm_normed_convolution_le (.of_forall hhM) x
  have he (v : F) (hv : ‖v‖ ≤ M) : ‖v‖ₑ ≤ ENNReal.ofReal M := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hv
  have hlim : Tendsto (fun n => ∫⁻ x, ‖ψ n x - h x‖ₑ ∂ν) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := ν)
      (fun _ => ENNReal.ofReal M + ENNReal.ofReal M) (f := fun _ => 0)
      (fun n => ((hψd n).continuous.sub hhc).eNorm.measurable)
      (fun n => ae_of_all _ fun x =>
        eNorm_sub_le.trans (add_le_add (he _ (hψM n x)) (he _ (hhM x))))
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (ae_of_all _ fun x => by
        simpa using ((ContDiffBump.convolution_tendsto_right_of_continuous
          (ContDiffBump.tendsto_rOut_shrinking hδ) hhc x).sub_const (h x)).eNorm)
    simpa using this
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε))).exists
  exact ⟨ψ n, hψd n, hψM n, hψs n, hn.le⟩
