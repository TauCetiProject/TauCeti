/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.Local.MeanOscillation
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Approximation of critical Sobolev maps into a smooth retract

Let `E` be a real inner product space of finite dimension `d` with an additive Haar measure,
let `F` be a finite-dimensional real normed space, and let `K ⊆ F` be compact. Suppose that `K` is
a smooth retract of an open neighbourhood `N`: some `π : N → K`, of class `Cⁿ` with `n ≥ 1`, is the
identity on `K`. A compact submanifold of `F` with its nearest-point retraction on a tubular
neighbourhood is the main example. Let `u ∈ W^{1,p}_loc(Ω; F)` take values in `K` almost everywhere,
where `d ≤ p < ∞`. Then on every open `U` whose closure is compact and contained in `Ω`, `u` is the
`W^{1,p}(U)`-limit of `Cⁿ` maps with values in `K`
(`TauCeti.MemW1pLoc.exists_seq_contDiffOn_mapsTo_tendsto`).

Such `u` need not be continuous when `p = d`, so its mollifications need not take values near `K`
at every point; they do so at small scales, because the mean oscillation of `u` over a ball of
radius `r` is controlled by the `Lᵈ` norm of its weak derivative on that ball, which tends to zero
with `r` uniformly on compact sets
(`TauCeti.MemW1pLoc.exists_pos_forall_infEDist_integral_smul_lt`).
The approximations are the compositions `π ∘ (φ_δ ⋆ u)` of fine mollifications with the retraction.
They converge to `π ∘ u = u` in `Lᵖ(U)` by dominated convergence along a subsequence converging
almost everywhere. Their derivatives `Dπ(φ_δ ⋆ u) ∘ (φ_δ ⋆ Du)` converge in `Lᵖ(U)` to
`Dπ(u) ∘ Du`, and since weak derivatives pass to `L¹` limits, this limit is again a weak derivative
of `u`, so it equals `Du` almost everywhere on `U`.

For `p < d` the statement fails in general: the map `x ↦ x / |x|` from the unit ball of `ℝ³` to
the sphere lies in `W^{1,p}` for every `p < 3`, but for `2 ≤ p < 3` it is not a `W^{1,p}`-limit
of smooth sphere-valued maps.

## Main declarations

* `TauCeti.MemW1pLoc.exists_seq_contDiffOn_mapsTo_tendsto`: approximation of `u ∈ W^{1,p}_loc`,
  `d ≤ p < ∞`, with values in a smooth retract `K`, by `Cⁿ` maps with values in `K`.

## References

* R. Schoen and K. Uhlenbeck, *Boundary regularity and the Dirichlet problem for harmonic maps*,
  J. Differential Geom. 18 (1983), 253–268, §4.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 3.2.
* F. Bethuel and X. M. Zheng, *Density of smooth functions between two manifolds in Sobolev
  spaces*, J. Funct. Anal. 80 (1988), 60–75 (the counterexample for `p < d`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace ContinuousLinearMap
open scoped Convolution ENNReal NNReal Topology

namespace TauCeti

/-! ### Composition with a retraction under almost everywhere convergence -/

section Retraction

variable {α F : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup F]

/-- **Composition with a continuous retraction converges in `Lᵖ`.** Let `π` be continuous on an
open `N ⊇ K`, map `N` into the compact set `K`, and fix `K` pointwise. If `m k → u` almost
everywhere, with `u ∈ K` and every `m k ∈ N` almost everywhere, then `π ∘ m k → u` in `Lᵖ` for a
finite measure and `p < ∞`. -/
private theorem tendsto_eLpNorm_comp_sub_of_ae_tendsto [IsFiniteMeasure ν] {p : ℝ≥0∞}
    (hp : p ≠ ∞) {K N : Set F} {π : F → F} (hK : IsCompact K) (hKN : K ⊆ N) (hN : IsOpen N)
    (hπc : ContinuousOn π N)
    (hπN : MapsTo π N K) (hπK : ∀ y ∈ K, π y = y) {m : ℕ → α → F} {u : α → F}
    (hm : ∀ k, AEStronglyMeasurable (fun x => π (m k x)) ν) (huK : ∀ᵐ x ∂ν, u x ∈ K)
    (hmN : ∀ k, ∀ᵐ x ∂ν, m k x ∈ N)
    (hae : ∀ᵐ x ∂ν, Tendsto (fun k => m k x) atTop (𝓝 (u x))) :
    Tendsto (fun k => eLpNorm (fun x => π (m k x) - u x) p ν) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine tendsto_eLpNorm_sub_of_ae_tendsto hp (f := fun k x => π (m k x)) (C := 1)
    (Eventually.of_forall hm) (memLp_const (2 * R)) (Eventually.of_forall fun k => ?_) ?_
  · filter_upwards [huK, hmN k] with x hxK hxN
    rw [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le, Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans ((add_le_add (hR _ (hπN hxN)) (hR _ hxK)).trans_eq
      (two_mul R).symm) |>.trans (le_abs_self _)
  · filter_upwards [hae, huK] with x hx hxK
    have h := ((hπc.continuousAt (hN.mem_nhds (hKN hxK))).tendsto).comp hx
    rwa [hπK _ hxK] at h

end Retraction

/-! ### Approximation -/

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The smooth bump centred at `0` with outer radius `r` and inner radius `r / 2`. -/
private def halfBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : E) :=
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

/-- The mollification of `f` by a normalized bump `φ` at `x` is the weighted average
`∫ ρ f` with the weight `ρ = φ(x - ·)` of integral one, which vanishes off `B(x, R)`, `R` the outer
radius of `φ`, and is bounded there by `2ᵈ / μ(B(x, R))` when the inner radius is at least `R / 2`.
These are the weights of `TauCeti.MemW1pLoc.exists_pos_forall_infEDist_integral_smul_lt`. -/
private theorem normed_convolution_eq_integral_smul (φ : ContDiffBump (0 : E))
    (hφ : φ.rOut ≤ 2 * φ.rIn) (f : E → F) (x : E) :
    (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x = ∫ y, φ.normed μ (x - y) • f y ∂μ ∧
      (∀ y ∉ ball x φ.rOut, φ.normed μ (x - y) = 0) ∧
      (∀ y, ‖φ.normed μ (x - y)‖ ≤ ((2 ^ finrank ℝ E : ℝ≥0) : ℝ) / μ.real (ball x φ.rOut)) ∧
      ∫ y, φ.normed μ (x - y) ∂μ = 1 := by
  refine ⟨by simp only [convolution_eq_swap, lsmul_apply], fun y hy => ?_, fun y => ?_, ?_⟩
  · refine Function.notMem_support.1 fun h => hy ?_
    rw [φ.support_normed_eq, mem_ball, dist_zero_right] at h
    rwa [mem_ball, dist_comm, dist_eq_norm]
  · rw [Real.norm_of_nonneg (φ.nonneg_normed _), NNReal.coe_pow, NNReal.coe_ofNat]
    refine (φ.normed_le_div_measure_closedBall_rOut μ 2 hφ _).trans_eq ?_
    rw [Measure.real, Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball,
      Measure.addHaar_ball_center μ x]
  · rw [integral_sub_left_eq_self (φ.normed μ) μ x, φ.integral_normed]

/-- **Mollifications stay near `K`.** Let `u ∈ W^{1,d}_loc(Ω; F)` take values in `K` almost
everywhere, and let `U` be open with compact closure in `Ω`. Mollify the extension by zero of `u`
from a set `V` by bumps `φ j` with outer radii tending to zero and `rOut ≤ 2 rIn`, such that the
closed balls of radius `rOut` about points of `U` lie in `V`. Then for every `ε > 0` and all large
`j` the mollifications take values within `ε` of `K` on `U`. -/
private theorem MemW1pLoc.eventually_forall_infEDist_normed_convolution_lt
    [FiniteDimensional ℝ F] {Ω U : Opens E} {u : E → F} {K : Set F}
    (hud : MemW1pLoc (finrank ℝ E) Ω u μ) (huK : ∀ᵐ x ∂μ.restrict Ω, u x ∈ K)
    (hU : IsCompact (closure (U : Set E))) (hUΩ : closure (U : Set E) ⊆ Ω) {V : Set E}
    {φ : ℕ → ContDiffBump (0 : E)} (hφ : ∀ j, (φ j).rOut ≤ 2 * (φ j).rIn)
    (hr0 : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0))
    (hball : ∀ j, ∀ x ∈ U, closedBall x (φ j).rOut ⊆ V) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ U, infEDist (((φ j).normed μ ⋆[lsmul ℝ ℝ, μ] V.indicator u) x) K < ε := by
  -- Each value is an average of `u` over `B(x, rOut)` with a weight as in the mean oscillation
  -- bound, so it lies near `K` once `rOut` is small.
  obtain ⟨r₀, hr₀, hr₀K⟩ :=
    hud.exists_pos_forall_infEDist_integral_smul_lt huK hU hUΩ (2 ^ finrank ℝ E) hε
  filter_upwards [hr0.eventually (gt_mem_nhds hr₀)] with j hj x hx
  obtain ⟨hconv, hsupp, hbound, hint⟩ :=
    normed_convolution_eq_integral_smul (μ := μ) (φ j) (hφ j) (V.indicator u) x
  have hint_eq : ∫ y, (φ j).normed μ (x - y) • V.indicator u y ∂μ =
      ∫ y, (φ j).normed μ (x - y) • u y ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ball x (φ j).rOut
    · simp [indicator_of_mem (hball j x hx (ball_subset_closedBall hy))]
    · simp [hsupp y hy]
  rw [hconv, hint_eq]
  exact hr₀K x (subset_closure hx) _ hj.le _ hsupp (fun y _ => hbound y) hint

/-- **Fine mollifications.** For `u ∈ W^{1,p}_loc(Ω; F)` with weak derivative `Du`, `1 ≤ p < ∞`,
and an open `U` with compact closure in `Ω`, there are smooth maps `m j`, the mollifications of
`u` at scales tending to zero, whose derivatives `Dm j` on `U` are the mollifications of `Du` and
converge to `Du` in `Lᵖ(U)`, while `m j → u` in `Lᵖ(U)`. If moreover `u ∈ W^{1,d}_loc(Ω; F)`
takes values in `K` almost everywhere, then for every `ε > 0` and all large `j` the values of `m j`
on `U` lie within `ε` of `K`: they are averages of `u` over small balls
(`TauCeti.MemW1pLoc.exists_pos_forall_infEDist_integral_smul_lt`). -/
private theorem MemW1pLoc.exists_seq_mollification [FiniteDimensional ℝ F] {p : ℝ≥0∞}
    {Ω U : Opens E} {u : E → F}
    {Du : E → E →L[ℝ] F} (hu : MemW1pLoc p Ω u μ) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hDu : HasWeakFDerivOn μ Ω u Du) (hU : IsCompact (closure (U : Set E)))
    (hUΩ : closure (U : Set E) ⊆ Ω) {K : Set F} (hud : MemW1pLoc (finrank ℝ E) Ω u μ)
    (huK : ∀ᵐ x ∂μ.restrict Ω, u x ∈ K) :
    ∃ m : ℕ → E → F, ∃ Dm : ℕ → E → E →L[ℝ] F, (∀ j, ContDiff ℝ (⊤ : ℕ∞) (m j)) ∧
      (∀ j, Continuous (Dm j)) ∧ (∀ j, ∀ x ∈ U, fderiv ℝ (m j) x = Dm j x) ∧
      Tendsto (fun j => eLpNorm (m j - u) p (μ.restrict U)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (Dm j - Du) p (μ.restrict U)) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ x ∈ U, infEDist (m j x) K < ε := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have : CompleteSpace F := hu.completeSpace
  -- Mollify the extensions by zero of `u` and `Du` from a neighbourhood `V` of `closure U`, at
  -- radii below the distance `δ` from `closure U` to the complement of `V`.
  obtain ⟨V, hVo, hUV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hU Ω.isOpen hUΩ
  obtain ⟨δ, hδ, hδV⟩ := hU.exists_cthickening_subset_open hVo hUV
  have huV : MemLp u p (μ.restrict V) := hu.memLpLoc.memLp_restrict_of_isCompact_closure hVc hVΩ
  have hDuV : MemLp Du p (μ.restrict V) :=
    (hu.memLpLoc_of_hasWeakFDerivOn hDu).memLp_restrict_of_isCompact_closure hVc hVΩ
  have hw : MemLp (V.indicator u) p μ :=
    (memLp_indicator_iff_restrict hVo.measurableSet.nullMeasurableSet).2 huV
  have hW : MemLp (V.indicator Du) p μ :=
    (memLp_indicator_iff_restrict hVo.measurableSet.nullMeasurableSet).2 hDuV
  have hwW : HasWeakFDerivOn μ ⟨V, hVo⟩ (V.indicator u) (V.indicator Du) :=
    (hDu.mono (show (⟨V, hVo⟩ : Opens E) ≤ Ω from subset_closure.trans hVΩ)).indicator
  set r : ℕ → ℝ := fun j => δ / (j + 2)
  have hr : ∀ j, 0 < r j := fun j => div_pos hδ (by positivity)
  have hrδ : ∀ j, r j ≤ δ := fun j =>
    div_le_self hδ.le (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  set φ : ℕ → ContDiffBump (0 : E) := fun j => halfBump (r j) (hr j)
  have hφ : ∀ j, (φ j).rOut ≤ 2 * (φ j).rIn := fun j => by
    simp only [φ, halfBump]; linarith
  -- Closed balls of radius `r j` about points of `U` lie in `V`.
  have hball : ∀ j, ∀ x ∈ U, closedBall x (r j) ⊆ V := fun j x hx =>
    (closedBall_subset_closedBall (hrδ j)).trans
      ((closedBall_subset_cthickening (subset_closure hx) δ).trans hδV)
  refine ⟨fun j => (φ j).normed μ ⋆[lsmul ℝ ℝ, μ] V.indicator u,
    fun j => (φ j).normed μ ⋆[lsmul ℝ ℝ, μ] V.indicator Du, fun j => ?_, fun j => ?_,
    fun j x hx => ?_, ?_, ?_, fun ε hε => ?_⟩
  · exact (φ j).hasCompactSupport_normed.contDiff_convolution_left _ (φ j).contDiff_normed
      (hw.locallyIntegrable hp1)
  · exact (φ j).hasCompactSupport_normed.continuous_convolution_left _ (φ j).continuous_normed
      (hW.locallyIntegrable hp1)
  · refine hwW.fderiv_convolution_left (hw.locallyIntegrable hp1) (hW.locallyIntegrable hp1) _
      (φ j).contDiff_normed (φ j).hasCompactSupport_normed x fun y hy => hball j x hx ?_
    rw [(φ j).tsupport_normed_eq, mem_closedBall, dist_zero_right] at hy
    rwa [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
  · refine (tendsto_eLpNorm_normed_convolution_sub_restrict hp (phi := φ) hr0 hδ
      (hw.restrict _)).congr fun j => eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    simp [indicator_of_mem (hUV (subset_closure hx))]
  · refine (tendsto_eLpNorm_normed_convolution_sub_restrict hp (phi := φ) hr0 hδ
      (hW.restrict _)).congr fun j => eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    simp [indicator_of_mem (hUV (subset_closure hx))]
  · exact hud.eventually_forall_infEDist_normed_convolution_lt huK hU hUΩ hφ hr0 hball hε

omit [Nontrivial E] in
/-- **Limits of `C¹` approximations identify the weak derivative.** On an open `U` of finite
measure, if `C¹` maps `v k` converge to `u` and their derivatives converge to `T` in `Lᵖ(U)`,
`1 ≤ p`, then `T` is a weak derivative of `u` on `U`. -/
private theorem hasWeakFDerivOn_of_tendsto_eLpNorm [CompleteSpace F] {U : Opens E}
    [IsFiniteMeasure (μ.restrict U)]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {v : ℕ → E → F} {u : E → F} {T : E → E →L[ℝ] F}
    (hv : ∀ k, ContDiffOn ℝ 1 (v k) U) (hu : MemLp u p (μ.restrict U))
    (hT : MemLp T p (μ.restrict U))
    (hvt : Tendsto (fun k => eLpNorm (v k - u) p (μ.restrict U)) atTop (𝓝 0))
    (hTt : Tendsto (fun k => eLpNorm (fun x => fderiv ℝ (v k) x - T x) p (μ.restrict U)) atTop
      (𝓝 0)) :
    HasWeakFDerivOn μ U u T :=
  have hUm : MeasurableSet (U : Set E) := U.isOpen.measurableSet
  hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
    (IntegrableOn.locallyIntegrableOn (hu.integrable hp1))
    (fun w => IntegrableOn.locallyIntegrableOn ((hT.integrable hp1).apply_continuousLinearMap w))
    (fun k => (hv k).hasWeakFDerivOn_fderiv)
    ((MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm hp1 hvt).congr fun k =>
      eLpNorm_one_eq_lintegral_eNorm
        (((hv k).continuousOn.aestronglyMeasurable hUm).sub hu.aestronglyMeasurable))
    ((MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm hp1 hTt).congr fun k =>
      eLpNorm_one_eq_lintegral_eNorm
        ((((hv k).continuousOn_fderiv_of_isOpen U.isOpen le_rfl).aestronglyMeasurable hUm).sub
          hT.aestronglyMeasurable))

omit [Nontrivial E] in
/-- **Composing approximations with a retraction.** On an open `U` of finite measure, let
`u ∈ Lᵖ(U)`, `1 ≤ p < ∞`, have a weak derivative `Du ∈ Lᵖ(U)` and take values in a compact set `K`
almost everywhere. Let `π`, of class `Cⁿ` with `n ≥ 1` on an open `N ⊇ K`, map `N` into `K` and fix
`K` pointwise. If smooth maps `w k`, with values on `U` in a compact set `C` with `K ⊆ C ⊆ N`,
converge to `u` almost everywhere on `U` and their derivatives `Dw k` converge to `Du` in `Lᵖ(U)`,
then the maps `π ∘ w k` are of class `Cⁿ` on `U` and converge to `u` in `W^{1,p}(U)`. -/
private theorem tendsto_eLpNorm_retraction_comp [CompleteSpace F] {U : Opens E}
    [IsFiniteMeasure (μ.restrict U)] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {n : ℕ∞}
    {K N C : Set F} {π : F → F} (hK : IsCompact K) (hN : IsOpen N) (hKN : K ⊆ N)
    (hC : IsCompact C) (hKC : K ⊆ C) (hCN : C ⊆ N) (hπ : ContDiffOn ℝ n π N) (hn : 1 ≤ n)
    (hπN : MapsTo π N K) (hπK : ∀ y ∈ K, π y = y) {u : E → F} {Du : E → E →L[ℝ] F}
    (hu : MemLp u p (μ.restrict U)) (hDu : HasWeakFDerivOn μ U u Du)
    (hDuU : MemLp Du p (μ.restrict U)) (huK : ∀ᵐ x ∂μ.restrict U, u x ∈ K)
    {w : ℕ → E → F} {Dw : ℕ → E → E →L[ℝ] F} (hw : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (w k))
    (hDwc : ∀ k, Continuous (Dw k)) (hDw : ∀ k, ∀ x ∈ U, fderiv ℝ (w k) x = Dw k x)
    (hwC : ∀ k, MapsTo (w k) U C)
    (hae : ∀ᵐ x ∂μ.restrict U, Tendsto (fun k => w k x) atTop (𝓝 (u x)))
    (hDwt : Tendsto (fun k => eLpNorm (Dw k - Du) p (μ.restrict U)) atTop (𝓝 0)) :
    (∀ k, ContDiffOn ℝ n (π ∘ w k) U) ∧
      Tendsto (fun k => eLpNorm (π ∘ w k - u) p (μ.restrict U)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => fderiv ℝ (π ∘ w k) x - Du x) p (μ.restrict U)) atTop
        (𝓝 0) := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := (zero_lt_one.trans_le (by exact_mod_cast hn)).ne'
  have hUm : MeasurableSet (U : Set E) := U.isOpen.measurableSet
  have hwN : ∀ k, MapsTo (w k) U N := fun k => (hwC k).mono_right hCN
  -- `Dπ` is continuous on `N`, hence bounded by some `M` on `C`.
  have hDπ : ContinuousOn (fderiv ℝ π) N :=
    hπ.continuousOn_fderiv_of_isOpen hN (by exact_mod_cast hn)
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ∀ y ∈ C, ‖fderiv ℝ π y‖ ≤ M := by
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (hDπ.mono hCN)
    exact ⟨M.toNNReal, fun y hy => (hM y hy).trans (Real.le_coe_toNNReal M)⟩
  have hv : ∀ k, ContDiffOn ℝ n (π ∘ w k) U := fun k =>
    hπ.comp ((hw k).contDiffOn.of_le (by exact_mod_cast le_top)) (hwN k)
  -- The chain rule on `U`.
  have hfd : ∀ k, ∀ x ∈ U, fderiv ℝ (π ∘ w k) x = (fderiv ℝ π (w k x)).comp (Dw k x) :=
    fun k x hx => by
      rw [fderiv_comp x ((hπ.differentiableOn hn0).differentiableAt (hN.mem_nhds (hwN k hx)))
        ((hw k).differentiable (by simp) x), hDw k x hx]
  have hA : ∀ k, AEStronglyMeasurable (fun x => fderiv ℝ π (w k x)) (μ.restrict U) :=
    fun k => (hDπ.comp (hw k).continuous.continuousOn (hwN k)).aestronglyMeasurable hUm
  -- `Dπ(w k) → Dπ(u)` almost everywhere on `U`.
  have hAA : ∀ᵐ x ∂μ.restrict U,
      Tendsto (fun k => fderiv ℝ π (w k x)) atTop (𝓝 (fderiv ℝ π (u x))) := by
    filter_upwards [hae, huK] with x hx hxK
    exact (hDπ.continuousAt (hN.mem_nhds (hKN hxK))).tendsto.comp hx
  -- `Dπ(w k) ∘ Dw k → T := Dπ(u) ∘ Du` in `Lᵖ(U)`.
  set T : E → E →L[ℝ] F := fun x => (fderiv ℝ π (u x)).comp (Du x)
  have hTt : Tendsto (fun k => eLpNorm (fun x => fderiv ℝ (π ∘ w k) x - T x) p
      (μ.restrict U)) atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_clm_comp_sub_clm_comp_of_ae_tendsto hp (Eventually.of_forall hA)
      (Eventually.of_forall fun k => (ae_restrict_mem hUm).mono fun x hx => hM _ (hwC k hx))
      hAA (Eventually.of_forall fun k => (hDwc k).aestronglyMeasurable) hDwt
      hDuU).congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hUm] with x hx
    simp only [T, hfd k x hx]
  -- `π ∘ w k → u` in `Lᵖ(U)`.
  have hvt : Tendsto (fun k => eLpNorm (π ∘ w k - u) p (μ.restrict U)) atTop (𝓝 0) :=
    tendsto_eLpNorm_comp_sub_of_ae_tendsto hp hK hKN hN hπ.continuousOn hπN hπK
      (fun k => ((hv k).continuousOn).aestronglyMeasurable hUm) huK
      (fun k => (ae_restrict_mem hUm).mono (hwN k)) hae
  -- Weak derivatives pass to the limit, so `T` is a weak derivative of `u` on `U`, and `T = Du`
  -- almost everywhere on `U`.
  have hTm : AEStronglyMeasurable T (μ.restrict U) :=
    (ContinuousLinearMap.compL ℝ E F F).continuous₂.comp_aestronglyMeasurable₂
      (aestronglyMeasurable_of_tendsto_ae atTop hA hAA) hDuU.aestronglyMeasurable
  have hTLp : MemLp T p (μ.restrict U) := hDuU.of_le_mul (c := M) hTm (by
    filter_upwards [huK] with x hx
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hM _ (hKC hx)) (norm_nonneg _)))
  have hTDu : T =ᵐ[μ.restrict U] Du :=
    (hasWeakFDerivOn_of_tendsto_eLpNorm hp1 (fun k => (hv k).of_le (by exact_mod_cast hn))
      hu hTLp hvt hTt).ae_eq hDu
  exact ⟨hv, hvt, hTt.congr fun k => eLpNorm_congr_ae (hTDu.mono fun x hx => by rw [hx])⟩

omit [Nontrivial E] in
/-- **Smooth approximation of critical Sobolev maps into a smooth retract.** Let `E` have
dimension `d` and let `u ∈ W^{1,p}_loc(Ω; F)`, `d ≤ p < ∞`, with weak derivative `Du`, take
values in a compact set `K ⊆ F` almost everywhere. Let `π`, of class `Cⁿ` with `n ≥ 1` on an open
`N ⊇ K`, map `N` into `K` and fix `K` pointwise. Then for every open `U` whose closure is compact
and contained in `Ω`, there are maps `v j`, of class `Cⁿ` on `U` with values in `K`, converging to
`u` in `W^{1,p}(U)`: `v j → u` and `Dv j → Du` in `Lᵖ(U)`. The maps are `π ∘ (φⱼ ⋆ u)` for fine
mollifications `φⱼ ⋆ u`. -/
theorem MemW1pLoc.exists_seq_contDiffOn_mapsTo_tendsto [FiniteDimensional ℝ F] {p : ℝ≥0∞}
    {n : ℕ∞} {Ω U : Opens E} {u : E → F} {Du : E → E →L[ℝ] F} {K N : Set F} {π : F → F}
    (hu : MemW1pLoc p Ω u μ) (hdp : (finrank ℝ E : ℝ≥0∞) ≤ p) (hp : p ≠ ∞)
    (hDu : HasWeakFDerivOn μ Ω u Du) (hK : IsCompact K) (huK : ∀ᵐ x ∂μ.restrict Ω, u x ∈ K)
    (hN : IsOpen N) (hKN : K ⊆ N) (hπ : ContDiffOn ℝ n π N) (hn : 1 ≤ n) (hπN : MapsTo π N K)
    (hπK : ∀ y ∈ K, π y = y) (hU : IsCompact (closure (U : Set E)))
    (hUΩ : closure (U : Set E) ⊆ Ω) :
    ∃ v : ℕ → E → F, (∀ j, ContDiffOn ℝ n (v j) U) ∧ (∀ j, MapsTo (v j) U K) ∧
      Tendsto (fun j => eLpNorm (v j - u) p (μ.restrict U)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => fderiv ℝ (v j) x - Du x) p (μ.restrict U)) atTop
        (𝓝 0) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension `0`, `u` is constant, hence smooth, and every derivative vanishes.
    have hD : ∀ x, fderiv ℝ u x - Du x = 0 := fun x => ContinuousLinearMap.ext fun w => by
      rw [Subsingleton.elim w 0, map_zero, map_zero]
    refine ⟨fun _ => u, fun _ => (contDiffOn_const (c := u 0)).congr fun x _ => by
      rw [Subsingleton.elim x 0], fun _ x hx => ?_, by simp,
      tendsto_const_nhds.congr fun _ => by
        rw [funext hD]; exact (eLpNorm_zero (ε := E →L[ℝ] F)).symm⟩
    have : μ.restrict Ω ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact (Ω.isOpen.measure_pos μ ⟨x, hUΩ (subset_closure hx)⟩).ne'
    have := ae_neBot.2 this
    obtain ⟨y, hy⟩ := huK.exists
    rwa [Subsingleton.elim x y]
  have hp1 : 1 ≤ p := le_trans (by exact_mod_cast finrank_pos) hdp
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt hU.measure_lt_top).ne
  have huKU : ∀ᵐ x ∂μ.restrict U, u x ∈ K :=
    ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hUΩ) huK
  -- Fine mollifications `m j` of `u`; from some `j₀` on they take values on `U` in the compact
  -- `η`-neighbourhood of `K`, which lies in `N`.
  obtain ⟨η, hη, hηN⟩ := hK.exists_cthickening_subset_open hN hKN
  obtain ⟨m, Dm, hm, hDmc, hDm, hmu, hDmDu, hnear⟩ :=
    hu.exists_seq_mollification hp1 hp hDu hU hUΩ (hu.mono_exponent hdp) huK
  obtain ⟨j₀, hmK⟩ := eventually_atTop.1 (hnear _ (ENNReal.ofReal_pos.2 hη))
  -- A subsequence `m (J k)`, `J k ≥ j₀`, converges to `u` almost everywhere on `U`.
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le hp1).ne' hmu).exists_seq_tendsto_ae
  set J : ℕ → ℕ := fun k => ns (k + j₀)
  have hJ : ∀ k, j₀ ≤ J k := fun k => (Nat.le_add_left _ _).trans (hns.id_le _)
  have hJt : Tendsto J atTop atTop := hns.tendsto_atTop.comp (tendsto_add_atTop_nat j₀)
  have hmC : ∀ k, MapsTo (m (J k)) U (cthickening η K) := fun k x hx =>
    thickening_subset_cthickening _ _ (mem_thickening_iff_infEDist_lt.2 (hmK _ (hJ k) x hx))
  obtain ⟨hv, hvt, hDvt⟩ := tendsto_eLpNorm_retraction_comp hp1 hp hK hN hKN hK.cthickening
    (self_subset_cthickening _) hηN hπ hn hπN hπK
    (hu.memLpLoc.memLp_restrict_of_isCompact_closure hU hUΩ) (hDu.mono (subset_closure.trans hUΩ))
    ((hu.memLpLoc_of_hasWeakFDerivOn hDu).memLp_restrict_of_isCompact_closure hU hUΩ) huKU
    (fun k => hm (J k)) (fun k => hDmc (J k)) (fun k => hDm (J k)) hmC
    (hae.mono fun x hx => hx.comp (tendsto_add_atTop_nat j₀)) (hDmDu.comp hJt)
  exact ⟨fun k => π ∘ m (J k), hv, fun k x hx => hπN (hηN (hmC k hx)), hvt, hDvt⟩

end TauCeti
