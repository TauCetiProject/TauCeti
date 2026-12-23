/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.MemLpLoc.Convolution
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Mollification in the first-order local Sobolev class

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open,
`F` a Banach space and `u ∈ W^{1,p}_loc(Ω; F)` (`TauCeti.MemW1pLoc`) with weak derivative `Du`.
Let `φ i` be smooth bumps centred at `0` with outer radii tending to `0`, and
`φ i ⋆ u = (φ i).normed μ ⋆[lsmul ℝ ℝ, μ] u` the mollifications, as Bochner convolutions. No
condition is imposed on `u` off `Ω`: at a point `x` with `closedBall x (φ i).rOut ⊆ Ω`, the
mollification only reads `u` on `Ω`.

Let `s` be a set whose closure is a compact subset of `Ω`. Then, for bumps of small radius,
`φ i ⋆ u` is smooth near every point of `s`, with derivative `φ i ⋆ Du`
(`TauCeti.HasWeakFDerivOn.eventually_contDiffAt_and_hasFDerivAt_normed_convolution`), and as the
radii tend to `0`:

* for `p < ∞`, `φ i ⋆ u → u` and `D(φ i ⋆ u) → Du` in `Lᵖ(s)`
  (`TauCeti.MemW1pLoc.tendsto_eLpNorm_normed_convolution_sub`,
  `TauCeti.HasWeakFDerivOn.tendsto_eLpNorm_fderiv_normed_convolution_sub`);
* if `u` is continuous on `Ω`, then `φ i ⋆ u → u` uniformly on `s`
  (`ContDiffBump.tendstoUniformlyOn_normed_convolution_of_continuousOn`, with no weak derivative).

The derivatives of the mollifications are bounded locally by `Du`: on a ball `B(x, t)`, the `Lᵖ`
norm of `D(φ ⋆ u)` is at most that of `Du` on `B(x, r) ⊆ Ω` once `φ` has outer radius at most
`r - t` (`TauCeti.HasWeakFDerivOn.eLpNorm_fderiv_normed_convolution_ball_le`).

In particular `u` is the limit in `W^{1,p}(s)` of functions that are smooth on all of `E`, and also
the uniform limit on `s` if `u` is continuous (`TauCeti.MemW1pLoc.exists_seq_contDiff_tendsto`).

At `p = ∞` the derivatives need not converge:
`TauCeti.Examples.Analysis.Sobolev.Local.MollificationAbs` treats `u(x) = |x|` on the line.

## References

* L. C. Evans, *Partial Differential Equations*, Appendix C.4 (mollifiers).
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Convolution ENNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {Ω : Opens E} {u : E → F}
  {Du : E → E →L[ℝ] F} {s : Set E}

section Eventually

variable {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : E)}

/-- **Smoothness of the mollifications.** Let `Du` be a weak derivative of `u` on `Ω` and `s` a set
with compact closure in `Ω`. For bumps `φ i` whose outer radii tend to `0`, the mollification of `u`
by `φ i` is eventually smooth at every point of `s`, with derivative the mollification of `Du`. -/
theorem HasWeakFDerivOn.eventually_contDiffAt_and_hasFDerivAt_normed_convolution
    (h : HasWeakFDerivOn μ Ω u Du) (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0))
    (hs : IsCompact (closure s)) (hsΩ : closure s ⊆ Ω) :
    ∀ᶠ i in l, ∀ x ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] u) x ∧
      HasFDerivAt ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] u)
        (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] Du) x) x := by
  obtain ⟨V, -, δ, hδ, -, hVΩ, hδV⟩ := hs.exists_isOpen_closedBall_subset Ω.isOpen hsΩ
  filter_upwards [hφ.eventually (eventually_le_nhds hδ)] with i hi x hx
  have hB : closedBall x (φ i).rOut ⊆ Ω :=
    (hδV x (subset_closure hx) _ hi).trans (subset_closure.trans hVΩ)
  refine ⟨(φ i).contDiff_normed.contDiffAt_convolution_left_of_locallyIntegrableOn ?_ Ω.isOpen
    h.locallyIntegrableOn hB, h.hasFDerivAt_normed_convolution (φ i) hB⟩
  rw [(φ i).support_normed_eq]
  exact ball_subset_closedBall

/-- **Mollifications converge in `Lᵖ(s)`.** For `p < ∞` and `u ∈ W^{1,p}_loc(Ω; F)`, the
mollifications of `u` converge to `u` in `Lᵖ(s)`, for every set `s` with compact closure in `Ω`. -/
theorem MemW1pLoc.tendsto_eLpNorm_normed_convolution_sub (hu : MemW1pLoc p Ω u μ) (hp : p ≠ ∞)
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) (hs : IsCompact (closure s))
    (hsΩ : closure s ⊆ Ω) :
    Tendsto (fun i ↦ eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] u - u) p (μ.restrict s)) l
      (𝓝 0) := by
  have := hu.completeSpace
  exact hu.memLpLoc.tendsto_eLpNorm_normed_convolution_sub hu.locallyIntegrableOn hp Ω.isOpen hφ hs
    hsΩ

/-- **The derivatives of the mollifications converge in `Lᵖ(s)`.** For `p < ∞` and a map `u` with
a weak derivative `Du ∈ Lᵖ_loc(Ω)`, the derivatives of the mollifications of `u` converge to `Du` in
`Lᵖ(s)`, for every set `s` with compact closure in `Ω`. Beyond the local integrability of `u`, which
is part of weak differentiability, no `Lᵖ` condition on `u` is needed. -/
theorem HasWeakFDerivOn.tendsto_eLpNorm_fderiv_normed_convolution_sub
    (h : HasWeakFDerivOn μ Ω u Du) (hDu : MemLpLoc p Ω Du μ) (hp : p ≠ ∞)
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) (hs : IsCompact (closure s)) (hsΩ : closure s ⊆ Ω) :
    Tendsto (fun i ↦ eLpNorm (fderiv ℝ ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] u) - Du) p
      (μ.restrict s)) l (𝓝 0) := by
  have := h.completeSpace
  -- Enlarge `s` to its closure `t`, which is measurable.
  set t := closure s with ht
  have hst : s ⊆ t := subset_closure
  have htc : IsCompact (closure t) := by rwa [ht, closure_closure]
  have htΩ : closure t ⊆ Ω := by rwa [ht, closure_closure]
  suffices hT : Tendsto (fun i ↦ eLpNorm (fderiv ℝ ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] u) - Du) p
      (μ.restrict t)) l (𝓝 0) from
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ ↦ zero_le) fun _ ↦
      eLpNorm_mono_measure _ (Measure.restrict_mono hst le_rfl)
  have key : Tendsto (fun i ↦ eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] Du - Du) p (μ.restrict t)) l
      (𝓝 0) :=
    hDu.tendsto_eLpNorm_normed_convolution_sub h.locallyIntegrableOn_deriv hp Ω.isOpen hφ htc htΩ
  refine key.congr' ?_
  obtain ⟨V, -, δ, hδ, -, hVΩ, hδV⟩ := hs.exists_isOpen_closedBall_subset Ω.isOpen hsΩ
  filter_upwards [hφ.eventually (eventually_le_nhds hδ)] with i hi
  refine eLpNorm_congr_ae ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx ↦ ?_)
  rw [Pi.sub_apply, Pi.sub_apply, h.fderiv_normed_convolution (φ i)
    ((hδV x hx _ hi).trans (subset_closure.trans hVΩ))]

end Eventually

/-- **The derivatives of the mollifications are bounded on smaller balls.** Let `Du` be a weak
derivative of `u` on `Ω`, let `ball x r ⊆ Ω`, and let `φ` be a bump of outer radius at most `r - t`.
For `1 ≤ p < ∞`, the derivative of the mollification of `u` by `φ` is bounded in `Lᵖ` on `ball x t`
by `Du` in `Lᵖ` on `ball x r`. -/
theorem HasWeakFDerivOn.eLpNorm_fderiv_normed_convolution_ball_le (h : HasWeakFDerivOn μ Ω u Du)
    (φ : ContDiffBump (0 : E)) {x : E} {r t : ℝ} (hB : ball x r ⊆ Ω) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hr : φ.rOut ≤ r - t) :
    eLpNorm (fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u)) p (μ.restrict (ball x t)) ≤
      eLpNorm Du p (μ.restrict (ball x r)) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hφ (y : E) (hy : y ∈ ball x t) : closedBall y φ.rOut ⊆ Ω := fun z hz ↦ hB <| by
    rw [mem_closedBall] at hz
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle z y x]
  calc eLpNorm (fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u)) p (μ.restrict (ball x t))
      = eLpNorm (φ.normed μ ⋆[lsmul ℝ ℝ, μ] Du) p (μ.restrict (ball x t)) :=
        eLpNorm_congr_ae ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦
          h.fderiv_normed_convolution φ (hφ y hy))
    _ ≤ eLpNorm Du p (μ.restrict (thickening (r - t) (ball x t))) :=
        eLpNorm_normed_convolution_restrict_le hp' φ hr Du
    _ ≤ eLpNorm Du p (μ.restrict (ball x r)) := by
        refine eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)
        exact (Metric.thickening_ball _ _ _).trans (ball_subset_ball (by linarith))

omit [μ.IsAddHaarMeasure] in
/-- **Truncation to an integrable map.** Let `u ∈ W^{1,p}_loc(Ω; F)` have the weak derivative `Du`,
and let `s` have compact closure in `Ω`. On some open neighbourhood `W ⊆ Ω` of the closure of `s`,
the zero extension of `u` from `W` agrees with `u`, belongs to `W^{1,p}_loc(W; F)` with the same
weak derivative, and is integrable. Its mollifications are therefore smooth on the whole space. -/
theorem MemW1pLoc.exists_integrable_indicator (hu : MemW1pLoc p Ω u μ)
    (hDu : HasWeakFDerivOn μ Ω u Du) (hs : IsCompact (closure s)) (hsΩ : closure s ⊆ Ω) :
    ∃ W : Opens E, closure s ⊆ W ∧ W ≤ Ω ∧ MemW1pLoc p W ((W : Set E).indicator u) μ ∧
      HasWeakFDerivOn μ W ((W : Set E).indicator u) Du ∧
        Integrable ((W : Set E).indicator u) μ := by
  obtain ⟨-, -, W, hsW, hle, -, -, -, hint, -, -⟩ := hDu.exists_open_memLp_indicator hs hsΩ
  have hWu : EqOn ((W : Set E).indicator u) u W := fun x hx ↦ indicator_of_mem hx u
  exact ⟨W, hsW, hle, hu.congr_mono hWu hle, (hDu.mono hle).congr_ae
    (ae_restrict_of_forall_mem W.isOpen.measurableSet fun x hx ↦ (hWu hx).symm),
    memLp_one_iff_integrable.1 hint⟩

/-- **Local approximation by smooth functions.** Let `p < ∞`, `u ∈ W^{1,p}_loc(Ω; F)` with weak
derivative `Du`, and `s` a set with compact closure in `Ω`. There are functions `v n`,
smooth on the whole space, with `v n → u` and `D(v n) → Du` in `Lᵖ(s)`. If `u` is continuous on
`Ω`, then also `v n → u` uniformly on `s`. -/
theorem MemW1pLoc.exists_seq_contDiff_tendsto (hu : MemW1pLoc p Ω u μ)
    (hDu : HasWeakFDerivOn μ Ω u Du) (hp : p ≠ ∞) (hs : IsCompact (closure s))
    (hsΩ : closure s ⊆ Ω) :
    ∃ v : ℕ → E → F, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n)) ∧
      Tendsto (fun n ↦ eLpNorm (v n - u) p (μ.restrict s)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fderiv ℝ (v n) - Du) p (μ.restrict s)) atTop (𝓝 0) ∧
      (ContinuousOn u Ω → TendstoUniformlyOn v u atTop s) := by
  have := hu.completeSpace
  -- Replace `u` by an integrable zero extension, whose mollifications are smooth everywhere.
  obtain ⟨W, hsW, hle, hw, hDw, hint⟩ := hu.exists_integrable_indicator hDu hs hsΩ
  have hWu : EqOn ((W : Set E).indicator u) u W := fun x hx ↦ indicator_of_mem hx u
  have hφ := ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) one_pos
  have hsu : EqOn ((W : Set E).indicator u) u s := hWu.mono (subset_closure.trans hsW)
  have hsW' : ∀ᵐ x ∂μ.restrict s, x ∈ W :=
    ae_mono (Measure.restrict_mono (subset_closure.trans hsW) le_rfl)
      (ae_restrict_mem W.isOpen.measurableSet)
  refine ⟨fun n ↦
      (ContDiffBump.shrinking one_pos n).normed μ ⋆[lsmul ℝ ℝ, μ] (W : Set E).indicator u,
    fun n ↦ (ContDiffBump.hasCompactSupport_normed _).contDiff_convolution_left _
      (ContDiffBump.contDiff_normed _) hint.locallyIntegrable,
    (hw.tendsto_eLpNorm_normed_convolution_sub hp hφ hs hsW).congr fun n ↦
      eLpNorm_congr_ae (hsW'.mono fun x hx ↦ ?_),
    hDw.tendsto_eLpNorm_fderiv_normed_convolution_sub (hw.memLpLoc_of_hasWeakFDerivOn hDw) hp hφ hs
      hsW, fun hc ↦ ?_⟩
  · rw [Pi.sub_apply, Pi.sub_apply, hWu hx]
  · exact ((ContDiffBump.tendstoUniformlyOn_normed_convolution_of_continuousOn hφ hs
      (W.isOpen.mem_nhdsSet.2 hsW) ((hc.mono hle).congr hWu)).mono subset_closure).congr_right hsu

end TauCeti
