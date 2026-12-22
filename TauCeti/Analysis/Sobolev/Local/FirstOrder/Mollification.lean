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
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Sobolev.Mollification.Interior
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
  `TauCeti.MemW1pLoc.tendsto_eLpNorm_fderiv_normed_convolution_sub`);
* if `u` is continuous on `Ω`, then `φ i ⋆ u → u` uniformly on `s`
  (`ContDiffBump.tendstoUniformlyOn_normed_convolution_of_continuousOn`, with no weak derivative).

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

/-- **Mollification commutes with the weak derivative.** Let `Du` be a weak derivative of `u` on
`Ω`. At a point `x` whose closed ball of radius `φ.rOut` lies in `Ω`, the mollification of `u` has
as derivative the mollification of `Du`. Only the local integrability of `u` and `Du` on `Ω`, which
is part of weak differentiability, is used. -/
theorem HasWeakFDerivOn.hasFDerivAt_normed_convolution (h : HasWeakFDerivOn μ Ω u Du)
    (φ : ContDiffBump (0 : E)) {x : E} (hx : closedBall x φ.rOut ⊆ Ω) :
    HasFDerivAt (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] Du) x) x := by
  -- On an open `W` with compact closure in `Ω`, both `u` and `Du` are integrable.
  obtain ⟨W, hWo, hxW, hWΩ, hWc⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_closedBall x φ.rOut) Ω.isOpen hx
  have hW : HasWeakFDerivOn μ ⟨W, hWo⟩ u Du := h.mono (subset_closure.trans hWΩ)
  have hu : MemLp u 1 (μ.restrict W) := memLp_one_iff_integrable.2
    ((h.locallyIntegrableOn.integrableOn_compact_subset hWΩ hWc).mono_set subset_closure)
  have hDu : MemLp Du 1 (μ.restrict W) := memLp_one_iff_integrable.2
    ((h.locallyIntegrableOn_deriv.integrableOn_compact_subset hWΩ hWc).mono_set subset_closure)
  have key := hW.hasFDerivAt_indicator_convolution_normed (Omega := ⟨W, hWo⟩) hu hDu le_rfl le_rfl
    φ x hxW
  rw [convolution_flip, convolution_flip] at key
  -- Near `x`, the mollifications read `u` and `Du` on `W` only.
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall x φ.rOut).exists_thickening_subset_open hWo hxW
  have hread (y : E) (hy : y ∈ ball x δ) (t : E) (ht : t ∈ support (φ.normed μ)) : y - t ∈ W := by
    rw [φ.support_normed_eq, mem_ball_zero_iff] at ht
    refine hδW (mem_thickening_iff.2 ⟨x - t, ?_, ?_⟩)
    · simpa [dist_eq_norm] using ht.le
    · rwa [dist_sub_right]
  rw [Opens.coe_mk, convolution_indicator_eq_of_forall_sub_mem _
    (hread x (mem_ball_self hδ))] at key
  exact key.congr_of_eventuallyEq <| eventually_of_mem (ball_mem_nhds x hδ) fun y hy ↦
    (convolution_indicator_eq_of_forall_sub_mem _ (hread y hy)).symm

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

/-- **The derivatives of the mollifications converge in `Lᵖ(s)`.** For `p < ∞` and
`u ∈ W^{1,p}_loc(Ω; F)` with weak derivative `Du`, the derivatives of the mollifications of `u`
converge to `Du` in `Lᵖ(s)`, for every set `s` with compact closure in `Ω`. -/
theorem MemW1pLoc.tendsto_eLpNorm_fderiv_normed_convolution_sub (hu : MemW1pLoc p Ω u μ)
    (hDu : HasWeakFDerivOn μ Ω u Du) (hp : p ≠ ∞) (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0))
    (hs : IsCompact (closure s)) (hsΩ : closure s ⊆ Ω) :
    Tendsto (fun i ↦ eLpNorm (fderiv ℝ ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] u) - Du) p
      (μ.restrict s)) l (𝓝 0) := by
  have := hu.completeSpace
  -- Enlarge `s` to its closure `t`, which is measurable.
  set t := closure s with ht
  have hst : s ⊆ t := subset_closure
  have htc : IsCompact (closure t) := by rwa [ht, closure_closure]
  have htΩ : closure t ⊆ Ω := by rwa [ht, closure_closure]
  suffices h : Tendsto (fun i ↦ eLpNorm (fderiv ℝ ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] u) - Du) p
      (μ.restrict t)) l (𝓝 0) from
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) fun _ ↦
      eLpNorm_mono_measure _ (Measure.restrict_mono hst le_rfl)
  have key : Tendsto (fun i ↦ eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] Du - Du) p (μ.restrict t)) l
      (𝓝 0) :=
    (hu.memLpLoc_of_hasWeakFDerivOn hDu).tendsto_eLpNorm_normed_convolution_sub
      hDu.locallyIntegrableOn_deriv hp Ω.isOpen hφ htc htΩ
  refine key.congr' ?_
  filter_upwards [hDu.eventually_contDiffAt_and_hasFDerivAt_normed_convolution hφ htc
    htΩ] with i hi
  refine eLpNorm_congr_ae ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx ↦ ?_)
  rw [Pi.sub_apply, Pi.sub_apply, (hi x hx).2.fderiv]

end Eventually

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
  -- Replace `u` by its zero extension from an open `W` with `closure s ⊆ W` and compact closure in
  -- `Ω`, which is integrable, so that its mollifications are smooth everywhere.
  obtain ⟨W, hWo, hsW, hWΩ, hWc⟩ := exists_open_between_and_isCompact_closure hs Ω.isOpen hsΩ
  have hWu : EqOn (W.indicator u) u W := fun x hx ↦ indicator_of_mem hx u
  have hle : (⟨W, hWo⟩ : Opens E) ≤ Ω := subset_closure.trans hWΩ
  have hw : MemW1pLoc p ⟨W, hWo⟩ (W.indicator u) μ := hu.congr_mono hWu hle
  have hDw : HasWeakFDerivOn μ ⟨W, hWo⟩ (W.indicator u) Du := (hDu.mono hle).congr_ae
    (ae_restrict_of_forall_mem hWo.measurableSet fun x hx ↦ (hWu hx).symm)
  have hint : LocallyIntegrable (W.indicator u) μ := by
    refine Integrable.locallyIntegrable ((integrable_indicator_iff hWo.measurableSet).2 ?_)
    exact (hu.locallyIntegrableOn.integrableOn_compact_subset hWΩ hWc).mono_set subset_closure
  have hφ := ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) one_pos
  have hsu : EqOn (W.indicator u) u s := hWu.mono (subset_closure.trans hsW)
  have hsW' : ∀ᵐ x ∂μ.restrict s, x ∈ W :=
    ae_mono (Measure.restrict_mono (subset_closure.trans hsW) le_rfl)
      (ae_restrict_mem hWo.measurableSet)
  refine ⟨fun n ↦ (ContDiffBump.shrinking one_pos n).normed μ ⋆[lsmul ℝ ℝ, μ] W.indicator u,
    fun n ↦ (ContDiffBump.hasCompactSupport_normed _).contDiff_convolution_left _
      (ContDiffBump.contDiff_normed _) hint,
    (hw.tendsto_eLpNorm_normed_convolution_sub hp hφ hs hsW).congr fun n ↦
      eLpNorm_congr_ae (hsW'.mono fun x hx ↦ ?_),
    hw.tendsto_eLpNorm_fderiv_normed_convolution_sub hDw hp hφ hs hsW, fun hc ↦ ?_⟩
  · rw [Pi.sub_apply, Pi.sub_apply, hWu hx]
  · exact ((ContDiffBump.tendstoUniformlyOn_normed_convolution_of_continuousOn hφ hs
      (hWo.mem_nhdsSet.2 hsW) ((hc.mono hle).congr hWu)).mono subset_closure).congr_right hsu

end TauCeti
