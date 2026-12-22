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
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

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
  (`TauCeti.tendstoUniformlyOn_normed_convolution_of_isCompact_closure`).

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

variable {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : E)} {r : ι → ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For radii tending to `0`, the closed balls of these radii about the points of a
set with compact closure in `Ω` eventually lie in `Ω`. -/
private theorem eventually_forall_closedBall_subset
    (hr : Tendsto r l (𝓝 0)) (hs : IsCompact (closure s))
    (hsΩ : closure s ⊆ Ω) : ∀ᶠ i in l, ∀ x ∈ s, closedBall x (r i) ⊆ Ω := by
  obtain ⟨δ, hδ, hδΩ⟩ := hs.exists_cthickening_subset_open Ω.isOpen hsΩ
  filter_upwards [hr.eventually (eventually_le_nhds hδ)] with i hi x hx
  exact (closedBall_subset_closedBall hi).trans
    ((closedBall_subset_cthickening (subset_closure hx) δ).trans hδΩ)

/-- **Smoothness of the mollifications.** Let `Du` be a weak derivative of `u` on `Ω` and `s` a set
with compact closure in `Ω`. For bumps `φ i` whose outer radii tend to `0`, the mollification of `u`
by `φ i` is eventually smooth at every point of `s`, with derivative the mollification of `Du`. -/
theorem HasWeakFDerivOn.eventually_contDiffAt_and_hasFDerivAt_normed_convolution
    (h : HasWeakFDerivOn μ Ω u Du) (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0))
    (hs : IsCompact (closure s)) (hsΩ : closure s ⊆ Ω) :
    ∀ᶠ i in l, ∀ x ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] u) x ∧
      HasFDerivAt ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] u)
        (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] Du) x) x := by
  filter_upwards [eventually_forall_closedBall_subset hφ hs hsΩ] with i hi x hx
  refine ⟨(φ i).contDiff_normed.contDiffAt_convolution_left_of_locallyIntegrableOn ?_ Ω.isOpen
    h.locallyIntegrableOn (hi x hx), h.hasFDerivAt_normed_convolution (φ i) (hi x hx)⟩
  rw [(φ i).support_normed_eq]
  exact ball_subset_closedBall

variable [CompleteSpace F]

/-- **Local `Lᵖ` convergence of mollifications.** For `1 ≤ p < ∞` and `f` locally `Lᵖ` on `Ω`, the
mollifications of `f` by bumps whose outer radii tend to `0` converge to `f` in `Lᵖ(s)`, for every
set `s` with compact closure in `Ω`. -/
theorem MemLpLoc.tendsto_eLpNorm_normed_convolution_sub {f : E → F} (hf : MemLpLoc p Ω f μ)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0))
    (hs : IsCompact (closure s)) (hsΩ : closure s ⊆ Ω) :
    Tendsto (fun i ↦ eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] f - f) p (μ.restrict s)) l
      (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨δ, hδ, hδΩ⟩ := hs.exists_cthickening_subset_open Ω.isOpen hsΩ
  refine tendsto_eLpNorm_normed_convolution_sub_restrict hp' hφ hδ
    ((memLpLoc_iff.1 hf _ hδΩ hs.cthickening).mono_measure (Measure.restrict_mono ?_ le_rfl))
  exact (thickening_closure (s := s) ▸ thickening_subset_cthickening δ (closure s) :)

/-- **Local uniform convergence of mollifications.** If `f` is continuous on `Ω`, its mollifications
by bumps whose outer radii tend to `0` converge to `f` uniformly on every set with compact closure
in `Ω`. -/
theorem tendstoUniformlyOn_normed_convolution_of_isCompact_closure {f : E → F}
    (hf : ContinuousOn f Ω) (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0))
    (hs : IsCompact (closure s)) (hsΩ : closure s ⊆ Ω) :
    TendstoUniformlyOn (fun i ↦ (φ i).normed μ ⋆[lsmul ℝ ℝ, μ] f) f l s :=
  (ContDiffBump.tendstoUniformlyOn_normed_convolution_of_continuousOn hφ hs
    (Ω.isOpen.mem_nhdsSet.2 hsΩ) hf).mono subset_closure

/-- On a set of finite measure, convergence to `0` in `L¹` implies convergence to `0` in `Lᵖ` for
`p ≤ 1`. -/
private theorem tendsto_eLpNorm_restrict_zero_of_le_one {X G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] {ν : Measure X} {t : Set X} {g : ι → X → G} (hp : p ≤ 1) (ht : ν t ≠ ∞)
    (h : Tendsto (fun i ↦ eLpNorm (g i) 1 (ν.restrict t)) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (g i) p (ν.restrict t)) l (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually_ne ENNReal.zero_ne_top] with i hi
    have hm : AEStronglyMeasurable (g i) (ν.restrict t) := by
      by_contra hm
      exact hi (eLpNorm_of_not_aestronglyMeasurable hm)
    exact (eLpNorm_exponent_zero hm).symm
  · have hp1 : 1 ≤ p.toReal⁻¹ := (one_le_inv₀
      (ENNReal.toReal_pos hp0 (hp.trans_lt ENNReal.one_lt_top).ne)).2
        (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp)
    have hc : ν t ^ (p.toReal⁻¹ - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const h (Or.inr hc)) (fun _ ↦ zero_le) fun i ↦ ?_
    simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := g i) (μ := ν.restrict t) hp
      hp0.pos

omit [CompleteSpace F] in
/-- **Mollifications converge in `Lᵖ(s)`.** For `p < ∞` and `u ∈ W^{1,p}_loc(Ω; F)`, the
mollifications of `u` converge to `u` in `Lᵖ(s)`, for every set `s` with compact closure in `Ω`. -/
theorem MemW1pLoc.tendsto_eLpNorm_normed_convolution_sub (hu : MemW1pLoc p Ω u μ) (hp : p ≠ ∞)
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) (hs : IsCompact (closure s))
    (hsΩ : closure s ⊆ Ω) :
    Tendsto (fun i ↦ eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] u - u) p (μ.restrict s)) l
      (𝓝 0) := by
  have := hu.completeSpace
  rcases le_total 1 p with hp1 | hp1
  · exact hu.memLpLoc.tendsto_eLpNorm_normed_convolution_sub hp1 hp hφ hs hsΩ
  · have hu1 : MemLpLoc 1 Ω u μ :=
      (memLpLoc_one_iff_locallyIntegrableOn Ω.isOpen.isLocallyClosed).2 hu.locallyIntegrableOn
    exact tendsto_eLpNorm_restrict_zero_of_le_one hp1
      ((measure_mono subset_closure).trans_lt hs.measure_lt_top).ne
      (hu1.tendsto_eLpNorm_normed_convolution_sub le_rfl ENNReal.one_ne_top hφ hs hsΩ)

omit [CompleteSpace F] in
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
      (𝓝 0) := by
    rcases le_total 1 p with hp1 | hp1
    · exact (hu.memLpLoc_of_hasWeakFDerivOn hDu).tendsto_eLpNorm_normed_convolution_sub hp1 hp hφ
        htc htΩ
    · have hD1 : MemLpLoc 1 Ω Du μ := (memLpLoc_one_iff_locallyIntegrableOn
        Ω.isOpen.isLocallyClosed).2 hDu.locallyIntegrableOn_deriv
      exact tendsto_eLpNorm_restrict_zero_of_le_one hp1 hs.measure_lt_top.ne
        (hD1.tendsto_eLpNorm_normed_convolution_sub le_rfl ENNReal.one_ne_top hφ htc
          htΩ)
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
  · exact (tendstoUniformlyOn_normed_convolution_of_isCompact_closure (Ω := ⟨W, hWo⟩)
      ((hc.mono hle).congr hWu) hφ hs hsW).congr_right hsu

end TauCeti
