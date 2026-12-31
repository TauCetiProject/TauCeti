/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.Convex.KuratowskiLimit
import TauCeti.Analysis.Convex.MongeAmpere.Comparison
import TauCeti.Analysis.Convex.MongeAmpere.Convergence
import TauCeti.Analysis.Convex.MongeAmpere.Dirichlet.Holder
import TauCeti.Analysis.Convex.Topology
import TauCeti.Topology.Bornology.Basic
import TauCeti.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.MetricSpace.SetConvergence
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Stability of the Monge–Ampère Dirichlet problem

Let `Ωs k` be convex sets converging in the Hausdorff distance to a bounded set `Ω`, and let `F k`
and `u` solve the Monge–Ampère Dirichlet problem with zero boundary values in `Ωs k` and in `Ω`:
they are convex, continuous on the closure and zero on the frontier. If the Monge–Ampère masses are
bounded and the measures `MA_{F k}` converge to `MA_u` vaguely in the interior of `Ω`, then
`F k → u` uniformly, for the extensions by zero
(`MeasureTheory.Measure.tendstoUniformly_indicator_of_tendsto_integral_mongeAmpereMeasure`).

Uniqueness of `u` is `TauCeti.eqOn_of_mongeAmpereMeasure_eq_of_eqOn_frontier`, and for an open set
`Ω` existence is `TauCeti.exists_mongeAmpereMeasure_eq_of_convexOn`. In the other direction, locally
uniform convergence implies vague convergence of the measures
(`MeasureTheory.Measure.tendsto_integral_mongeAmpereMeasure`).

## Outline of the proof

Eventually along the filter, the extensions by zero of the `F k` share a Hölder constant
(`MeasureTheory.Measure.exists_forall_holderWith_indicator_of_mongeAmpereMeasure_le`) and vanish off
a common compact set. So along every ultrafilter finer than the given filter they converge uniformly
to a continuous function `w` (`TauCeti.exists_tendstoUniformlyOn_of_uniformEquicontinuousOn`). The
limit is convex in the interior of `Ω` and vanishes elsewhere, and its Monge–Ampère measure there is
the vague limit of the `MA_{F k}`, which is `MA_u`. Uniqueness for the Dirichlet problem gives
`w = u`. The limit does not depend on the ultrafilter, so the extensions converge along the original
filter.

## References

* G. De Philippis, A. Figalli, *The Monge–Ampère equation and its link to optimal transportation*,
  arXiv:1310.6167v1, Theorem 2.8.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, Progress in Nonlinear Differential Equations and
  their Applications 44, Birkhäuser, 2001, Lemma 5.3.1.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace MeasureTheory.Measure

open TauCeti

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {Ω : Set E} [DecidablePred (· ∈ Ω)] {Ωs : ι → Set E} [∀ k, DecidablePred (· ∈ Ωs k)]
  {l : Filter ι} {F : ι → E → ℝ} {u : E → ℝ}

/-- Identification of the limit: if the extensions by zero of the `F k` converge uniformly to a
continuous function `w`, and the measures `MA_{F k}` converge to `MA_u` vaguely in the interior of
`Ω`, then `w` is the extension by zero of `u`. -/
private theorem eq_indicator_of_tendstoUniformly [l.NeBot] (hb : Bornology.IsBounded Ω)
    (hlim : Tendsto (fun k => hausdorffEDist (Ωs k) Ω) l (𝓝 0))
    (hF : ∀ᶠ k in l, ConvexOn ℝ (Ωs k) (F k)) {w : E → ℝ} (hwc : Continuous w)
    (hw : TendstoUniformly (fun k => (Ωs k).indicator (F k)) w l)
    (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u (closure Ω)) (hu0 : ∀ z ∈ frontier Ω, u z = 0)
    (hFu : ∀ f : C_c(E, ℝ), tsupport f ⊆ interior Ω →
      Tendsto (fun k => ∫ x, f x ∂mongeAmpereMeasure μ
        (fun x => if x ∈ Ωs k then (F k x : EReal) else ⊤)) l
      (𝓝 (∫ x, f x ∂mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤)))) :
    w = Ω.indicator u := by
  classical
  have hK : IsKuratowskiLimit l Ωs (closure Ω) :=
    isKuratowskiLimit_of_tendsto_hausdorffEDist isClosed_closure
      (by simpa only [hausdorffEDist_closure_right] using hlim)
  have hin : interior Ω ⊆ interior (innerLimit l Ωs) :=
    interior_mono (subset_closure.trans hK.innerLimit_eq.ge)
  have hsub {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ interior Ω) : ∀ᶠ k in l, K ⊆ Ωs k :=
    (hK.eventually_subset_interior_of_subset_interior_innerLimit (hF.mono fun _ h => h.1)
      (hKΩ.trans hin)).mono
        fun _ h => h.trans interior_subset
  have hFw : TendstoLocallyUniformlyOn F w l (interior Ω) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_interior).2 fun K hKΩ hK =>
      hw.tendstoUniformlyOn.congr
        ((hsub hK hKΩ).mono fun k hk x hx => indicator_of_mem (hk hx) _)
  have hwu : ConvexOn ℝ (interior Ω) w := hu.1.interior
    |>.convexOn_of_tendsto_of_subset_interior_innerLimit hin hF.frequently
      fun x hx => hFw.tendsto_at hx
  have hui : ConvexOn ℝ (interior Ω) u := hu.subset interior_subset hu.1.interior
  -- `w` vanishes off the closure of `Ω`, hence off its interior by continuity.
  have hw0 : ∀ x ∉ interior Ω, w x = 0 := by
    have h0 : EqOn w 0 (closure Ω)ᶜ := fun x hx => by
      obtain ⟨U, hU, hUk⟩ := hK.exists_mem_nhds_eventually_disjoint x hx
      refine tendsto_nhds_unique (hw.tendsto_at x) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hUk] with k hk
      exact (indicator_of_notMem (fun h => disjoint_left.1 hk h (mem_of_mem_nhds hU)) _).symm
    intro x hx
    refine h0.closure hwc (continuous_zero : Continuous (0 : E → ℝ)) ?_
    rwa [closure_compl, hu.1.interior_closure]
  have hMA := μ.mongeAmpereMeasure_ite_eq_of_forall_integral_eq (Ω := interior Ω) (u := w) (v := u)
    fun f hf => by
      rw [interior_interior] at hf
      exact tendsto_nhds_unique (μ.tendsto_integral_mongeAmpereMeasure isOpen_interior
        hu.1.interior (hin.trans interior_subset) hF hFw f hf)
        (by simpa only [μ.mongeAmpereMeasure_ite_interior hu] using hFu f hf)
  have heq : EqOn w u (interior Ω) := eqOn_of_mongeAmpereMeasure_eq_of_eqOn_frontier μ
    isOpen_interior (hb.subset interior_subset) hwu hui hwc.continuousOn
    (huc.mono (closure_mono interior_subset)) hMA fun x hx => by
      rw [hw0 x (frontier_interior_subset hx).2, hu0 x (frontier_interior_subset hx)]
  ext x
  by_cases hx : x ∈ interior Ω
  · rw [heq hx, indicator_of_mem (interior_subset hx)]
  · rw [hw0 x hx, indicator_apply_eq_zero.2 fun hxΩ => hu0 x ⟨subset_closure hxΩ, hx⟩]

/-- **Stability of the Monge–Ampère Dirichlet problem with zero boundary values** (De
Philippis–Figalli, Theorem 2.8). In a finite-dimensional real inner product space of positive
dimension, let the sets `Ωs k` converge in the Hausdorff distance to a bounded set `Ω`. Let `F k` be
convex on `Ωs k`, which includes convexity of `Ωs k`, continuous on the closure and zero on the
frontier, and let `u` be so on `Ω`. Suppose that the Monge–Ampère masses `MA_{F k}(Ωs k)` are
bounded, and that `∫ f ∂MA_{F k} → ∫ f ∂MA_u` for every continuous function `f` with compact support
in the interior of `Ω`. Then `F k → u` uniformly on the whole space, for the extensions by zero.

The sets need not be open, and part of the mass of the `MA_{F k}` may escape to the frontier of
`Ω`. -/
theorem tendstoUniformly_indicator_of_tendsto_integral_mongeAmpereMeasure
    (hb : Bornology.IsBounded Ω) (hlim : Tendsto (fun k => hausdorffEDist (Ωs k) Ω) l (𝓝 0))
    (hF : ∀ᶠ k in l, ConvexOn ℝ (Ωs k) (F k))
    (hFc : ∀ᶠ k in l, ContinuousOn (F k) (closure (Ωs k)))
    (hF0 : ∀ᶠ k in l, ∀ z ∈ frontier (Ωs k), F k z = 0) {m : ℝ≥0∞} (hm : m ≠ ∞)
    (hFm : ∀ᶠ k in l, mongeAmpereMeasure μ
      (fun x => if x ∈ Ωs k then (F k x : EReal) else ⊤) (Ωs k) ≤ m)
    (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u (closure Ω)) (hu0 : ∀ z ∈ frontier Ω, u z = 0)
    (hFu : ∀ f : C_c(E, ℝ), tsupport f ⊆ interior Ω →
      Tendsto (fun k => ∫ x, f x ∂mongeAmpereMeasure μ
        (fun x => if x ∈ Ωs k then (F k x : EReal) else ⊤)) l
      (𝓝 (∫ x, f x ∂mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤)))) :
    TendstoUniformly (fun k => (Ωs k).indicator (F k)) (Ω.indicator u) l := by
  -- The sets `Ωs k` eventually lie in the compact set `K`, and the extensions are equi-Hölder.
  set K := cthickening 1 Ω
  have hK : IsCompact K := isCompact_of_isClosed_isBounded isClosed_cthickening hb.cthickening
  have hKs : ∀ᶠ k in l, Ωs k ⊆ K := by
    filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with k hk x hx
    exact mem_cthickening_iff.2 <|
      (infEDist_le_hausdorffEDist_of_mem hx).trans (by simpa using hk.le)
  obtain ⟨C, hC⟩ := μ.exists_forall_holderWith_indicator_of_mongeAmpereMeasure_le (diam K) hm
  set r : ℝ≥0 := (finrank ℝ E : ℝ≥0)⁻¹
  have hr : 0 < r := inv_pos.2 (Nat.cast_pos.2 finrank_pos)
  have hCs : ∀ᶠ k in l, HolderWith C r ((Ωs k).indicator (F k)) := by
    filter_upwards [hKs, hF, hFc, hF0, hFm] with k hks hk hkc hk0 hkm using
      hC _ _ (hK.isBounded.subset hks) (diam_mono hks hK.isBounded) hk hkc hk0 hkm
  obtain ⟨x₀, hx₀⟩ := hK.isBounded.nonempty_compl
  -- It suffices to consider ultrafilters `g ≤ l`; along them the extensions converge uniformly.
  suffices H : ∀ g : Ultrafilter ι, ↑g ≤ l →
      TendstoUniformly (fun k => (Ωs k).indicator (F k)) (Ω.indicator u) g from
    fun v hv => mem_iff_ultrafilter.2 fun g hg => H g hg v hv
  intro g hg
  obtain ⟨w, hw⟩ := exists_tendstoUniformlyOn_of_uniformEquicontinuousOn
    (F := fun k => (Ωs k).indicator (F k)) (hg hCs)
    (HolderOnWith.uniformEquicontinuousOn _ hr fun k => k.property.holderOnWith K)
    hK.totallyBounded fun x _ => ⟨closedBall 0 (C * dist x x₀ ^ (r : ℝ)),
      isCompact_closedBall _ _, by
        filter_upwards [hCs.filter_mono hg, hKs.filter_mono hg] with k hk hks
        simpa only [mem_closedBall, indicator_of_notMem fun h => hx₀ (hks h)] using
          hk.dist_le x x₀⟩
  have hwu : TendstoUniformly (fun k => (Ωs k).indicator (F k)) (K.indicator w) g := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hw ε hε, hKs.filter_mono hg] with k hk hks x
    by_cases hx : x ∈ K
    · simpa only [indicator_of_mem hx] using hk x hx
    · rwa [indicator_of_notMem hx, indicator_of_notMem fun h => hx (hks h), dist_self]
  have hwc : Continuous (K.indicator w) :=
    hwu.continuous ((hCs.filter_mono hg).mono fun k hk => hk.continuous hr).frequently
  exact eq_indicator_of_tendstoUniformly μ hb (hlim.mono_left hg) (hF.filter_mono hg) hwc hwu hu
    huc hu0 (fun f hf => (hFu f hf).mono_left hg) ▸ hwu

end MeasureTheory.Measure
