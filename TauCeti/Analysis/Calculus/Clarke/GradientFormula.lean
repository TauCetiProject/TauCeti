/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Calculus.Clarke.Basic
public import TauCeti.Topology.ClusterSet
import TauCeti.Analysis.Calculus.Clarke.SmoothConvex
import TauCeti.Analysis.Calculus.MeanValue.AlmostEverywhere
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Clarke's gradient formula

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, let
`f : E → ℝ` be Lipschitz on a neighbourhood of `x`, and let `S` be a set with `μ S = 0`. Then
Clarke's generalized gradient of `f` at `x` is the convex hull of the limits of the derivatives
`fderiv ℝ f (u n)` along sequences `u n → x` of points of differentiability of `f` outside `S`.
In particular the generalized gradient does not see the values of the derivative on a null set.

The inclusion `⊇` holds because derivatives are generalized gradients and the graph of the
generalized gradient is closed. For `⊆`, the set of limits is compact, hence so is its convex hull
by Carathéodory's theorem, and a generalized gradient outside the hull is separated from it by the
evaluation at some `v`. The derivatives in the direction `v` at the points near `x` outside `S` are
then bounded by a constant `c` strictly below the value of that generalized gradient at `v`. By
Rademacher's theorem these are almost all points near `x`, so the mean value inequality
`LocallyLipschitzOn.sub_le_of_ae_fderiv_le` bounds the difference quotients of `f` near `x`, and
with them `f°(x; v)`, by `c`.

## Main results

* `TauCeti.clarkeDirDeriv_le_of_ae_fderiv_le`: `f°(x; v) ≤ c` if `fderiv ℝ f y v ≤ c` for almost
  every `y` near `x`.
* `TauCeti.clarkeSubdiff_eq_convexHull_clusterSetOn`: Clarke's gradient formula, with the limits
  expressed by a cluster set.
* `TauCeti.clarkeSubdiff_eq_convexHull_limits`: Clarke's gradient formula, with sequences.

## References

* F. Clarke, *Functional Analysis, Calculus of Variations and Optimal Control*, GTM 264, Springer
  2013, Theorem 10.27, p. 208.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer 1998, Theorem 9.61,
  pp. 403-404, for `S = ∅`.

The proof is adapted from B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>), which
proves the formula for `S = ∅`.
-/

public section

open Filter Topology Set MeasureTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ} {x : E}

namespace TauCeti

/-- **An almost everywhere bound for Clarke's derivative.** For `f` Lipschitz on a neighbourhood
of `x` in a finite-dimensional space, if `fderiv ℝ f y v ≤ c` for almost every `y` near `x`, then
`f°(x; v) ≤ c`. -/
theorem clarkeDirDeriv_le_of_ae_fderiv_le (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    {v : E} {c : ℝ} (hc : ∀ᶠ y in 𝓝 x ⊓ ae μ, fderiv ℝ f y v ≤ c) :
    clarkeDirDeriv f x v ≤ c := by
  obtain ⟨K, U, hU, hf⟩ := hf
  obtain ⟨s, hs, t, ht, hst⟩ := mem_inf_iff_superset.1 hc
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hs)
  rw [clarkeDirDeriv_def]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  have hball := Metric.ball_mem_nhds x hr
  filter_upwards [tendsto_fst.eventually_mem hball,
    (tendsto_fst.comp (tendsto_add_smul_fst_nhds_prod_nhdsGT x v)).eventually_mem hball,
    tendsto_snd.eventually self_mem_nhdsWithin] with p hp₁ hp₂ hp₃
  rw [EReal.coe_le_coe_iff, div_le_iff₀ hp₃]
  refine (hf.mono fun y hy ↦ (hrU hy).1).locallyLipschitzOn.sub_le_of_ae_fderiv_le μ
    Metric.isOpen_ball (convex_ball x r) hp₁ hp₂ ?_
  filter_upwards [ht] with w hw hwr
  rw [Function.comp_apply, add_sub_cancel_left, map_smul, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hst ⟨(hrU hwr).2, hw⟩) (le_of_lt hp₃)

/-- **Clarke's gradient formula.** For `f` Lipschitz on a neighbourhood of `x` in a
finite-dimensional space and a null set `S` of an additive Haar measure, the generalized gradient
of `f` at `x` is the convex hull of the cluster set at `x` of the derivative of `f` along the
points of differentiability outside `S`. -/
theorem clarkeSubdiff_eq_convexHull_clusterSetOn
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) {S : Set E} (hS : μ S = 0) :
    clarkeSubdiff f x =
      convexHull ℝ (clusterSetOn (fderiv ℝ f) {y | y ∉ S ∧ DifferentiableAt ℝ f y} x) := by
  obtain ⟨K, U, hU, hK⟩ := hf
  set T := {y | y ∉ S ∧ DifferentiableAt ℝ f y}
  have hbound : MapsTo (fderiv ℝ f) (T ∩ interior U) (Metric.closedBall 0 K) := fun y hy ↦
    mem_closedBall_zero_iff.2 <|
      norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.1 hy.2) hK
  have hTU : T ∩ interior U ∈ 𝓝[T] x :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (interior_mem_nhds.2 hU))
  have hcpt : IsCompact (clusterSetOn (fderiv ℝ f) T x) := by
    rw [← clusterSetOn_inter_of_mem_nhds (interior_mem_nhds.2 hU)]
    exact isCompact_clusterSetOn (isCompact_closedBall 0 (K : ℝ)) hbound
  refine Subset.antisymm (fun ζ hζ ↦ ?_) (convexHull_min (fun ζ hζ ↦ ?_) (convex_clarkeSubdiff f x))
  · by_contra hnot
    obtain ⟨ψ, c, hψ, hcζ⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      hcpt.convexHull.isClosed hnot
    set v := (inclusionInDoubleDualEquiv ℝ E).symm ψ
    have hv (η : StrongDual ℝ E) : η v = ψ η := apply_inclusionInDoubleDualEquiv_symm ψ η
    -- Near `x`, the derivatives in the direction `v` are at most `c`, by compactness.
    have hev : ∀ᶠ y in 𝓝[T] x, fderiv ℝ f y v ≤ c := by
      by_contra hfreq
      obtain ⟨η, hη, hηc⟩ := ((isCompact_closedBall (0 : StrongDual ℝ E) K).inter_right
        (isClosed_Ici.preimage ψ.continuous)).exists_mapClusterPt_of_frequently
        ((not_eventually.1 hfreq).and_eventually hTU |>.mono fun y hy ↦
          (⟨hbound hy.2, by simpa only [mem_preimage, mem_Ici, ← hv] using (not_le.1 hy.1).le⟩ :
            fderiv ℝ f y ∈ Metric.closedBall 0 (K : ℝ) ∩ ψ ⁻¹' Ici c))
      exact (hψ η (subset_convexHull ℝ _ (mem_clusterSetOn_iff.2 hηc))).not_ge hη.2
    refine (EReal.coe_le_coe_iff.1 ((hζ v).trans
      (clarkeDirDeriv_le_of_ae_fderiv_le μ ⟨K, U, hU, hK⟩ ?_))).not_gt (hv ζ ▸ hcζ)
    have hdiff := hK.mono interior_subset |>.locallyLipschitzOn.ae_differentiableAt_of_mem (μ := μ)
      isOpen_interior
    filter_upwards [mem_inf_of_left (eventually_nhdsWithin_iff.1 hev),
      mem_inf_of_left (interior_mem_nhds.2 hU), mem_inf_of_right hdiff,
      mem_inf_of_right (measure_eq_zero_iff_ae_notMem.1 hS)] with y h₁ h₂ h₃ h₄
    exact h₁ ⟨h₄, h₃ h₂⟩
  · obtain ⟨u, hζ, hu⟩ := (mem_clusterSetOn_iff.1 hζ).exists_seq_tendsto
    obtain ⟨hux, huT⟩ := tendsto_nhdsWithin_iff.1 hu
    exact (isClosed_setOf_mem_clarkeSubdiff f).mem_of_tendsto (hux.prodMk_nhds hζ)
      (huT.mono fun n hn ↦ hn.2.hasFDerivAt.mem_clarkeSubdiff)

/-- **Clarke's gradient formula**, with sequences. For `f` Lipschitz on a neighbourhood of `x` in a
finite-dimensional space and a null set `S` of an additive Haar measure, the generalized gradient
of `f` at `x` is the convex hull of the limits of the derivatives of `f` along sequences tending
to `x` through points of differentiability outside `S`. -/
theorem clarkeSubdiff_eq_convexHull_limits
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) {S : Set E} (hS : μ S = 0) :
    clarkeSubdiff f x = convexHull ℝ {ζ | ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
      (∀ n, u n ∉ S ∧ DifferentiableAt ℝ f (u n)) ∧
      Tendsto (fun n ↦ fderiv ℝ f (u n)) atTop (𝓝 ζ)} := by
  rw [clarkeSubdiff_eq_convexHull_clusterSetOn μ hf hS]
  congr 1
  ext ζ
  rw [mem_clusterSetOn_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨u, hu, huT, hζ⟩ ↦ ?_⟩
  · obtain ⟨u, hζ, hu⟩ := h.exists_seq_tendsto
    obtain ⟨hux, huT⟩ := tendsto_nhdsWithin_iff.1 hu
    obtain ⟨N, hN⟩ := eventually_atTop.1 huT
    exact ⟨fun n ↦ u (n + N), hux.comp (tendsto_add_atTop_nat N),
      fun n ↦ hN _ (Nat.le_add_left N n), hζ.comp (tendsto_add_atTop_nat N)⟩
  · exact hζ.mapClusterPt.of_comp (tendsto_nhdsWithin_iff.2 ⟨hu, .of_forall huT⟩)

end TauCeti
