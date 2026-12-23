/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic

/-!
# Reduced-boundary points with a continuous normal nearby

Let `s` have locally finite perimeter in an open set `Ω` of a finite-dimensional real inner
product space, against an additive Haar measure. The reduced boundary `∂*s` is defined by the
convergence of averages of the polar density, so in general it is only known to carry the
perimeter measure, and a point of the essential boundary need not lie in it. This file gives a
pointwise criterion. If the outer normal agrees, at perimeter-almost every point near an essential
boundary point `x ∈ Ω`, with a field `N` continuous at `x`, then `x` lies in `∂*s`, with outer
normal `N x` (`TauCeti.mem_reducedBoundary_and_outerNormal_eq_of_continuousAt`). In particular it
suffices that the outer normal is `N` at every reduced-boundary point near `x`, since the
perimeter measure is concentrated on the reduced boundary.

This is how sets with `C¹` boundary are shown to have the whole boundary as reduced boundary:
the classical normal is continuous, it is the outer normal at reduced-boundary points by the
blow-up theorem, and every boundary point is an essential boundary point. For a ball the normal is
only known almost everywhere, from the Gauss–Green formula, which the criterion also accepts.

The polar density is `-ν_s` at `|Dχ_s|`-almost every point, hence agrees almost everywhere near
`x` with `-N`. Since `s` and its complement both charge every ball around an essential boundary
point, the Poincaré inequality makes `|Dχ_s|` charge every small closed ball around `x`, and the
averages of a field continuous at `x` converge to its value there. That value is a unit vector,
since reduced-boundary points at which `N` is the unit outer normal accumulate at `x`.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, §15.1.
* L. Simon, *Lectures on Geometric Measure Theory*, Proc. Centre Math. Anal. 3, 1983, §14.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {s : Set E} {x : E}

/-- **A continuous normal near an essential boundary point.** Let `s` have locally finite
perimeter in `Ω`, against an additive Haar measure, and let `x ∈ Ω` be an essential boundary point
of `s`. If a field `N`, continuous at `x`, is the outer normal of `s` at almost every point near
`x` for the perimeter measure `|Dχ_s|`, then `x` lies in the reduced boundary and the outer normal
there is `N x`. -/
theorem mem_reducedBoundary_and_outerNormal_eq_of_continuousAt
    (hu : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (s.indicator 1) ≠ ∞)
    (hxΩ : x ∈ Ω) (hx : x ∈ essentialBoundary μ s) {N : E → E} (hN : ContinuousAt N x)
    (h : ∃ W ∈ 𝓝 x, ∀ᵐ y : Ω ∂variationMeasure μ Ω (s.indicator 1),
      (y : E) ∈ W → outerNormal μ Ω s y = N y) :
    x ∈ reducedBoundary μ Ω s ∧ outerNormal μ Ω s x = N x := by
  classical
  obtain ⟨W, hW, hWN⟩ := h
  -- Off `W` the outer normal itself is used, so that `M` is `-σ` almost everywhere for `|Dχ_s|`
  -- and equals `-N` near `x`.
  set M : E → E := fun y => if y ∈ W then -N y else -outerNormal μ Ω s y
  have hMx : M =ᶠ[𝓝 x] fun y => -N y := by
    filter_upwards [hW] with y hy
    simp [M, hy]
  have hpol : ∀ᵐ y ∂variationMeasure μ Ω (s.indicator 1),
      polarDensity μ Ω (s.indicator 1) y = M y := by
    filter_upwards [hWN, ae_outerNormal_eq] with y hy h1
    by_cases hyW : (y : E) ∈ W
    · simp [M, hyW, ← hy hyW, h1]
    · simp [M, hyW, h1]
  -- `s` and its complement both charge every ball around `x`, so by the Poincaré inequality the
  -- perimeter measure charges every small closed ball around `x`.
  have hpos : ∀ᶠ ρ in 𝓝[>] 0,
      variationMeasure μ Ω (s.indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x ρ) ≠ 0 := by
    obtain ⟨η, hη, hηΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
    filter_upwards [Ioo_mem_nhdsGT hη] with ρ hρ
    exact variationMeasure_closedBall_ne_zero_of_measure_inter_ne_zero_of_measure_sdiff_ne_zero
      hu hfin ((ball_subset_ball hρ.2.le).trans hηΩ)
      (fun h0 => (mem_essentialBoundary.1 hx).2
        (subset_essentialExterior_of_measure_inter_eq_zero isOpen_ball h0 (mem_ball_self hρ.1)))
      (fun h0 => (mem_essentialBoundary.1 hx).1
        (subset_essentialInterior_of_measure_sdiff_eq_zero isOpen_ball h0 (mem_ball_self hρ.1)))
  -- Reduced-boundary points at which the unit outer normal is `N` come arbitrarily close to `x`, so
  -- by continuity `N x` is a unit vector.
  have hN1 : ‖N x‖ = 1 := by
    have hcl : x ∈ closure {y | ‖N y‖ = 1} := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.1 hW
      obtain ⟨ρ, hρ0, hρ⟩ := (hpos.and (Ioo_mem_nhdsGT (lt_min hε hη))).exists
      obtain ⟨y, hyB, hyR, hyN⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hρ0
        (ae_restrict_of_ae (ae_mem_reducedBoundary.and hWN))
      have hyx : dist (y : E) x < min ε η := (mem_closedBall.1 hyB).trans_lt hρ.2
      refine ⟨y, ?_, by rw [dist_comm]; exact hyx.trans_le (min_le_left _ _)⟩
      rw [mem_ofPred_eq, ← hyN (hηW (mem_ball.2 (hyx.trans_le (min_le_right _ _)))),
        norm_outerNormal hyR]
    exact closure_minimal (image_subset_iff.2 fun _ hy => hy) isClosed_singleton
      (hN.norm.continuousWithinAt.mem_closure_image hcl)
  have ht := tendsto_setAverage_polarDensity_of_ae_eq hxΩ hpol
    (hN.neg.congr hMx.symm) hpos
  rw [hMx.eq_of_nhds] at ht
  exact ⟨mem_reducedBoundary.2 ⟨hxΩ, -N x, by rw [norm_neg, hN1], ht⟩,
    by rw [outerNormal_eq_of_tendsto ht, neg_neg]⟩

end TauCeti
