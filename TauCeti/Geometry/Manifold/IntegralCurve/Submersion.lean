/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# Vertical integral curves of a submersion

A submersion supplies a compatible chart around each point of the projected curve. This allows
`IsMIntegralCurveOn.apply_eq_of_isSubmersionAt` to prove constancy on a preconnected set of times
without a manifold assumption on the base.
-/

public section

open Set Filter
open scoped Manifold

/-- On a preconnected set of times, an integral curve stays in a single fibre if the projection
is a C¹ submersion along the curve and its differential kills the velocity there. The time set
may include endpoints. -/
theorem IsMIntegralCurveOn.apply_eq_of_isSubmersionAt
    {E H M F H' B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]
    {π : M → B} {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (hs : IsPreconnected s)
    (hπ : ∀ t ∈ s, Manifold.IsSubmersionAt I J 1 π (γ t))
    (hv : ∀ t ∈ s, mfderiv I J π (γ t) (v (γ t)) = 0) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) : π (γ t) = π (γ t₀) := by
  have hπγ : IsMIntegralCurveOn (π ∘ γ) (fun y ↦ (0 : TangentSpace J y)) s :=
    hγ.map_of_mfderiv_eq (fun u hu ↦ (hπ u hu).contMDiffAt.mdifferentiableAt one_ne_zero) hv
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  suffices hc : IsLocallyConstant (fun u : s ↦ π (γ u)) from
    hc.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨t₀, ht₀⟩
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u ↦ ?_
  have hu := hπ u u.property
  -- Restrict to the part of a small interval lying in the given time set.
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hπγ.continuousOn u u.property).preimage_mem_nhdsWithin
      (hu.codChart.open_source.mem_nhds hu.mem_codChart_source))
  filter_upwards [(continuous_subtypeVal.tendsto u) (Metric.ball_mem_nhds (u : ℝ) hε)] with w hw
  have hw' : (w : ℝ) ∈ Metric.ball (u : ℝ) ε ∩ s := ⟨hw, w.property⟩
  apply (hu.codChart.extend J).injOn (by simpa using hsub hw')
    (by simpa using hu.mem_codChart_source)
  refine (hπγ.mono inter_subset_right).apply_eq_of_mfderiv_apply_eq_zero (J := 𝓘(ℝ, F))
    ((convex_ball (u : ℝ) ε).ordConnected.inter hs.ordConnected).isPreconnected ?_
    (fun _ _ ↦ map_zero _) ⟨Metric.mem_ball_self hε, u.property⟩ hw'
  exact fun _ hz ↦ (hu.codChart.contMDiffAt_extend hu.codChart_mem_maximalAtlas
    (hsub hz)).mdifferentiableAt one_ne_zero
