/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# Integral curves tangent to the orbits of a Lie group action

Let a Lie group `G` act on a manifold `M`, and let `ξ : M → Lie(G)` be a `C¹` map. The vector field
`x ↦ (ξ x)_M (x)` is at each point the value of a fundamental vector field, but the generator
`ξ x` varies with the point. Its integral curves stay in the orbits of the identity component
`G⁰` of `G`.

## Main results

* `TauCeti.mem_orbit_connectedComponentOfOne_of_isMIntegralCurveOn`: an integral curve of
  `x ↦ (ξ x)_M (x)` on a preconnected set of times stays in one orbit of `G⁰`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Chapter 20
  (infinitesimal generators of group actions).
-/

public section

open Function Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [ContMDiffMul I 2 G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' 1 M] [MulAction G M]
  [ContMDiffSMul I I' 2 G M]

/-- **Integral curves tangent to the orbits stay in the orbits of the identity component.** Let `G`
act on `M` by a `C²` action and let `ξ : M → Lie(G)` be `C¹`. An integral curve of the vector field
`x ↦ (ξ x)_M (x)` on a preconnected set of times stays in one orbit of the identity component of
`G`. -/
theorem mem_orbit_connectedComponentOfOne_of_isMIntegralCurveOn {ξ : M → E}
    (hξ : ContMDiff I' 𝓘(ℝ, E) 1 ξ) {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : IsMIntegralCurveOn γ
      (fun x ↦ fundamentalVectorField (I := I) (G := G) I' (ξ x) x) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    γ t ∈ MulAction.orbit (Subgroup.connectedComponentOfOne G) (γ t₀) := by
  have : IsManifold I 1 G := .of_le (n := 2) one_le_two
  have : ContMDiffMul I 1 G := .of_le (n := 2) one_le_two
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  have : ContMDiffSMul I I' 1 G M := .of_le (M := M) one_le_two
  refine hs.induction₂
    (fun r u ↦ γ u ∈ MulAction.orbit (Subgroup.connectedComponentOfOne G) (γ r))
    (fun r hr ↦ ?_) (fun _ _ _ _ _ _ h h' ↦ MulAction.orbit_eq_iff.2 h ▸ h')
    (fun _ _ _ _ ↦ MulAction.mem_orbit_symm.1) ht₀ ht
  -- Lift the field to `G` along the orbit map of `γ r`, and let `c` be the integral curve of the
  -- lift with `c r = 1`.
  have hlift : ContMDiff I I.tangent 1 (fun g : G ↦
      (⟨g, mulRightInvariantVectorField (I := I) (ξ (g • γ r)) g⟩ : TangentBundle I G)) :=
    (contMDiff_mulRightInvariantVectorField_modelSpace (m := 1) (n := 2) (by norm_num)).comp
      ((hξ.comp (ContMDiffSMul.contMDiff_smul_const (γ r))).prodMk contMDiff_id)
  obtain ⟨c, hcr, hc⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (x₀ := (1 : G)) r hlift.contMDiffAt
  obtain ⟨ε, hε, hc⟩ := isMIntegralCurveAt_iff'.1 hc
  have hr' : r ∈ s ∩ Metric.ball r ε := ⟨hr, Metric.mem_ball_self hε⟩
  -- The curve `c • γ r` is an integral curve of the field on `M`, so it agrees with `γ` near `r`.
  have hcM : IsMIntegralCurveOn ((· • γ r) ∘ c)
      (fun x ↦ fundamentalVectorField (I := I) (G := G) I' (ξ x) x) (Metric.ball r ε) :=
    hc.map_of_mfderiv_eq
      (fun _ _ ↦ (ContMDiffSMul.contMDiff_smul_const (n := 1) (γ r)).mdifferentiableAt one_ne_zero)
      (fun u _ ↦ mfderiv_smul_mulRightInvariantVectorField _ (c u) (γ r))
  have heq := (hγ.mono inter_subset_left).eventuallyEq_of_isPreconnected
    (hcM.mono inter_subset_right)
    (hs.ordConnected.inter (convex_ball r ε).ordConnected).isPreconnected hr'
    (contMDiff_fundamentalVectorField_comp (n := 2) (by norm_num) hξ contMDiff_id).contMDiffAt
    (by simp [hcr])
  rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds r hε))] at heq
  filter_upwards [heq, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds r hε)] with u hu huε
  -- The values of `c` lie in the identity component, since its domain is connected.
  have hcu : c u ∈ Subgroup.connectedComponentOfOne G :=
    ((convex_ball r ε).isPreconnected.image c hc.continuousOn).subset_connectedComponent
      ⟨r, Metric.mem_ball_self hε, hcr⟩ ⟨u, huε, rfl⟩
  exact ⟨⟨c u, hcu⟩, hu.symm⟩

end TauCeti
