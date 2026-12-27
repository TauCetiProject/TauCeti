/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Topology.LocallyConstant.Preconnected

/-!
# Vertical integral curves of a submersion

A submersion supplies a compatible chart around each point of the projected curve. This allows
`IsMIntegralCurveOn.apply_eq_of_isSubmersionAt` to prove constancy on a preconnected set of times
without a manifold assumption on the base. On that time set, a vertical solution stays in its
initial fibre component. For a globally vertical field the values of `maximalIntegralCurve`
remain in that component at every time, even outside the maximal interval.

On a Hausdorff boundaryless C¹ Banach manifold, a C¹ vertical field is therefore complete as
soon as each nonstationary point lies in a compact fibre component
(`ContMDiff.isCompleteVectorField_of_isCompact_connectedComponentIn_of_isSubmersionAt`).
-/

public section

open Set
open scoped Manifold

variable {E H M F H' B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]
  {π : M → B} {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ}

/-- On a preconnected set of times, an integral curve stays in a single fibre if the projection
is a C¹ submersion along the curve and its differential kills the velocity there. The time set
may include endpoints. -/
theorem IsMIntegralCurveOn.apply_eq_of_isSubmersionAt
    (hγ : IsMIntegralCurveOn γ v s) (hs : IsPreconnected s)
    (hπ : ∀ t ∈ s, Manifold.IsSubmersionAt I J 1 π (γ t))
    (hv : ∀ t ∈ s, mfderiv I J π (γ t) (v (γ t)) = 0) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) : π (γ t) = π (γ t₀) := by
  have hπγ : IsMIntegralCurveOn (π ∘ γ) (fun y ↦ (0 : TangentSpace J y)) s :=
    hγ.map_of_mfderiv_eq (fun u hu ↦ (hπ u hu).contMDiffAt.mdifferentiableAt one_ne_zero) hv
  refine hs.apply_eq_of_eventually_eq (f := π ∘ γ) (fun u hu ↦ ?_) ht ht₀
  have hp := hπ u hu
  -- Restrict to the part of a small interval lying in the given time set.
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hπγ.continuousOn u hu).preimage_mem_nhdsWithin
      (hp.codChart.open_source.mem_nhds hp.mem_codChart_source))
  refine Metric.mem_nhdsWithin_iff.mpr ⟨ε, hε, fun w hw ↦ ?_⟩
  apply (hp.codChart.extend J).injOn (by simpa using hsub hw)
    (by simpa using hp.mem_codChart_source)
  refine (hπγ.mono inter_subset_right).apply_eq_of_mfderiv_apply_eq_zero (J := 𝓘(ℝ, F))
    ((convex_ball u ε).ordConnected.inter hs.ordConnected).isPreconnected ?_
    (fun _ _ ↦ map_zero _) ⟨Metric.mem_ball_self hε, hu⟩ hw
  exact fun _ hz ↦ (hp.codChart.contMDiffAt_extend hp.codChart_mem_maximalAtlas
    (hsub hz)).mdifferentiableAt one_ne_zero

/-- On a preconnected set of times, an integral curve through `x` stays in the connected
component of `x` in its fibre if the projection is a C¹ submersion along the curve and its
differential kills the velocity there. -/
theorem IsMIntegralCurveOn.mem_connectedComponentIn_of_isSubmersionAt
    (hγ : IsMIntegralCurveOn γ v s) (hs : IsPreconnected s)
    (hπ : ∀ t ∈ s, Manifold.IsSubmersionAt I J 1 π (γ t))
    (hv : ∀ t ∈ s, mfderiv I J π (γ t) (v (γ t)) = 0) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) {x : M} (hx : γ t₀ = x) (ht : t ∈ s) :
    γ t ∈ connectedComponentIn (π ⁻¹' {π x}) x := by
  refine (hs.image γ hγ.continuousOn).subset_connectedComponentIn ⟨t₀, ht₀, hx⟩ ?_ ⟨t, ht, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (hγ.apply_eq_of_isSubmersionAt hs hπ hv ht₀ hu).trans (congrArg π hx)

/-- For a vector field vertical under a pointwise C¹ submersion, the maximal curve stays in
the initial connected component of its fibre at every time. Outside its interval of existence
the selected value is the starting point. -/
theorem TauCeti.maximalIntegralCurve_mem_connectedComponentIn_of_isSubmersionAt
    (hπ : ∀ y, Manifold.IsSubmersionAt I J 1 π y)
    (hv : ∀ y, mfderiv I J π y (v y) = 0) (x : M) (t : ℝ) :
    maximalIntegralCurve v x t ∈ connectedComponentIn (π ⁻¹' {π x}) x := by
  by_cases ht : t ∈ maximalIntegralCurveInterval v x
  · obtain ⟨γ, a, b, hγ, hx, h0, ht', he⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    rw [he]
    exact hγ.mem_connectedComponentIn_of_isSubmersionAt isPreconnected_Ioo
      (fun _ _ ↦ hπ _) (fun _ _ ↦ hv _) h0 hx ht'
  · rw [maximalIntegralCurve_eq_of_not_mem ht]
    exact mem_connectedComponentIn rfl

open TauCeti in
/-- A C¹ field vertical under a pointwise C¹ submersion on a Hausdorff boundaryless C¹ Banach
manifold is complete if every point where the field is nonzero lies in a compact connected
component of its fibre. At zeros the constant solution already exists for all time. -/
theorem ContMDiff.isCompleteVectorField_of_isCompact_connectedComponentIn_of_isSubmersionAt
    [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hπ : ∀ y, Manifold.IsSubmersionAt I J 1 π y)
    (hvert : ∀ y, mfderiv I J π y (v y) = 0)
    (hc : ∀ x, v x ≠ 0 → IsCompact (connectedComponentIn (π ⁻¹' {π x}) x)) :
    IsCompleteVectorField v := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  intro x
  by_cases hx : v x = 0
  · exact (isMIntegralCurve_const hx).maximalIntegralCurveInterval_eq_univ rfl
  exact maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo hv (hc x hx)
    fun t _ ↦ maximalIntegralCurve_mem_connectedComponentIn_of_isSubmersionAt hπ hvert x t
