/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.FlowAverage
public import TauCeti.Dynamics.Ergodic.Action.PeriodicOrbit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Topology.Compactification.OnePoint.SecondCountable

/-!
# Equidistribution at typical points

One countable dense set of tests on the one-point compactification gives a
single set of full measure on which every compactly supported test converges.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  {u : ℝ → G} {μ : Measure X} [IsProbabilityMeasure μ]

/-- A point is generic if its orbit has the prescribed average for every
continuous function of compact support. -/
@[expose] def IsGeneric (u : ℝ → G) (μ : Measure X) (x : X) : Prop :=
  ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun T ↦ timeAverage u f T x) atTop (𝓝 (∫ y, f y ∂μ))

omit [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem extend_test {f : X → ℝ} (hf : Continuous f) (hK : HasCompactSupport f) :
    ∃ F : C(OnePoint X, ℝ), ∀ x : X, F x = f x := by
  let F : OnePoint X → ℝ := fun z ↦ OnePoint.elim z 0 f
  refine ⟨⟨F, (OnePoint.continuous_iff F).mpr ⟨?_, hf⟩⟩, fun _ ↦ rfl⟩
  -- The restriction to X is f and the value of the extension at infinity is zero.
  change Tendsto f (coclosedCompact X) (𝓝 0)
  rw [coclosedCompact_eq_cocompact]
  refine tendsto_const_nhds.congr' ?_
  exact mem_cocompact.mpr ⟨tsupport f, hK.isCompact, fun x hx ↦
    (not_ne_iff.mp fun h ↦ hx (subset_closure (show x ∈ Function.support f from h))).symm⟩

omit [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] in
private theorem dist_integral_le_dist (F H : C(OnePoint X, ℝ)) :
    dist (∫ x : X, F x ∂μ) (∫ x : X, H x ∂μ) ≤ dist F H := by
  have hint (g : C(OnePoint X, ℝ)) : Integrable (fun x : X ↦ g x) μ :=
    .of_bound (g.continuous.comp OnePoint.continuous_coe).aestronglyMeasurable ‖g‖
      (.of_forall fun x ↦ g.norm_coe_le_norm _)
  rw [dist_eq_norm, ← integral_sub (hint F) (hint H), dist_eq_norm]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := fun x : X ↦ F x - H x)
      (.of_forall fun x ↦ (F - H).norm_coe_le_norm x)

omit [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] in
private theorem dist_timeAverage_le_dist (hu : Continuous u) (F H : C(OnePoint X, ℝ))
    {T : ℝ} (hT : 0 < T) (x : X) :
    dist (timeAverage u (fun y : X ↦ F y) T x) (timeAverage u (fun y : X ↦ H y) T x) ≤
      dist F H := by
  have hq : Continuous (fun t ↦ u t • x) := hu.smul continuous_const
  have hν := isProbabilityMeasure_timeAverageMeasure hq hT
  have he (g : C(OnePoint X, ℝ)) :
      timeAverage u (fun y : X ↦ g y) T x = ∫ y : X, g y ∂timeAverageMeasure (fun t ↦ u t • x) T :=
    (integral_timeAverageMeasure hq hT (g.continuous.comp OnePoint.continuous_coe)).symm
  rw [he, he]
  exact dist_integral_le_dist F H

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- Convergence on a dense family on the compactification suffices for genericity. -/
theorem isGeneric_of_dense (hu : Continuous u) {D : Set C(OnePoint X, ℝ)} (hD : Dense D)
    {x : X} (h : ∀ F ∈ D, Tendsto (fun T ↦ timeAverage u (fun y : X ↦ F y) T x)
      atTop (𝓝 (∫ y : X, F y ∂μ))) : IsGeneric u μ x := by
  intro f hf hK
  obtain ⟨F, hF⟩ := extend_test hf hK
  rw [← funext hF]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨H, hH, hsmall⟩ := Metric.mem_closure_iff.mp (hD F) (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (h H hH) (ε / 3) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with T hT hp
  have h₁ := (dist_timeAverage_le_dist hu F H hp x).trans_lt hsmall
  have h₂ := (dist_integral_le_dist (μ := μ) H F).trans_lt (dist_comm F H ▸ hsmall)
  apply (dist_triangle4 _ (timeAverage u (fun y : X ↦ H y) T x) (∫ y : X, H y ∂μ) _).trans_lt
  linarith

/-- For an ergodic flow, almost every starting point is generic for all continuous
compactly supported observables simultaneously. -/
theorem ae_isGeneric (hu : Continuous u)
    (hmul : ∀ s t, u (s + t) = u s * u t)
    [ErgodicSMul (Subgroup.oneParameterRange u hmul) X μ] :
    ∀ᵐ x ∂μ, IsGeneric u μ x := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense C(OnePoint X, ℝ)
  have h : ∀ᵐ x ∂μ, ∀ F ∈ D, Tendsto (fun T ↦ timeAverage u (fun y : X ↦ F y) T x)
      atTop (𝓝 (∫ y : X, F y ∂μ)) := by
    rw [ae_ball_iff hD]
    exact fun F _ ↦ ae_tendsto_timeAverage hu hmul
      (F.continuous.comp OnePoint.continuous_coe) (fun y ↦ F.norm_coe_le_norm y)
  exact h.mono fun _ hx ↦ isGeneric_of_dense hu hd hx

omit [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] in
/-- A generic point with dense trajectory in the support of a homogeneous measure
has the full equidistribution conclusion, with that measure as the limit. -/
theorem IsGeneric.equidistributes_of_orbitClosure {x : X} (hx : IsGeneric u μ x)
    (hmul : ∀ s t, u (s + t) = u s * u t)
    (hc : closure (Set.range fun t ↦ u t • x) = μ.support)
    (hh : μ.HasClosedHomogeneousOrbit (Subgroup.oneParameterRange u hmul)) :
    Equidistributes u x := by
  have hxs : x ∈ μ.support := by
    rw [← hc]
    rw [← orbit_oneParameterRange u hmul]
    exact subset_closure (mem_orbit_self (M := Subgroup.oneParameterRange u hmul) x)
  obtain ⟨L, hUL, hL, hconn, heq, hμ, hp⟩ := hh.exists_orbit_eq_support hxs
  exact ⟨L, hL, hconn, fun t ↦ hUL (show u t ∈ Subgroup.oneParameterRange u hmul from
    ⟨t, rfl⟩), heq.symm ▸ Measure.isClosed_support, hc.trans heq.symm, μ, inferInstance,
    hμ, hp, hx⟩

/-- Measure classification implies the equidistribution conclusion for almost every
starting point of each ergodic probability. -/
theorem ae_equidistributes_of_homogeneous (hu : Continuous u)
    (hmul : ∀ s t, u (s + t) = u s * u t)
    [ErgodicSMul (Subgroup.oneParameterRange u hmul) X μ]
    (hh : μ.HasClosedHomogeneousOrbit (Subgroup.oneParameterRange u hmul)) :
    ∀ᵐ x ∂μ, Equidistributes u x := by
  filter_upwards [ae_isGeneric (μ := μ) hu hmul,
    MeasureTheory.ae_closure_orbit_eq_support (Subgroup.oneParameterRange u hmul) (μ := μ)]
    with x hx hc
  rw [orbit_oneParameterRange] at hc
  exact hx.equidistributes_of_orbitClosure hmul hc hh

end MulAction
