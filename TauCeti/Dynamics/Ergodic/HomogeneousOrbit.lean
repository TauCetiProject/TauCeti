/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.HomogeneousMeasure
import TauCeti.Dynamics.Ergodic.Action.DenseOrbit
import Mathlib.Tactic.Linarith
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Orbit closures in the support of a homogeneous measure

Under measure classification, almost every point of an ergodic probability
has a homogeneous orbit closure.
-/

@[expose] public section

open MeasureTheory MulAction Set Filter
open scoped Topology

namespace Subgroup

variable {G : Type*} [Group G] (u : ℝ → G)
  (hmul : ∀ s t, u (s + t) = u s * u t)

/-- The subgroup traced out by a one-parameter group, before taking its closure. -/
def oneParameterRange : Subgroup G :=
  (MonoidHom.mk' (fun t : Multiplicative ℝ ↦ u t.toAdd)
    (fun s t ↦ hmul s.toAdd t.toAdd)).range

@[simp] theorem mem_oneParameterRange {g : G} :
    g ∈ oneParameterRange u hmul ↔ ∃ t, u t = g := by
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.toAdd, ht⟩, fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht⟩⟩

/-- The image subgroup has the same underlying set as the trajectory in the group. -/
theorem coe_oneParameterRange : (oneParameterRange u hmul : Set G) = range u := by
  ext g
  exact mem_oneParameterRange u hmul

end Subgroup

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MeasurableSpace X] [MulAction G X]

/-- The orbit closure is a single orbit of a closed connected group that contains
the acting subgroup. This orbit carries an invariant probability. -/
def HasHomogeneousOrbitClosure (U : Subgroup G) (x : X) : Prop :=
  ∃ L : Subgroup G, U ≤ L ∧ IsClosed (L : Set G) ∧ ConnectedSpace L ∧
    closure (orbit U x) = orbit L x ∧
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν (orbit L x)ᶜ = 0 ∧
      ∀ l : L, MeasurePreserving (fun y : X ↦ l • y) ν ν

/-- The trajectory is dense in a closed homogeneous orbit, and its time averages
converge to the integrals for an invariant probability on this orbit. -/
def Equidistributes (u : ℝ → G) (x : X) : Prop :=
  ∃ L : Subgroup G, IsClosed (L : Set G) ∧ ConnectedSpace L ∧
    (∀ t, u t ∈ L) ∧ IsClosed (orbit L x) ∧
    closure (range (fun t : ℝ ↦ u t • x)) = orbit L x ∧
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν (orbit L x)ᶜ = 0 ∧
      (∀ l : L, MeasurePreserving (fun y : X ↦ l • y) ν ν) ∧
      ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, f (u t • x)) / T)
          atTop (𝓝 (∫ y, f y ∂ν))

omit [TopologicalSpace G] [TopologicalSpace X] [MeasurableSpace X] in
/-- The orbit of the image subgroup is the range of the trajectory. -/
theorem orbit_oneParameterRange (u : ℝ → G)
    (hmul : ∀ s t, u (s + t) = u s * u t) (x : X) :
    orbit (Subgroup.oneParameterRange u hmul) x = range (fun t ↦ u t • x) := by
  ext y
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨t, rfl⟩ := (Subgroup.mem_oneParameterRange u hmul).mp hg
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨u t, (Subgroup.mem_oneParameterRange u hmul).mpr ⟨t, rfl⟩⟩, rfl⟩

end MulAction

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MeasurableSpace X] [MulAction G X]

/-- If the measure is homogeneous, any point of the support can serve as the
base point. The orbit through that point equals the entire support. -/
theorem _root_.MeasureTheory.Measure.HasClosedHomogeneousOrbit.exists_orbit_eq_support
    [BorelSpace X] [ContinuousSMul G X] {U : Subgroup G} {μ : Measure X}
    (h : μ.HasClosedHomogeneousOrbit U) {x : X} (hx : x ∈ μ.support) :
    ∃ L : Subgroup G, U ≤ L ∧ IsClosed (L : Set G) ∧ ConnectedSpace L ∧
      orbit L x = μ.support ∧ μ (orbit L x)ᶜ = 0 ∧
      ∀ l : L, MeasurePreserving (fun y : X ↦ l • y) μ μ := by
  obtain ⟨L, y, hUL, hc, hconn, hclosed, hμ, hp⟩ := Measure.hasClosedHomogeneousOrbit_def.mp h
  have : SMulInvariantMeasure L X μ := ((smulInvariantMeasure_tfae L μ).out 7 1).mp hp
  have hs := Measure.support_subset_of_isClosed hclosed (μ := μ) hμ
  have he : orbit L x = orbit L y := orbit_eq_iff.mpr (hs hx)
  have heq := Measure.orbit_eq_support_of_support_subset_orbit (le_refl L) hs hx
  exact ⟨L, hUL, hc, hconn, heq, he.symm ▸ hμ, hp⟩

/-- A point with dense orbit in the support of a homogeneous probability
has a homogeneous orbit closure. -/
theorem hasHomogeneousOrbitClosure_of_support [BorelSpace X] [ContinuousSMul G X]
    {U : Subgroup G} {μ : Measure X} [IsProbabilityMeasure μ] (h : μ.HasClosedHomogeneousOrbit U)
    {x : X} (hx : closure (orbit U x) = μ.support) : HasHomogeneousOrbitClosure U x := by
  have hxs : x ∈ μ.support := hx ▸ subset_closure (mem_orbit_self (M := U) x)
  obtain ⟨L, hUL, hc, hconn, heq, hμ, hp⟩ := h.exists_orbit_eq_support hxs
  exact ⟨L, hUL, hc, hconn, hx.trans heq.symm, μ, inferInstance, hμ, hp⟩

/-- Under measure classification, almost every point of an ergodic probability
has a homogeneous orbit closure. This does not yet treat exceptional trajectories. -/
theorem ae_hasHomogeneousOrbitClosure [BorelSpace X] [SecondCountableTopology X]
    [ContinuousSMul G X] {U : Subgroup G} {μ : Measure X} [IsProbabilityMeasure μ]
    [ErgodicSMul U X μ] (h : μ.HasClosedHomogeneousOrbit U) :
    ∀ᵐ x ∂μ, HasHomogeneousOrbitClosure U x := by
  exact (MeasureTheory.ae_closure_orbit_eq_support U (μ := μ)).mono fun _ hx ↦
    hasHomogeneousOrbitClosure_of_support h hx

end MulAction
