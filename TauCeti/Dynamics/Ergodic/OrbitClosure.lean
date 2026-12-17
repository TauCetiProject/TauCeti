/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Homogeneous orbit closures and equidistribution

The orbit and time average conclusions of §4.2 of the Tau Ceti roadmap make sense
for any group action. Equidistribution gives a homogeneous orbit closure for the
image subgroup. At a fixed point of a continuous flow the limiting probability
is the Dirac measure.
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

/-- Equidistribution gives the orbit closure conclusion for the image subgroup. -/
theorem Equidistributes.hasHomogeneousOrbitClosure {u : ℝ → G} {x : X}
    (h : Equidistributes u x) (hmul : ∀ s t, u (s + t) = u s * u t) :
    HasHomogeneousOrbitClosure (Subgroup.oneParameterRange u hmul) x := by
  obtain ⟨L, hc, hconn, hU, -, he, ν, hν, hs, hi, -⟩ := h
  refine ⟨L, ?_, hc, hconn, ?_, ν, hν, hs, hi⟩
  · intro g hg
    obtain ⟨t, rfl⟩ := (Subgroup.mem_oneParameterRange u hmul).mp hg
    exact hU t
  · rwa [orbit_oneParameterRange]

/-- A continuous one-parameter subgroup equidistributes at each fixed point.
The closure of its image acts on the singleton orbit and preserves the Dirac measure. -/
theorem equidistributes_of_fixed [IsTopologicalGroup G] [T2Space X] [BorelSpace X]
    [ContinuousSMul G X] {u : ℝ → G} (hu : Continuous u)
    (hmul : ∀ s t, u (s + t) = u s * u t) {x : X} (hx : ∀ t, u t • x = x) :
    Equidistributes u x := by
  let H := Subgroup.oneParameterRange u hmul
  let L := H.topologicalClosure
  have hL : (L : Set G) = closure (range u) := by
    rw [show L = H.topologicalClosure from rfl, Subgroup.topologicalClosure_coe,
      Subgroup.coe_oneParameterRange]
  have hconn : ConnectedSpace L := by
    apply isConnected_iff_connectedSpace.mp
    rw [hL]
    exact (isConnected_range hu).closure
  have hfix (g : L) : g • x = x := by
    have hcl : IsClosed {a : G | a • x = x} :=
      isClosed_eq (continuous_id.smul continuous_const) continuous_const
    have hg : g.val ∈ closure (range u) := hL ▸ g.property
    exact closure_minimal (range_subset_iff.mpr hx) hcl hg
  have horb : orbit L x = {x} := by
    rw [orbit, show (fun g : L ↦ g • x) = fun _ ↦ x from funext hfix, range_const]
  refine ⟨L, H.isClosed_topologicalClosure, hconn, fun t ↦ ?_, horb.symm ▸ isClosed_singleton,
    ?_, Measure.dirac x, inferInstance, ?_, fun g ↦ ?_, fun f _ _ ↦ ?_⟩
  · exact H.le_topologicalClosure ((Subgroup.mem_oneParameterRange u hmul).mpr ⟨t, rfl⟩)
  · simp [hx, horb]
  · simp [horb]
  · have hm : Measurable (fun y : X ↦ g • y) := (continuous_const_smul g.val).measurable
    exact ⟨hm, by rw [Measure.map_dirac' hm, hfix]⟩
  · rw [integral_dirac]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    simp only [hx, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact (mul_div_cancel_left₀ (f x) ht.ne').symm

end MulAction
