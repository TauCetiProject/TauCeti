/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Homogeneous.Measure
public import TauCeti.Dynamics.Ergodic.Action.Homogeneous.FiniteVolume
public import Mathlib.MeasureTheory.Integral.IntervalAverage

/-!
# Equidistribution on a homogeneous orbit

`TauCeti.Equidistributes` combines density in a closed orbit with convergence of
time averages to an invariant probability there. For a one-parameter group this
implies `TauCeti.HasHomogeneousOrbitClosure` for its image subgroup.
The criterion `TauCeti.hasHomogeneousOrbitClosure_iff_exists_connectedSubgroup`
uses a closed connected subgroup with a closed orbit of finite volume.

## References

* Dave Witte Morris, *Introduction to Arithmetic Groups* (2015, version 6),
  Definition 20.3.2 and Theorem 20.3.3, pp. 412–413, on Ratner's
  equidistribution theorem.
-/

public section

open Filter MeasureTheory MulAction Set
open scoped Topology

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MeasurableSpace X] [MulAction G X]

/-- The orbit closure is a single orbit of a closed connected group that contains
the acting subgroup. This orbit carries an invariant probability. -/
def HasHomogeneousOrbitClosure (U : Subgroup G) (x : X) : Prop :=
  ∃ L : Subgroup G, U ≤ L ∧ IsClosed (L : Set G) ∧ ConnectedSpace L ∧
    closure (orbit U x) = orbit L x ∧ L.HasClosedFiniteVolumeOrbit x

theorem hasHomogeneousOrbitClosure_iff {U : Subgroup G} {x : X} :
    HasHomogeneousOrbitClosure U x ↔
      ∃ L : Subgroup G, U ≤ L ∧ IsClosed (L : Set G) ∧ ConnectedSpace L ∧
        closure (orbit U x) = orbit L x ∧
        ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν (orbit L x)ᶜ = 0 ∧
          ∀ l : L, MeasurePreserving (fun y : X ↦ l • y) ν ν := by
  constructor
  · rintro ⟨L, hu, hc, hl, he, hv⟩
    exact ⟨L, hu, hc, hl, he, hv.exists_isProbabilityMeasure⟩
  · rintro ⟨L, hu, hc, hl, he, hv⟩
    exact ⟨L, hu, hc, hl, he, he ▸ isClosed_closure, hv⟩

/-- An orbit closure is homogeneous if and only if it is the closed orbit of finite
volume of a closed connected subgroup that contains the acting subgroup. -/
theorem hasHomogeneousOrbitClosure_iff_exists_connectedSubgroup {U : Subgroup G} {x : X} :
    HasHomogeneousOrbitClosure U x ↔
      ∃ L : Subgroup G, U ≤ L ∧ closure (orbit U x) = orbit L x ∧
        L.IsClosedConnectedWithClosedFiniteVolumeOrbit x := by
  constructor
  · rintro ⟨L, hu, hc, hl, he, hv⟩
    exact ⟨L, hu, he, hc, hl, hv⟩
  · rintro ⟨L, hu, he, hv⟩
    exact ⟨L, hu, hv.closed, hv.connected, he, hv.hasClosedFiniteVolumeOrbit⟩

/-- The trajectory is dense in a closed homogeneous orbit, and its time averages
converge to the integrals for an invariant probability on this orbit. -/
def Equidistributes (u : ℝ → G) (x : X) : Prop :=
  ∃ L : Subgroup G, IsClosed (L : Set G) ∧ ConnectedSpace L ∧
    (∀ t, u t ∈ L) ∧ IsClosed (orbit L x) ∧
    closure (range (fun t : ℝ ↦ u t • x)) = orbit L x ∧
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν (orbit L x)ᶜ = 0 ∧
      (∀ l : L, MeasurePreserving (fun y : X ↦ l • y) ν ν) ∧
      ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun T : ℝ ↦ ⨍ t in (0 : ℝ)..T, f (u t • x)) atTop (𝓝 (∫ y, f y ∂ν))

theorem equidistributes_iff {u : ℝ → G} {x : X} :
    Equidistributes u x ↔
      ∃ L : Subgroup G, IsClosed (L : Set G) ∧ ConnectedSpace L ∧
        (∀ t, u t ∈ L) ∧ IsClosed (orbit L x) ∧
        closure (range (fun t : ℝ ↦ u t • x)) = orbit L x ∧
        ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν (orbit L x)ᶜ = 0 ∧
          (∀ l : L, MeasurePreserving (fun y : X ↦ l • y) ν ν) ∧
          ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
            Tendsto (fun T : ℝ ↦ ⨍ t in (0 : ℝ)..T, f (u t • x)) atTop (𝓝 (∫ y, f y ∂ν)) :=
  Iff.rfl

/-- A closed connected group and an invariant probability on its orbit witness
equidistribution when the trajectory has that orbit closure and the prescribed averages. -/
theorem Equidistributes.of_orbit {u : ℝ → G} {x : X} {L : Subgroup G}
    (hc : IsClosed (L : Set G)) (hconn : ConnectedSpace L) (hu : ∀ t, u t ∈ L)
    (he : closure (range (fun t : ℝ ↦ u t • x)) = orbit L x)
    (ν : Measure X) [IsProbabilityMeasure ν] (hs : ν (orbit L x)ᶜ = 0)
    (hi : ∀ l : L, MeasurePreserving (fun y : X ↦ l • y) ν ν)
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun T : ℝ ↦ ⨍ t in (0 : ℝ)..T, f (u t • x)) atTop (𝓝 (∫ y, f y ∂ν))) :
    Equidistributes u x :=
  equidistributes_iff.mpr ⟨L, hc, hconn, hu, he ▸ isClosed_closure, he, ν,
    inferInstance, hs, hi, h⟩

/-- Equidistribution gives a homogeneous orbit closure for the image subgroup. -/
theorem Equidistributes.hasHomogeneousOrbitClosure {u : AddChar ℝ G} {x : X}
    (h : Equidistributes u x) :
    HasHomogeneousOrbitClosure (AddChar.oneParameterRange u) x := by
  obtain ⟨L, hc, hconn, hu, -, he, ν, hν, hs, hi, -⟩ := equidistributes_iff.mp h
  rw [hasHomogeneousOrbitClosure_iff, AddChar.orbit_oneParameterRange]
  refine ⟨L, ?_, hc, hconn, he, ν, hν, hs, hi⟩
  intro g hg
  obtain ⟨t, rfl⟩ := (AddChar.mem_oneParameterRange u).mp hg
  exact hu t

end TauCeti
