/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Invariants
public import TauCeti.Dynamics.HardSphere.FreeFlow.Invariants
public import TauCeti.Dynamics.HardSphere.Trajectory.Basic

/-!
# Collision invariants along hard-sphere trajectories

A function of the phase point that is invariant under the free flow and under the contact
scattering `σ_M` is constant along every hard-sphere trajectory on an order-connected set of times
(`TauCeti.HardSphere.IsTrajectory.apply_eq_apply_of_invariant`): near each time a trajectory is
the free motion of its state after that time and of the scattered state before it. In particular
the total momentum `P(V) = Σ_i v_i` and the kinetic energy `H(V) = ½ Σ_i |v_i|²` are conserved
along trajectories (`TauCeti.HardSphere.IsTrajectory.totalMomentum_eq`,
`TauCeti.HardSphere.IsTrajectory.kineticEnergy_eq`), for every diameter `ε`.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §2.1.3 (the conservation of momentum and energy in a collision).
-/

public section

open Filter Set Topology

namespace TauCeti.HardSphere

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureTheory.MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε : ℝ} {J : Set ℝ}
  {Z : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d)}

/-- A function of the phase point that is invariant under the free flow and under the contact
scattering takes the same value at all times of a trajectory on an order-connected set. -/
theorem IsTrajectory.apply_eq_apply_of_invariant {β : Type*}
    {f : (Fin N → X × EuclideanSpace ℝ (Fin d)) → β}
    (hfS : ∀ τ W, f (freeFlow d X N τ W) = f W) (hfσ : ∀ W, f (contactScatter d ε W) = f W)
    (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    f (Z s) = f (Z t) := by
  refine hJ.isPreconnected.induction₂ (fun a b ↦ f (Z a) = f (Z b)) (fun a ha ↦ ?_)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ _ _ h ↦ h.symm) hs ht
  have hJa : J = J ∩ Iio a ∪ J ∩ Ici a := by
    rw [← inter_union_distrib_left, Iio_union_Ici, inter_univ]
  rw [hJa, nhdsWithin_union, eventually_sup]
  constructor
  · filter_upwards [hZ.eventually_eq_freeFlow_contactScatter_nhdsWithin_Iio hJ ha] with r hr
    rw [hr, hfS, hfσ]
  · filter_upwards [hZ.eventually_eq_freeFlow_nhdsWithin_Ici hJ ha] with r hr
    rw [hr, hfS]

/-- **Conservation of momentum**: the total momentum is constant along a trajectory on an
order-connected set of times. -/
theorem IsTrajectory.totalMomentum_eq (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    totalMomentum (fun i ↦ (Z s i).2) = totalMomentum fun i ↦ (Z t i).2 :=
  hZ.apply_eq_apply_of_invariant (f := fun W ↦ totalMomentum fun i ↦ (W i).2)
    (totalMomentum_freeFlow) (totalMomentum_contactScatter ε) hJ hs ht

/-- **Conservation of energy**: the kinetic energy is constant along a trajectory on an
order-connected set of times. -/
theorem IsTrajectory.kineticEnergy_eq (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    kineticEnergy (fun i ↦ (Z s i).2) = kineticEnergy fun i ↦ (Z t i).2 :=
  hZ.apply_eq_apply_of_invariant (f := fun W ↦ kineticEnergy fun i ↦ (W i).2)
    (kineticEnergy_freeFlow) (kineticEnergy_contactScatter ε) hJ hs ht

end TauCeti.HardSphere
