/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Trajectory.Basic

/-!
# Uniqueness of hard-sphere trajectories

Two hard-sphere trajectories on an order-connected set of times `J` that agree at one time of `J`
agree on all of `J` (`TauCeti.HardSphere.IsTrajectory.eqOn`). This holds for every diameter `ε`
and at every initial state, including states with contacts.

Near a time `t` of `J`, each trajectory is, after `t`, the free motion of its state at `t`, and,
before `t`, the free motion of the contact scattering of its state at `t`. The free flow and the
contact scattering are injective, so whether two trajectories agree at a time `r` close to `t` is
decided by whether they agree at `t` (`TauCeti.HardSphere.IsTrajectory.eventually_eq_iff`). An
order-connected set of reals is preconnected, so the set of agreement times is all of `J` as soon
as it is nonempty. The outgoing condition on contacts is not used.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the hard-sphere dynamics, whose pathological trajectories are discussed there).
* Y. Deng, Z. Hani, X. Ma, *Long time derivation of the Boltzmann equation from hard sphere
  dynamics*, 2024, Proposition 1.2 (existence and uniqueness off a null set of initial data, in
  Euclidean space).
-/

public section

open Filter Set Topology

namespace TauCeti.HardSphere

open FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureTheory.MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε : ℝ} {J : Set ℝ}
  {Z Z' : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d)}

/-- Near each time `t` of an order-connected `J`, two trajectories on `J` agree at a time exactly
when they agree at `t`. -/
theorem IsTrajectory.eventually_eq_iff (hZ : IsTrajectory d ε J Z)
    (hZ' : IsTrajectory d ε J Z') (hJ : J.OrdConnected) {t : ℝ} (ht : t ∈ J) :
    ∀ᶠ r in 𝓝[J] t, Z r = Z' r ↔ Z t = Z' t := by
  have hJt : J = J ∩ Iio t ∪ J ∩ Ici t := by
    rw [← inter_union_distrib_left, Iio_union_Ici, inter_univ]
  rw [hJt, nhdsWithin_union, eventually_sup]
  constructor
  · filter_upwards [hZ.eventually_eq_freeFlow_contactScatter_nhdsWithin_Iio hJ ht,
      hZ'.eventually_eq_freeFlow_contactScatter_nhdsWithin_Iio hJ ht] with r hr hr'
    rw [hr, hr', ← Flow.toHomeomorph_apply, ← Flow.toHomeomorph_apply,
      ((freeFlow d X N).toHomeomorph (r - t)).injective.eq_iff,
      (contactScatter_involutive ε).injective.eq_iff]
  · filter_upwards [hZ.eventually_eq_freeFlow_nhdsWithin_Ici hJ ht,
      hZ'.eventually_eq_freeFlow_nhdsWithin_Ici hJ ht] with r hr hr'
    rw [hr, hr', ← Flow.toHomeomorph_apply, ← Flow.toHomeomorph_apply,
      ((freeFlow d X N).toHomeomorph (r - t)).injective.eq_iff]

/-- **Uniqueness of hard-sphere trajectories**: two trajectories on an order-connected set of
times `J` that agree at one time of `J` agree on `J`, for every diameter `ε`. -/
theorem IsTrajectory.eqOn (hJ : J.OrdConnected) (hZ : IsTrajectory d ε J Z)
    (hZ' : IsTrajectory d ε J Z') {t₀ : ℝ} (ht₀ : t₀ ∈ J) (h : Z t₀ = Z' t₀) : EqOn Z Z' J :=
  fun _ ht ↦ (hJ.isPreconnected.induction₂ (fun a b ↦ Z a = Z' a ↔ Z b = Z' b)
    (fun _ ha ↦ (hZ.eventually_eq_iff hZ' hJ ha).mono fun _ h ↦ h.symm)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ _ _ h ↦ h.symm) ht₀ ht).1 h

end TauCeti.HardSphere
