/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Trajectory.Basic
import TauCeti.Dynamics.HardSphere.Trajectory.Symmetries
import TauCeti.Dynamics.HardSphere.Trajectory.Uniqueness

/-!
# Good configurations of hard spheres

A configuration of `N` hard spheres is **good** if a hard-sphere trajectory defined for all times,
past and future, passes through it at time `0` (`TauCeti.HardSphere.goodSet`). The hard-sphere flow
is defined on the good configurations. In Euclidean space with `0 < ε`, almost every configuration
of the hard-core set is good (Alexander's theorem; Proposition 4.1.1 of the reference). This is not
proved here.

The good set is invariant along trajectories and under the symmetries of the dynamics. Its elements
lie in the hard-core set, their contact pairs form a matching, and these pairs are outgoing, as the
velocities of a trajectory are right-continuous. `TauCeti.Dynamics.HardSphere.GoodSet.Breakdown`
describes the remaining bad configurations, and `TauCeti.Dynamics.HardSphere.GoodSet.TwoSpheres` all
of them for two spheres. Nothing is assumed on the diameter `ε` in this file.

## Main results

* `TauCeti.HardSphere.existsUnique_isTrajectory_of_mem_goodSet`: exactly one trajectory for all
  times passes through a good configuration at time `0`.
* `TauCeti.HardSphere.IsTrajectory.mem_goodSet`: a trajectory for all times stays in the good set.
* `TauCeti.HardSphere.reversal_mem_goodSet_iff`, `TauCeti.HardSphere.comp_mem_goodSet_iff`,
  `TauCeti.HardSphere.translatePositions_mem_goodSet_iff` and
  `TauCeti.HardSphere.boostVelocities_mem_goodSet_iff`: the good set is invariant under time
  reversal, relabelling, common translations of the positions and Galilean boosts.
* `TauCeti.HardSphere.goodSet_eq_univ_of_le_one`: for at most one particle every configuration is
  good.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the hard-sphere dynamics).
-/

public section

open Set

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureTheory.MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε : ℝ} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}

/-- The **good configurations** of `N` hard spheres of diameter `ε`: those through which a
trajectory defined for all times passes at time `0`. -/
def goodSet (ε : ℝ) (N : ℕ) : Set (Fin N → X × EuclideanSpace ℝ (Fin d)) :=
  {Z | ∃ γ, IsTrajectory d ε univ γ ∧ γ 0 = Z}

/-- A configuration is good if a trajectory for all times passes through it at time `0`. -/
theorem mem_goodSet_iff : Z ∈ goodSet ε N ↔ ∃ γ, IsTrajectory d ε univ γ ∧ γ 0 = Z := Iff.rfl

/-- **Invariance along trajectories**: every value of a trajectory for all times is good. -/
theorem IsTrajectory.mem_goodSet {γ : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hγ : IsTrajectory d ε univ γ) (t : ℝ) : γ t ∈ goodSet ε N :=
  ⟨fun s ↦ γ (s + t), hγ.comp_add_right t, by simp⟩

/-- Exactly one trajectory for all times passes through a good configuration at time `0`. -/
theorem existsUnique_isTrajectory_of_mem_goodSet (hZ : Z ∈ goodSet ε N) :
    ∃! γ, IsTrajectory d ε univ γ ∧ γ 0 = Z := by
  obtain ⟨γ, hγ, h0⟩ := hZ
  exact ⟨γ, ⟨hγ, h0⟩, fun γ' h ↦ funext fun t ↦
    IsTrajectory.eqOn ordConnected_univ h.1 hγ (mem_univ 0) (h.2.trans h0.symm) (mem_univ t)⟩

/-- Good configurations lie in the closed hard-core set. -/
theorem goodSet_subset_hardCoreSet :
    (goodSet ε N : Set (Fin N → X × EuclideanSpace ℝ (Fin d))) ⊆ hardCoreSet ε N := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact hγ.mem_hardCoreSet 0 (mem_univ 0)

/-- The contact pairs of a good configuration form a matching: no sphere touches two others. -/
theorem isContactMatching_of_mem_goodSet (hZ : Z ∈ goodSet ε N) : IsContactMatching ε Z := by
  obtain ⟨γ, hγ, rfl⟩ := hZ
  exact hγ.isContactMatching 0 (mem_univ 0)

/-- The contact pairs of a good configuration are outgoing. -/
theorem normalVelocity_pos_of_mem_goodSet (hZ : Z ∈ goodSet ε N) {i j : Fin N}
    (hij : s(i, j) ∈ contactPairs ε Z) : 0 < normalVelocity d ε Z i j := by
  obtain ⟨γ, hγ, rfl⟩ := hZ
  exact hγ.normalVelocity_pos 0 (mem_univ 0) i j hij

/-- For at most one particle every configuration is good: the free motion is a trajectory. -/
theorem goodSet_eq_univ_of_le_one (hN : N ≤ 1) :
    (goodSet ε N : Set (Fin N → X × EuclideanSpace ℝ (Fin d))) = univ :=
  eq_univ_of_forall fun Z ↦ ⟨fun t ↦ freeFlow d X N t Z,
    isTrajectory_freeFlow fun t _ ↦ by simp [openHardCoreSet_eq_univ_of_le_one hN],
    Flow.map_zero_apply _ Z⟩

/-! ### Symmetries -/

/-- **Time reversal** keeps the good set. -/
@[simp]
theorem reversal_mem_goodSet_iff : reversal d ε Z ∈ goodSet ε N ↔ Z ∈ goodSet ε N := by
  have h {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (hZ : Z ∈ goodSet ε N) :
      reversal d ε Z ∈ goodSet ε N := by
    obtain ⟨γ, hγ, rfl⟩ := hZ
    exact ⟨_, hγ.reversal ordConnected_univ, by simp⟩
  exact ⟨fun hZ ↦ reversal_reversal ε Z ▸ h hZ, h⟩

/-- **Relabelling** the particles keeps the good set. -/
@[simp]
theorem comp_mem_goodSet_iff (e : Equiv.Perm (Fin N)) : Z ∘ e ∈ goodSet ε N ↔ Z ∈ goodSet ε N := by
  have h {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (e : Equiv.Perm (Fin N))
      (hZ : Z ∈ goodSet ε N) : Z ∘ e ∈ goodSet ε N := by
    obtain ⟨γ, hγ, rfl⟩ := hZ
    exact ⟨_, hγ.comp_perm e, rfl⟩
  refine ⟨fun hZ ↦ ?_, h e⟩
  simpa [Function.comp_assoc] using h e⁻¹ hZ

/-- **Translating all positions** by a common vector keeps the good set. -/
@[simp]
theorem translatePositions_mem_goodSet_iff (y : X) :
    translatePositions y Z ∈ goodSet ε N ↔ Z ∈ goodSet ε N := by
  have h {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (y : X) (hZ : Z ∈ goodSet ε N) :
      translatePositions y Z ∈ goodSet ε N := by
    obtain ⟨γ, hγ, rfl⟩ := hZ
    exact ⟨_, hγ.translatePositions y, rfl⟩
  refine ⟨fun hZ ↦ ?_, h y⟩
  convert h (-y) hZ
  ext i <;> simp

/-- **Galilean boosts** keep the good set. -/
@[simp]
theorem boostVelocities_mem_goodSet_iff (c : EuclideanSpace ℝ (Fin d)) :
    boostVelocities c Z ∈ goodSet ε N ↔ Z ∈ goodSet ε N := by
  have h {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (c : EuclideanSpace ℝ (Fin d))
      (hZ : Z ∈ goodSet ε N) : boostVelocities c Z ∈ goodSet ε N := by
    obtain ⟨γ, hγ, rfl⟩ := hZ
    exact ⟨_, hγ.boost ordConnected_univ c, by ext i <;> simp⟩
  refine ⟨fun hZ ↦ ?_, h c⟩
  convert h (-c) hZ
  ext i <;> simp

end TauCeti.HardSphere
