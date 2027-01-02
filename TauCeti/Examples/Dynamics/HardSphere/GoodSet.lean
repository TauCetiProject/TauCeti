/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.GoodSet.Breakdown
public import TauCeti.Examples.Dynamics.HardSphere.Contact.Basic
import TauCeti.Dynamics.HardSphere.FreeFlow.Euclidean
import TauCeti.Dynamics.HardSphere.GoodSet.TwoSpheres

/-!
# Examples: good and bad configurations of hard spheres

For spheres of diameter `1` in the plane:

* **Two spheres in contact.** The state `TauCeti.Examples.HardSphere.touching v` is good if and only
  if the contact is outgoing, `0 < v 0`
  (`TauCeti.Examples.HardSphere.touching_mem_goodSet_iff`). An incoming contact, `v 0 < 0`, is not
  good, but its scattered state is
  (`TauCeti.Examples.HardSphere.contactScatter_touching_mem_goodSet_iff`).
* **A triple contact** is not good (`TauCeti.Examples.HardSphere.triple_notMem_goodSet`).
* **A grazing contact in the past.** Two spheres with relative position `(-2, 1)` and relative
  velocity `(-1, 0)` move freely without contact at all times `t ≥ 0`
  (`TauCeti.Examples.HardSphere.isTrajectory_pastGrazing`), but at time `-2` they were in grazing
  contact. The state is not good, since the dynamics breaks down after its time reversal
  (`TauCeti.Examples.HardSphere.breaksDown_reversal_pastGrazing`).
-/

public section

noncomputable section

namespace TauCeti.Examples.HardSphere

open Filter Set Topology TauCeti.HardSphere FlatPositionSpace _root_.HardSphere

/-- Two spheres in contact are a good configuration exactly if they separate. -/
theorem touching_mem_goodSet_iff (v : EuclideanSpace ℝ (Fin 2)) :
    touching v ∈ goodSet 1 2 ↔ 0 < v 0 := by
  have hn : ‖(touching v 0).1 - (touching v 1).1‖ = 1 := by simp [touching_zero, touching_one]
  have hi : inner ℝ ((touching v 0).1 - (touching v 1).1) ((touching v 0).2 - (touching v 1).2) =
      v 0 := by
    simp [touching_zero, touching_one, EuclideanSpace.inner_single_left]
  rw [mem_goodSet_two_iff zero_le_one, collisionDiscriminant_eq_inner_sq_of_norm_eq hn, hi]
  exact ⟨fun h ↦ h.2.1 hn, fun h ↦ ⟨hn.ge, fun _ ↦ h, fun h' ↦ (pow_pos h 2).ne' h'.2⟩⟩

/-- **Check: the scattered state of an incoming contact is good**, although the contact itself is
not. -/
theorem contactScatter_touching_mem_goodSet_iff (v : EuclideanSpace ℝ (Fin 2)) :
    contactScatter 2 1 (touching v) ∈ goodSet 1 2 ↔ v 0 < 0 := by
  have h : reversal 2 1 (contactScatter 2 1 (touching v)) = touching (-v) := by
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      rw [reversal_apply, contactScatter_contactScatter] <;> simp
  rw [← reversal_mem_goodSet_iff, h, touching_mem_goodSet_iff, PiLp.neg_apply, neg_pos]

/-- A configuration with a triple contact is not good. -/
theorem triple_notMem_goodSet : triple ∉ goodSet 1 3 :=
  fun h ↦ not_isContactMatching_triple (isContactMatching_of_mem_goodSet h)

/-- Two spheres with relative position `(-2, 1)` and relative velocity `(-1, 0)`. -/
def pastGrazing : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  ![(!₂[-2, 1], !₂[-1, 0]), (0, 0)]

/-- The first sphere is at `(-2, 1)` and has velocity `(-1, 0)`. -/
@[simp]
theorem pastGrazing_zero : pastGrazing 0 = (!₂[-2, 1], !₂[-1, 0]) := by
  simp [pastGrazing]

/-- The second sphere is at rest at the origin. -/
@[simp]
theorem pastGrazing_one : pastGrazing 1 = (0, 0) := by
  simp [pastGrazing]

private theorem contactPairs_pastGrazing : contactPairs 1 pastGrazing = ∅ := by
  have h : pastGrazing ∈ openHardCoreSet 1 2 := by
    refine mem_openHardCoreSet_two_iff.2 (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_)
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [Fin.sum_univ_two]
  exact (contactPairs_eq_empty_iff_mem_openHardCoreSet (openHardCoreSet_subset_hardCoreSet h)).2 h

/-- **A grazing contact in the past**: the reversed motion of `pastGrazing` is free up to a grazing
contact at time `2`. -/
theorem breaksDown_reversal_pastGrazing : BreaksDown 2 1 (reversal 2 1 pastGrazing) := by
  rw [reversal_eq_negVelocities_of_contactPairs_eq_empty contactPairs_pastGrazing]
  have hD : collisionDiscriminant 1
      ((negVelocities pastGrazing 0).1 - (negVelocities pastGrazing 1).1)
      ((negVelocities pastGrazing 0).2 - (negVelocities pastGrazing 1).2) = 0 := by
    simp [collisionDiscriminant_def, EuclideanSpace.norm_sq_eq, PiLp.inner_apply,
      Fin.sum_univ_two]
  refine breaksDown_of_collisionDiscriminant_eq_zero zero_le_one hD ?_
  rw [collisionTime_def, hD]
  simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two]

/-- The motion of `pastGrazing` at the times `t ≥ 0` is free, without contact. -/
theorem isTrajectory_pastGrazing :
    IsTrajectory 2 1 (Ici 0) fun t ↦ freeFlow 2 (EuclideanSpace ℝ (Fin 2)) 2 t pastGrazing := by
  refine isTrajectory_freeFlow fun t ht ↦ (freeFlow_mem_openHardCoreSet_two_iff t).2 ?_
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have ht : 0 ≤ t := ht
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]
  nlinarith

/-- The state is not good, although its motion at the times `t ≥ 0` is a trajectory without contact.
-/
theorem pastGrazing_notMem_goodSet : pastGrazing ∉ goodSet 1 2 :=
  fun h ↦ (mem_goodSet_iff_not_breaksDown.1 h).2.2.2.2 breaksDown_reversal_pastGrazing

end TauCeti.Examples.HardSphere
