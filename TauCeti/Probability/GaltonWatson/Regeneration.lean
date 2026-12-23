/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Regeneration
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Independence.Stopping
public import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Regeneration of the forest height process

For independent offspring counts with common law `ν`, restart the height process at
a stopping time of the Łukasiewicz walk by subtracting the running minimum since that time.
On every event in the stopped history intersected with the finite-time event, the resulting
path has the original height law multiplied by the probability of the intersection
(`MeasureTheory.IsStoppingTime.hasLaw_restrict_restartedForestHeight`). In particular,
at an almost surely finite time the restarted path is independent of the stopped history.

This is the regeneration property used to control successive rises of the height process
in Duquesne and Le Gall, *Random trees, Lévy processes and spatial branching processes*,
Astérisque 281 (2002), Lemma 2.3.5. It requires no moment or extinction hypothesis.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

@[fun_prop]
theorem measurable_forestHeight : Measurable forestHeight :=
  measurable_pi_iff.mpr fun n ↦ (dependsOn_forestHeight n).measurable (finite_Iio n)

@[fun_prop]
theorem measurable_forestWalk : Measurable forestWalk :=
  measurable_pi_iff.mpr fun n ↦ (dependsOn_forestWalk le_rfl).measurable (finite_Iio n)

/-- The history of the Łukasiewicz walk, including its value at the current vertex. -/
noncomputable def forestWalkFiltration : Filtration ℕ (MeasurableSpace.pi (X := fun _ : ℕ ↦ ℕ)) :=
  Filtration.natural (fun n x ↦ forestWalk x n)
    (fun n ↦ ((measurable_pi_apply n).comp measurable_forestWalk).stronglyMeasurable)

theorem forestWalkFiltration_def :
    forestWalkFiltration = Filtration.natural (fun n x ↦ forestWalk x n)
      (fun n ↦ ((measurable_pi_apply n).comp measurable_forestWalk).stronglyMeasurable) := (rfl)

/-- At time `n` the walk reveals exactly the offspring numbers at indices below `n`. -/
theorem forestWalkFiltration_apply (n : ℕ) :
    forestWalkFiltration n = cylinderEvents (Iio n) := by
  rw [forestWalkFiltration_def, Filtration.natural]
  apply le_antisymm
  · exact iSup_le fun k ↦ iSup_le fun hk ↦ measurable_iff_comap_le.mp
      ((dependsOn_forestWalk hk).measurable_cylinderEvents (finite_Iio n))
  · refine iSup_le fun j ↦ iSup_le fun hj ↦ measurable_iff_comap_le.mp ?_
    have hw (k : ℕ) (hk : k ≤ n) :
        Measurable[forestWalkFiltration n] (fun x ↦ forestWalk x k) := by
      rw [forestWalkFiltration_def, Filtration.natural]
      exact measurable_iff_comap_le.mpr (le_iSup₂_of_le k hk le_rfl)
    have he : (fun x : ℕ → ℕ ↦ x j) =
        fun x ↦ (forestWalk x (j + 1) - forestWalk x j + 1).toNat := by
      funext x
      rw [forestWalk_succ]
      omega
    rw [he]
    exact (measurable_of_countable Int.toNat).comp
      (((hw (j + 1) hj).sub (hw j (le_of_lt hj))).add_const 1)

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- At a deterministic cut the remaining offspring sequence is independent of the walk so far. -/
theorem indep_shift_forestWalkFiltration (n : ℕ) :
    Indep (MeasurableSpace.comap (fun x : ℕ → ℕ ↦ fun j ↦ x (n + j)) inferInstance)
      (forestWalkFiltration n) (Measure.infinitePi fun _ ↦ ν) := by
  rw [forestWalkFiltration_apply]
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hp := hi.indepFun_prefix_shift (fun i ↦ (measurable_pi_apply i).aemeasurable) n
  refine indep_of_indep_of_le_right hp.symm ?_
  refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
  have h := MeasurableSpace.comap_mono (g := fun x : ℕ → ℕ ↦ fun i : Fin n ↦ x i)
    (measurable_pi_apply (X := fun _ : Fin n ↦ ℕ) ⟨j, hj⟩).comap_le
  rw [MeasurableSpace.comap_comp] at h
  exact h

end TauCeti

namespace MeasureTheory.IsStoppingTime

open TauCeti

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {τ : (ℕ → ℕ) → WithTop ℕ}

private theorem hasLaw_shift_height (n : ℕ) :
    HasLaw (fun x ↦ forestHeight (fun j ↦ x (n + j)))
      ((Measure.infinitePi fun _ : ℕ ↦ ν).map forestHeight) (Measure.infinitePi fun _ ↦ ν) := by
  apply (hasLaw_map measurable_forestHeight.aemeasurable).fun_comp
  exact ⟨(measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (n + j)).aemeasurable,
    Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ ↦ ν) (fun _ _ h ↦ Nat.add_left_cancel h)⟩

private theorem indep_shift_height (n : ℕ) :
    Indep (MeasurableSpace.comap (fun x ↦ forestHeight (fun j ↦ x (n + j))) inferInstance)
      (forestWalkFiltration n) (Measure.infinitePi fun _ ↦ ν) := by
  refine indep_of_indep_of_le_left (indep_shift_forestWalkFiltration n) ?_
  have h := MeasurableSpace.comap_mono (g := fun x : ℕ → ℕ ↦ fun j ↦ x (n + j))
    (measurable_iff_comap_le.mp measurable_forestHeight)
  rw [MeasurableSpace.comap_comp] at h
  exact h

private theorem restart_eq_stoppedValue (τ : (ℕ → ℕ) → WithTop ℕ) :
    (fun x ↦ restartedForestHeight x (τ x).untopA) =
    stoppedValue (fun n x ↦ forestHeight (fun j ↦ x (n + j))) τ := by
  funext x
  rw [restartedForestHeight_eq, stoppedValue]

/-- **Regeneration of forest heights.** On any event of the stopped history where the
cut is finite, the height above the minimum since the cut has the original path law,
weighted by the mass of that event. This also applies to possibly infinite hitting times. -/
theorem hasLaw_restrict_restartedForestHeight (hτ : IsStoppingTime forestWalkFiltration τ)
    {A : Set (ℕ → ℕ)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    let B := A ∩ {x | τ x ≠ ⊤}
    HasLaw (fun x ↦ restartedForestHeight x (τ x).untopA)
      (P B • P.map forestHeight) (P.restrict B) := by
  dsimp only
  rw [restart_eq_stoppedValue]
  exact hτ.hasLaw_restrict_stoppedValue_of_countable_range (to_countable _)
    hasLaw_shift_height indep_shift_height hA

/-- At an almost surely finite stopping time the restarted height path has the same
law as the original height path. -/
theorem hasLaw_restartedForestHeight (hτ : IsStoppingTime forestWalkFiltration τ)
    (hfin : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ ν), τ x ≠ ⊤) :
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    HasLaw (fun x ↦ restartedForestHeight x (τ x).untopA) (P.map forestHeight) P := by
  dsimp only
  rw [restart_eq_stoppedValue]
  exact hτ.hasLaw_stoppedValue_of_countable_range (to_countable _) hfin
    hasLaw_shift_height indep_shift_height

/-- At an almost surely finite stopping time of the walk the entire restarted height
path is independent of the stopped history. -/
theorem indep_restartedForestHeight (hτ : IsStoppingTime forestWalkFiltration τ)
    (hfin : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ ν), τ x ≠ ⊤) :
    Indep (MeasurableSpace.comap (fun x ↦ restartedForestHeight x (τ x).untopA) inferInstance)
      hτ.measurableSpace (Measure.infinitePi fun _ ↦ ν) := by
  rw [restart_eq_stoppedValue]
  exact hτ.indep_stoppedValue_of_countable_range (to_countable _) hfin
    hasLaw_shift_height indep_shift_height

end MeasureTheory.IsStoppingTime
