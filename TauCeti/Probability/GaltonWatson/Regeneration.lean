/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Regeneration
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Probability.Independence.DrawShift
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Process.Filtration.Natural

/-!
# Regeneration of the forest height process

For independent offspring counts with common law `ν`, restart the height process at
a stopping time of the Łukasiewicz walk by subtracting the running minimum since that time.
On every event in the stopped history intersected with the finite-time event, the resulting
path has the original height law multiplied by the probability of the intersection
(`MeasureTheory.IsStoppingTime.hasLaw_restrict_restartedForestHeight`). In particular,
at an almost surely finite time the restarted path is independent of the stopped history.

`TauCeti.adapted_forestWalk` and `TauCeti.adapted_forestHeight` allow hitting times of
both processes to be studied in the same walk filtration.
The restart laws follow from the shift laws for arbitrary independent identically distributed
draws in `TauCeti.Probability.Independence.DrawShift`.

This is the regeneration property used to control successive rises of the height process
in Duquesne and Le Gall, *Random trees, Lévy processes and spatial branching processes*,
Astérisque 281 (2002), Lemma 2.3.5. It requires no moment or extinction hypothesis.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

open Probability

@[fun_prop]
theorem measurable_forestWalk : Measurable forestWalk :=
  measurable_pi_iff.mpr fun n ↦ (dependsOn_forestWalk le_rfl).measurable (finite_Iio n)

/-- The event that the walk stays at or above the level `a` before time `n` is measurable. -/
theorem measurableSet_setOf_forall_lt_le_forestWalk {n : ℕ} {a : ℤ} :
    MeasurableSet {x : ℕ → ℕ | ∀ j < n, a ≤ forestWalk x j} := by
  have (j : ℕ) : Measurable fun x ↦ forestWalk x j := by fun_prop
  measurability

/-- The history of the Łukasiewicz walk, including its value at the current vertex. -/
noncomputable def forestWalkFiltration : Filtration ℕ (MeasurableSpace.pi (X := fun _ : ℕ ↦ ℕ)) :=
  Filtration.natural (fun n x ↦ forestWalk x n)
    (fun n ↦ ((measurable_pi_apply n).comp measurable_forestWalk).stronglyMeasurable)

theorem forestWalkFiltration_def :
    forestWalkFiltration = Filtration.natural (fun n x ↦ forestWalk x n)
      (fun n ↦ ((measurable_pi_apply n).comp measurable_forestWalk).stronglyMeasurable) := (rfl)

/-- The Łukasiewicz walk is adapted to its own history. -/
theorem adapted_forestWalk : Adapted forestWalkFiltration (fun n x ↦ forestWalk x n) := by
  rw [forestWalkFiltration_def]
  exact (Filtration.stronglyAdapted_natural _).adapted

/-- The walk history is the filtration of past offspring draws. -/
theorem forestWalkFiltration_eq_drawFiltration :
    forestWalkFiltration = drawFiltration (fun i (x : ℕ → ℕ) ↦ x i) measurable_pi_apply := by
  apply le_antisymm
  · rw [forestWalkFiltration_def]
    apply (Filtration.natural_le_iff _ _ _).mpr
    intro n
    rw [drawFiltration_apply]
    exact (dependsOn_forestWalk le_rfl).measurable_cylinderEvents (finite_Iio n)
  · apply (drawFiltration_le_iff _).mpr
    intro j
    have he : (fun x : ℕ → ℕ ↦ x j) =
        fun x ↦ (forestWalk x (j + 1) - forestWalk x j + 1).toNat := by
      funext x
      rw [forestWalk_succ]
      omega
    rw [he]
    exact (measurable_of_countable Int.toNat).comp
      (((adapted_forestWalk (j + 1)).sub
        (adapted_forestWalk.measurable_le (Nat.le_succ j))).add_const 1)

/-- At time `n` the walk reveals exactly the offspring numbers at indices below `n`. -/
@[simp]
theorem forestWalkFiltration_apply (n : ℕ) :
    forestWalkFiltration n = drawFiltration (fun i (x : ℕ → ℕ) ↦ x i) measurable_pi_apply n := by
  rw [forestWalkFiltration_eq_drawFiltration]

/-- Height at each vertex is measurable with respect to the walk history at that vertex. -/
theorem adapted_forestHeight : Adapted forestWalkFiltration (fun n x ↦ forestHeight x n) := by
  intro n
  rw [forestWalkFiltration_apply, drawFiltration_apply]
  exact (dependsOn_forestHeight n).measurable_cylinderEvents (finite_Iio n)

@[fun_prop]
theorem measurable_forestHeight : Measurable forestHeight :=
  measurable_pi_iff.mpr fun n ↦ adapted_forestHeight.measurable (i := n)

/-- The restarted height at time `t` after a cut at `i` is known from the walk history at
time `i + t`. -/
theorem measurable_restartedForestHeight (i t : ℕ) :
    Measurable[forestWalkFiltration (i + t)] fun x ↦ restartedForestHeight x i t := by
  rw [forestWalkFiltration_apply, drawFiltration_apply]
  exact (dependsOn_restartedForestHeight i t).measurable_cylinderEvents (finite_Iio _)

end TauCeti

namespace MeasureTheory.IsStoppingTime

open TauCeti

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {τ : (ℕ → ℕ) → WithTop ℕ}

/-- **Regeneration of forest heights.** On any event of the stopped history where the
cut is finite, the height above the minimum since the cut has the original path law,
weighted by the mass of that event. This also applies to possibly infinite hitting times. -/
theorem hasLaw_restrict_restartedForestHeight (hτ : IsStoppingTime forestWalkFiltration τ)
    {A : Set (ℕ → ℕ)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    HasLaw (fun x ↦ restartedForestHeight x (τ x).untopA)
      ((Measure.infinitePi fun _ ↦ ν) (A ∩ {x | τ x ≠ ⊤}) •
        (Measure.infinitePi fun _ ↦ ν).map forestHeight)
      ((Measure.infinitePi fun _ ↦ ν).restrict (A ∩ {x | τ x ≠ ⊤})) := by
  revert hτ
  rw [forestWalkFiltration_eq_drawFiltration]
  intro hτ hA
  simp_rw [restartedForestHeight_eq]
  rw [← Measure.map_smul _ measurable_forestHeight.aemeasurable]
  exact (hasLaw_map measurable_forestHeight.aemeasurable).fun_comp
    (hτ.hasLaw_restrict_shift_drawFiltration hA)

/-- At an almost surely finite stopping time the restarted height path has the same
law as the original height path. -/
theorem hasLaw_restartedForestHeight (hτ : IsStoppingTime forestWalkFiltration τ)
    (hfin : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ ν), τ x ≠ ⊤) :
    HasLaw (fun x ↦ restartedForestHeight x (τ x).untopA)
      ((Measure.infinitePi fun _ ↦ ν).map forestHeight) (Measure.infinitePi fun _ ↦ ν) := by
  rw [forestWalkFiltration_eq_drawFiltration] at hτ
  simp_rw [restartedForestHeight_eq]
  exact (hasLaw_map measurable_forestHeight.aemeasurable).fun_comp
    (hτ.hasLaw_shift_drawFiltration hfin)

/-- At an almost surely finite stopping time of the walk the entire restarted height
path is independent of the stopped history. -/
theorem indep_restartedForestHeight (hτ : IsStoppingTime forestWalkFiltration τ)
    (hfin : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ ν), τ x ≠ ⊤) :
    Indep (MeasurableSpace.comap (fun x ↦ restartedForestHeight x (τ x).untopA) inferInstance)
      hτ.measurableSpace (Measure.infinitePi fun _ ↦ ν) :=
  indep_comap_of_forall_hasLaw_restrict_inter hτ.measurableSpace_le hfin fun _ hA ↦
    hτ.hasLaw_restrict_restartedForestHeight hA

end MeasureTheory.IsStoppingTime
