/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Restriction of point measures

Restricting a point measure to a set gives a point measure on the same ambient space. On a
measurable set, restriction deletes the points outside the set and retains the multiplicities
of the remaining points. This operation is measurable for a fixed measurable window, so it acts
on point processes and their laws. Counts and factorial count moments of the restricted process
are the corresponding counts and moments on windows intersected with the restriction set.

## References

* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2018, (4.4).
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti.PointMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- The restriction of a point measure to a set, as a point measure on the ambient space. -/
def restrict (ξ : PointMeasure S) (A : Set S) : PointMeasure S :=
  mk ((ξ : Measure S).restrict A) ξ.isIntegerValued.restrict

/-- The underlying measure of a restricted point measure is the restricted underlying measure. -/
@[simp, norm_cast]
theorem toMeasure_restrict (ξ : PointMeasure S) (A : Set S) :
    (ξ.restrict A : Measure S) = (ξ : Measure S).restrict A :=
  toMeasure_mk _ _

/-- Restriction to a fixed measurable set is a measurable operation on point measures. -/
@[fun_prop]
theorem measurable_restrict {A : Set S} (hA : MeasurableSet A) :
    Measurable (fun ξ : PointMeasure S ↦ ξ.restrict A) :=
  measurable_iff.2 <| by
    simpa only [toMeasure_restrict, Function.comp_def] using
      (Measure.measurable_restrict hA).comp measurable_toMeasure

/-- Counting on a measurable set after restriction amounts to counting on its intersection
with the restriction set. -/
theorem count_restrict (ξ : PointMeasure S) (A : Set S) {B : Set S} (hB : MeasurableSet B) :
    (ξ.restrict A).count B = ξ.count (B ∩ A) := by
  simp only [count_def, toMeasure_restrict, Measure.restrict_apply hB]

/-- The total count of a restricted point measure is the count in the restriction set. -/
@[simp]
theorem count_restrict_univ (ξ : PointMeasure S) (A : Set S) :
    (ξ.restrict A).count univ = ξ.count A := by
  rw [count_restrict ξ A MeasurableSet.univ, univ_inter]

/-- Factorial count moments after restriction are computed by intersecting each window with
the restriction set. -/
theorem factorialCountMoment_restrict (ξ : PointMeasure S) (A : Set S)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {B : κ → Set S} (hB : ∀ j, MeasurableSet (B j)) (c : ι → κ) :
    (ξ.restrict A).factorialCountMoment B c =
      ξ.factorialCountMoment (fun j ↦ B j ∩ A) c := by
  simp only [factorialCountMoment_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [count_restrict ξ A (hB j)]

/-- Restricting to the whole space preserves the point measure. -/
@[simp]
theorem restrict_univ (ξ : PointMeasure S) : ξ.restrict univ = ξ :=
  ext (by simp)

/-- Restricting to the empty set deletes all points. -/
@[simp]
theorem restrict_empty (ξ : PointMeasure S) : ξ.restrict ∅ = 0 :=
  ext (by simp)

/-- A restriction of the empty configuration is empty. -/
@[simp]
theorem restrict_zero (A : Set S) : (0 : PointMeasure S).restrict A = 0 :=
  ext (by simp)

/-- Restriction commutes with superposition of point measures. -/
@[simp]
theorem restrict_add (ξ η : PointMeasure S) (A : Set S) :
    (ξ + η).restrict A = ξ.restrict A + η.restrict A :=
  ext (by simp [Measure.restrict_add])

/-- Successive restrictions are restriction to the intersection when the second set is
measurable. -/
theorem restrict_restrict (ξ : PointMeasure S) (A : Set S) {B : Set S} (hB : MeasurableSet B) :
    (ξ.restrict A).restrict B = ξ.restrict (B ∩ A) :=
  ext (by simp [Measure.restrict_restrict hB])

/-- Restricting first to a larger set and then to a smaller set gives the restriction to the
smaller set. -/
theorem restrict_restrict_of_subset (ξ : PointMeasure S) {A B : Set S} (hBA : B ⊆ A) :
    (ξ.restrict A).restrict B = ξ.restrict B :=
  ext (by simp [Measure.restrict_restrict_of_subset hBA])

/-- Restricting a one-point configuration to a measurable set retains it exactly when the point
lies in the set. -/
theorem restrict_dirac (x : S) {A : Set S} (hA : MeasurableSet A) [Decidable (x ∈ A)] :
    (PointMeasure.dirac x).restrict A = if x ∈ A then PointMeasure.dirac x else 0 := by
  apply ext
  rw [toMeasure_restrict, toMeasure_dirac, MeasureTheory.restrict_dirac' hA]
  split <;> simp

end TauCeti.PointMeasure
