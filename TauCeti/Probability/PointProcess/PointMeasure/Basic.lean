/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENat
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Basic
import Mathlib.Algebra.Order.Floor.Extended
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Point measures

A point measure is an integer-valued measure finite on compact sets. Its count on a set
is the mass expressed as an extended natural, so compact windows have finite counts
even when the total count is infinite. Simplicity is a separate condition on singleton
counts. Point measures inherit their measurable structure from measure evaluation.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2018, Definition 6.6.
-/

public section

open Function MeasureTheory Set
open scoped BigOperators ENNReal

namespace TauCeti

/-- A measure finite on compact sets with integer-valued masses, allowing multiplicities. -/
@[ext]
structure PointMeasure (S : Type*) [TopologicalSpace S] [MeasurableSpace S] where
  /-- The underlying measure bundled with its finiteness on compact sets. -/
  toLocallyFinite : LocallyFiniteMeasure S
  /-- Every measurable set of finite mass has natural-number mass. -/
  isIntegerValued : toLocallyFinite.toMeasure.IsIntegerValued

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

namespace PointMeasure

instance : CoeOut (PointMeasure S) (LocallyFiniteMeasure S) := ⟨toLocallyFinite⟩

instance : CoeOut (PointMeasure S) (Measure S) := ⟨fun ξ ↦ ξ.toLocallyFinite.toMeasure⟩

instance (ξ : PointMeasure S) : IsFiniteMeasureOnCompacts (ξ : Measure S) :=
  ξ.toLocallyFinite.finiteOnCompacts

/-- A point measure is determined by its underlying measure. -/
theorem coe_injective : Function.Injective ((↑) : PointMeasure S → Measure S) :=
  fun _ _ h ↦ PointMeasure.ext (LocallyFiniteMeasure.ext h)

instance : MeasurableSpace (PointMeasure S) :=
  MeasurableSpace.comap ((↑) : PointMeasure S → Measure S) inferInstance

/-- Measurability of a family of point measures is tested on its underlying measures. -/
theorem measurable_iff {Ω : Type*} [MeasurableSpace Ω] {N : Ω → PointMeasure S} :
    Measurable N ↔ Measurable fun ω ↦ (N ω : Measure S) :=
  measurable_comap_iff

/-- Forgetting the point measure structure is measurable. -/
@[fun_prop]
theorem measurable_toMeasure : Measurable (fun ξ : PointMeasure S ↦ (ξ : Measure S)) :=
  comap_measurable _

/-- Forgetting integer-valuedness is measurable. -/
@[fun_prop]
theorem measurable_toLocallyFinite : Measurable (toLocallyFinite (S := S)) :=
  LocallyFiniteMeasure.measurable_iff.2 measurable_toMeasure

instance : Zero (PointMeasure S) :=
  ⟨⟨⟨0, inferInstance⟩, Measure.isIntegerValued_zero⟩⟩

instance : Add (PointMeasure S) :=
  ⟨fun ξ η ↦ ⟨⟨(ξ : Measure S) + (η : Measure S), by infer_instance⟩,
    ξ.isIntegerValued.add η.isIntegerValued⟩⟩

/-- The empty point measure has zero underlying measure. -/
@[simp]
theorem coe_zero : ((0 : PointMeasure S) : Measure S) = 0 := (rfl)

/-- Superposition adds the underlying measures. -/
@[simp]
theorem coe_add (ξ η : PointMeasure S) :
    ((ξ + η : PointMeasure S) : Measure S) = (ξ : Measure S) + (η : Measure S) := (rfl)

instance : AddCommMonoid (PointMeasure S) where
  zero_add ξ := coe_injective (by simp)
  add_zero ξ := coe_injective (by simp)
  add_assoc ξ η ζ := coe_injective (by simp [add_assoc])
  add_comm ξ η := coe_injective (by simp [add_comm])
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- Forgetting the point measure structure preserves zero and superposition. -/
def toMeasureAddMonoidHom : PointMeasure S →+ Measure S where
  toFun := (↑)
  map_zero' := coe_zero
  map_add' := coe_add

/-- The additive forgetful map evaluates to the underlying measure. -/
@[simp]
theorem toMeasureAddMonoidHom_apply (ξ : PointMeasure S) :
    toMeasureAddMonoidHom ξ = (ξ : Measure S) := (rfl)

/-- Repeated superposition multiplies the underlying measure by the same multiplicity. -/
@[simp]
theorem coe_nsmul (n : ℕ) (ξ : PointMeasure S) :
    ((n • ξ : PointMeasure S) : Measure S) = n • (ξ : Measure S) :=
  map_nsmul toMeasureAddMonoidHom n ξ

/-- The underlying measure of a finite superposition is the sum of the underlying measures. -/
@[simp]
theorem coe_finsetSum {ι : Type*} (s : Finset ι) (ξ : ι → PointMeasure S) :
    ((∑ i ∈ s, ξ i : PointMeasure S) : Measure S) = ∑ i ∈ s, (ξ i : Measure S) :=
  map_sum toMeasureAddMonoidHom ξ s

/-- A single occurrence at a point. -/
noncomputable def dirac (x : S) : PointMeasure S :=
  ⟨⟨Measure.dirac x, inferInstance⟩, Measure.isIntegerValued_dirac x⟩

/-- The measure of a single occurrence is a Dirac measure. -/
@[simp]
theorem coe_dirac (x : S) : (dirac x : Measure S) = Measure.dirac x := (rfl)

/-- Sending a location to its one-point configuration is measurable. -/
@[fun_prop]
theorem measurable_dirac : Measurable (dirac (S := S)) :=
  measurable_iff.2 (by simpa only [coe_dirac] using Measure.measurable_dirac)

/-- The extended natural number of occurrences in a set. -/
noncomputable def count (ξ : PointMeasure S) (A : Set S) : ℕ∞ :=
  ENat.floor ((ξ : Measure S) A)

/-- A count cast to extended nonnegative reals equals the underlying mass. -/
@[simp]
theorem coe_count (ξ : PointMeasure S) (A : Set S) :
    (ξ.count A : ℝ≥0∞) = (ξ : Measure S) A := by
  let μ : Measure S := ξ
  have hmass : μ (toMeasurable μ A) = μ A := measure_toMeasurable A
  rcases Measure.isIntegerValued_iff.1 ξ.isIntegerValued _
      (measurableSet_toMeasurable μ A) with ⟨n, hn⟩ | hinf
  · have hA : (ξ : Measure S) A = n := hmass.symm.trans hn
    simp [count, hA, ← ENat.toENNReal_coe]
  · have hA : (ξ : Measure S) A = ∞ := hmass.symm.trans hinf
    simp [count, hA]

/-- A set has a given count exactly when its mass is the cast of that count. -/
theorem count_eq_iff {ξ : PointMeasure S} {A : Set S} {n : ℕ∞} :
    ξ.count A = n ↔ (ξ : Measure S) A = (n : ℝ≥0∞) := by
  rw [← ξ.coe_count, ENat.toENNReal_inj]

/-- Point measures agreeing on the counts of all measurable sets are equal. -/
theorem ext_count {ξ η : PointMeasure S}
    (h : ∀ A : Set S, MeasurableSet A → ξ.count A = η.count A) : ξ = η :=
  coe_injective <| Measure.ext fun A hA ↦ by rw [← ξ.coe_count, ← η.coe_count, h A hA]

/-- The empty point measure counts zero occurrences in every set. -/
@[simp]
theorem count_zero (A : Set S) : (0 : PointMeasure S).count A = 0 :=
  ENat.toENNReal_inj.1 (by simp)

/-- The count on the empty set is zero. -/
@[simp]
theorem count_empty (ξ : PointMeasure S) : ξ.count ∅ = 0 :=
  ENat.toENNReal_inj.1 (by simp)

/-- Superposition adds counts, including when a summand has infinite count. -/
@[simp]
theorem count_add (ξ η : PointMeasure S) (A : Set S) :
    (ξ + η).count A = ξ.count A + η.count A :=
  ENat.toENNReal_inj.1 (by simp [ENat.toENNReal_add])

/-- Repeated superposition multiplies the count by the same multiplicity. -/
@[simp]
theorem count_nsmul (n : ℕ) (ξ : PointMeasure S) (A : Set S) :
    (n • ξ).count A = n * ξ.count A :=
  ENat.toENNReal_inj.1 (by simp [ENat.toENNReal_mul, ← Nat.cast_smul_eq_nsmul ℝ≥0∞])

/-- A finite superposition counts the sum of the occurrences in its summands. -/
@[simp]
theorem count_finsetSum {ι : Type*} (s : Finset ι) (ξ : ι → PointMeasure S) (A : Set S) :
    (∑ i ∈ s, ξ i).count A = ∑ i ∈ s, (ξ i).count A := by
  apply ENat.toENNReal_inj.1
  simpa only [coe_count, coe_finsetSum, sum_apply, ENat.toENNRealRingHom_apply] using
    (map_sum ENat.toENNRealRingHom (fun i ↦ (ξ i).count A) s).symm

/-- The count on a disjoint union is additive when the second set is measurable. -/
theorem count_union (ξ : PointMeasure S) {A B : Set S} (hAB : Disjoint A B) (hB : MeasurableSet B) :
    ξ.count (A ∪ B) = ξ.count A + ξ.count B := by
  apply ENat.toENNReal_inj.1
  simpa only [coe_count, ENat.toENNReal_add] using measure_union (μ := (ξ : Measure S)) hAB hB

/-- The count on a countable union of pairwise disjoint measurable sets is the sum of the counts. -/
theorem count_iUnion (ξ : PointMeasure S) {ι : Type*} [Countable ι] {A : ι → Set S}
    (hdisj : Pairwise (Disjoint on A)) (hA : ∀ i, MeasurableSet (A i)) :
    ξ.count (⋃ i, A i) = ∑' i, ξ.count (A i) := by
  apply ENat.toENNReal_inj.1
  simp only [coe_count, measure_iUnion hdisj hA, tsum_eq_iSup_sum, ENat.toENNReal_iSup]
  congr with s
  simpa only [ENat.toENNRealRingHom_apply, coe_count] using
    (map_sum ENat.toENNRealRingHom (fun i ↦ ξ.count (A i)) s).symm

/-- Counts are monotone under inclusion of sets. -/
theorem count_mono (ξ : PointMeasure S) {A B : Set S} (hAB : A ⊆ B) :
    ξ.count A ≤ ξ.count B :=
  ENat.toENNReal_le.1 (by simpa only [coe_count] using measure_mono (μ := (ξ : Measure S)) hAB)

/-- The count of a one-point configuration on a measurable set. -/
@[simp]
theorem count_dirac (x : S) {A : Set S} (hA : MeasurableSet A) :
    (dirac x).count A = A.indicator 1 x := by
  classical
  by_cases hx : x ∈ A <;>
    simp [hx, count_eq_iff, Measure.dirac_apply' _ hA]

/-- The count of a relatively compact set is finite. -/
theorem count_lt_top (ξ : PointMeasure S) {A : Set S} (hA : IsCompact (closure A)) :
    ξ.count A < ⊤ := by
  rw [← ENat.toENNReal_lt_top, coe_count]
  exact (measure_mono subset_closure).trans_lt hA.measure_lt_top

/-- Counting occurrences in a measurable set is a measurable operation. -/
@[fun_prop]
theorem measurable_count {A : Set S} (hA : MeasurableSet A) :
    Measurable (fun ξ : PointMeasure S ↦ ξ.count A) := by
  refine ENat.measurable_iff.2 fun n ↦ ?_
  have hmass := (Measure.measurable_coe hA).comp measurable_toMeasure
  convert hmass (measurableSet_singleton (n : ℝ≥0∞)) using 1
  ext ξ
  simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, count_eq_iff,
    ENat.toENNReal_coe]

/-- A family of point measures is measurable exactly when its counts on measurable sets are. -/
theorem measurable_iff_count {Ω : Type*} [MeasurableSpace Ω] {N : Ω → PointMeasure S} :
    Measurable N ↔ ∀ A : Set S, MeasurableSet A → Measurable fun ω ↦ (N ω).count A := by
  refine ⟨fun h _ hA ↦ (measurable_count hA).comp h, fun h ↦ measurable_iff.2 ?_⟩
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hcoe : Measurable (fun ω ↦ ((N ω).count A : ℝ≥0∞)) :=
    (Measurable.of_discrete (f := ENat.toENNReal)).comp (h A hA)
  simpa only [coe_count] using hcoe

/-- A point measure is simple if every location has at most one occurrence. -/
def IsSimple (ξ : PointMeasure S) : Prop :=
  ∀ x : S, ξ.count {x} ≤ 1

/-- Simplicity is equivalent to each singleton count being at most one. -/
theorem isSimple_iff_count_singleton_le_one {ξ : PointMeasure S} :
    ξ.IsSimple ↔ ∀ x : S, ξ.count {x} ≤ 1 := (Iff.rfl)

/-- Simplicity is equivalent to each singleton having mass at most one. -/
theorem isSimple_iff {ξ : PointMeasure S} :
    ξ.IsSimple ↔ ∀ x : S, (ξ : Measure S) {x} ≤ 1 := by
  simp only [isSimple_iff_count_singleton_le_one, ← ξ.coe_count,
    ← ENat.toENNReal_one, ENat.toENNReal_le]

/-- The empty point measure is simple. -/
@[simp]
theorem isSimple_zero : (0 : PointMeasure S).IsSimple :=
  isSimple_iff_count_singleton_le_one.2 (by simp)

/-- A point measure with one occurrence at a single location is simple. -/
@[simp]
theorem isSimple_dirac (x : S) : (dirac x).IsSimple := by
  rw [isSimple_iff, coe_dirac]
  exact fun _ ↦ (measure_mono (subset_univ _)).trans (by simp)

end PointMeasure

end TauCeti
