/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic

/-!
# Finite configurations as point measures

A finite configuration `x : Finset S` is the point measure `∑_{ξ ∈ x} δ_ξ`,
`TauCeti.PointMeasure.ofFinset x`. Conversely, the finite set of atoms of a point measure is
`TauCeti.PointMeasure.toFinset ξ`, the local configuration
`MeasureTheory.Measure.localConfig ξ univ`, which is `∅` when there are infinitely many atoms.
These are the conversions between the finite configurations of the finite-volume Gibbs theory and
the point measures of the general theory of point processes.

For measurable singletons, the atoms of `ofFinset x` in a window `Δ` are the points of `x` in
`Δ`. Conversely, on a standard Borel space, a simple point measure of finite total mass is the
point measure of its atoms, by the atomic decomposition of integer-valued measures. Both
hypotheses are needed: `n • δ_a` has the single atom `a`
(`TauCeti.PointMeasure.toFinset_nsmul_dirac`), and a point measure with infinitely many atoms has
`toFinset = ∅` (`TauCeti.PointMeasure.toFinset_eq_empty_of_infinite`).

## Main definitions

* `TauCeti.PointMeasure.ofFinset`: the point measure of a finite configuration.
* `TauCeti.PointMeasure.toFinset`: the finite set of atoms of a point measure.

## Main statements

* `TauCeti.PointMeasure.ofFinset_apply`: `(ofFinset x) A` is the number of points of `x` in a
  measurable set `A`.
* `TauCeti.PointMeasure.isSimple_ofFinset`: for measurable singletons, the point measure of a
  configuration is simple.
* `TauCeti.PointMeasure.localConfig_ofFinset`, `TauCeti.PointMeasure.toFinset_ofFinset`: for
  measurable singletons, the atoms of `ofFinset x` in `Δ` are the points of `x` in `Δ`.
* `TauCeti.PointMeasure.ofFinset_toFinset`: a simple point measure of finite total mass on a
  standard Borel space is the point measure of its atoms.
* `TauCeti.PointMeasure.isSimple_iff_count_univ_eq_card`: a point measure of finite total mass on
  a standard Borel space is simple exactly when its total count is the number of its atoms.

## References

* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University
  Press, 2018, Chapter 6 (simple point processes and the atoms of point measures).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.PointMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-! ### The point measure of a finite configuration -/

/-- The point measure `∑_{ξ ∈ x} δ_ξ` of a finite configuration `x`. -/
def ofFinset (x : Finset S) : PointMeasure S :=
  ∑ ξ ∈ x, PointMeasure.dirac ξ

/-- The underlying measure of `ofFinset x` is the sum of the Dirac measures at the points
of `x`. -/
@[simp]
theorem toMeasure_ofFinset (x : Finset S) :
    (ofFinset x : Measure S) = ∑ ξ ∈ x, Measure.dirac ξ := by
  simp [ofFinset]

@[simp]
theorem ofFinset_empty : ofFinset (∅ : Finset S) = 0 := by
  simp [ofFinset]

@[simp]
theorem ofFinset_singleton (a : S) : ofFinset {a} = PointMeasure.dirac a := by
  simp [ofFinset]

/-- Adding a new point to a configuration superposes its Dirac measure. -/
theorem ofFinset_insert [DecidableEq S] {a : S} {x : Finset S} (ha : a ∉ x) :
    ofFinset (insert a x) = PointMeasure.dirac a + ofFinset x := by
  simp [ofFinset, Finset.sum_insert ha]

/-- The point measure of a disjoint union is the superposition. -/
theorem ofFinset_union [DecidableEq S] {x y : Finset S} (h : Disjoint x y) :
    ofFinset (x ∪ y) = ofFinset x + ofFinset y := by
  simp [ofFinset, Finset.sum_union h]

/-- The mass of `ofFinset x` in a measurable set is the number of points of `x` in it. -/
theorem ofFinset_apply (x : Finset S) {A : Set S} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] : (ofFinset x : Measure S) A = (x.filter (· ∈ A)).card := by
  rw [toMeasure_ofFinset, _root_.sum_apply]
  simp [Measure.dirac_apply' _ hA, indicator_apply, Finset.sum_boole]

/-- The count of `ofFinset x` in a measurable set is the number of points of `x` in it. -/
theorem count_ofFinset (x : Finset S) {A : Set S} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] : (ofFinset x).count A = (x.filter (· ∈ A)).card := by
  rw [count_eq_iff, ofFinset_apply x hA, ENat.toENNReal_coe]

/-- The total count of `ofFinset x` is the number of points of `x`. -/
@[simp]
theorem count_univ_ofFinset (x : Finset S) : (ofFinset x).count univ = x.card := by
  classical
  simp [count_ofFinset x MeasurableSet.univ]

/-- For measurable singletons, the mass of `ofFinset x` at a point is `1` on `x` and `0` off it. -/
theorem ofFinset_apply_singleton [MeasurableSingletonClass S] (x : Finset S) (a : S)
    [Decidable (a ∈ x)] :
    (ofFinset x : Measure S) {a} = if a ∈ x then 1 else 0 := by
  classical
  rw [ofFinset_apply x (measurableSet_singleton a)]
  split_ifs with ha
  · rw [Finset.card_eq_one.2 ⟨a, by ext b; simp only [Finset.mem_filter, mem_singleton_iff,
      Finset.mem_singleton, and_iff_right_iff_imp]; rintro rfl; exact ha⟩, Nat.cast_one]
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun b hb hba ↦
      ha (by simp_all)), Nat.cast_zero]

/-- For measurable singletons, the point measure of a finite configuration is simple. -/
theorem isSimple_ofFinset [MeasurableSingletonClass S] (x : Finset S) :
    (ofFinset x).IsSimple := isSimple_def.2 fun a ↦ by
  classical
  rw [ofFinset_apply_singleton]
  split_ifs <;> simp

/-! ### The finite set of atoms of a point measure -/

/-- The finite set of atoms of a point measure, the points of positive mass; it is `∅` when
there are infinitely many atoms. It is the local configuration of `ξ` in the whole space. -/
def toFinset (ξ : PointMeasure S) : Finset S :=
  (ξ : Measure S).localConfig univ

/-- `toFinset ξ` is the local configuration of `ξ` in the whole space. -/
theorem toFinset_def (ξ : PointMeasure S) : ξ.toFinset = (ξ : Measure S).localConfig univ :=
  (rfl)

/-- With finitely many atoms, `toFinset ξ` consists of the points of positive mass. -/
theorem mem_toFinset {ξ : PointMeasure S} (h : (ξ : Measure S).positiveSingletons.Finite)
    {a : S} : a ∈ ξ.toFinset ↔ (ξ : Measure S) {a} ≠ 0 := by
  rw [toFinset_def, Measure.mem_localConfig (by rwa [univ_inter])]
  simp

/-- With finitely many atoms, `toFinset ξ` is the set of atoms. -/
theorem coe_toFinset {ξ : PointMeasure S} (h : (ξ : Measure S).positiveSingletons.Finite) :
    (ξ.toFinset : Set S) = (ξ : Measure S).positiveSingletons := by
  ext a
  simp [mem_toFinset h]

/-- With infinitely many atoms, `toFinset ξ` is empty. -/
theorem toFinset_eq_empty_of_infinite {ξ : PointMeasure S}
    (h : (ξ : Measure S).positiveSingletons.Infinite) : ξ.toFinset = ∅ :=
  Measure.localConfig_eq_empty_of_infinite (by rwa [univ_inter])

/-- For measurable singletons, the local configuration of the point measure of a finite
configuration in a window is the set of its points in the window. -/
theorem localConfig_ofFinset [MeasurableSingletonClass S] (x : Finset S) (Δ : Set S)
    [DecidablePred (· ∈ Δ)] : (ofFinset x : Measure S).localConfig Δ = x.filter (· ∈ Δ) := by
  classical
  have hfin : (ofFinset x : Measure S) Δ ≠ ∞ :=
    ne_top_of_le_ne_top (by simp)
      (measure_mono (subset_univ Δ))
  ext a
  rw [(ofFinset x).isIntegerValued.mem_localConfig hfin, ofFinset_apply_singleton,
    Finset.mem_filter]
  split_ifs with ha <;> simp [ha, and_comm]

/-- For measurable singletons, the atoms of the point measure of a finite configuration are its
points. -/
@[simp]
theorem toFinset_ofFinset [MeasurableSingletonClass S] (x : Finset S) :
    (ofFinset x).toFinset = x := by
  classical
  rw [toFinset_def, localConfig_ofFinset]
  simp

/-- On a standard Borel space, a simple point measure of finite total mass is the point measure
of its atoms. -/
@[simp]
theorem ofFinset_toFinset [StandardBorelSpace S] {ξ : PointMeasure S}
    (hξ : (ξ : Measure S) univ ≠ ∞) (hs : ξ.IsSimple) : ofFinset ξ.toFinset = ξ := by
  classical
  have : IsFiniteMeasure (ξ : Measure S) := ⟨hξ.lt_top⟩
  have hfin : (ξ : Measure S).positiveSingletons.Finite := by
    simpa using ξ.isIntegerValued.finite_inter_positiveSingletons hξ
  refine ext ?_
  conv_rhs => rw [ξ.isIntegerValued.eq_sum_smul_dirac]
  ext A hA
  have hone (a : (ξ : Measure S).positiveSingletons) : (ξ : Measure S) {(a : S)} = 1 :=
    le_antisymm (isSimple_def.1 hs a)
      (ξ.isIntegerValued.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).1 a.property))
  rw [Measure.sum_apply _ hA, toMeasure_ofFinset, _root_.sum_apply]
  simp only [hone, one_smul]
  rw [← coe_toFinset hfin]
  exact (Finset.tsum_subtype' ξ.toFinset fun a ↦ Measure.dirac a A).symm

/-- On a standard Borel space, a point measure of finite total mass is simple exactly when its
total count is the number of its atoms. -/
theorem isSimple_iff_count_univ_eq_card [StandardBorelSpace S] {ξ : PointMeasure S}
    (hξ : (ξ : Measure S) univ ≠ ∞) : ξ.IsSimple ↔ ξ.count univ = ξ.toFinset.card := by
  classical
  refine ⟨fun hs ↦ ?_, fun h ↦ isSimple_def.2 fun a ↦ ?_⟩
  · conv_lhs => rw [← ofFinset_toFinset hξ hs]
    exact count_univ_ofFinset _
  by_cases ha : (ξ : Measure S) {a} = 0
  · simp [ha]
  have hfin : (ξ : Measure S).positiveSingletons.Finite := by
    simpa using ξ.isIntegerValued.finite_inter_positiveSingletons hξ
  have hmem : a ∈ ξ.toFinset := (mem_toFinset hfin).2 ha
  -- Every atom has mass at least one, and the masses of the atoms add up to at most their number.
  have hone : ((ξ.toFinset.erase a).card : ℝ≥0∞) ≤
      ∑ b ∈ ξ.toFinset.erase a, (ξ : Measure S) {b} := by
    simpa using Finset.card_nsmul_le_sum (ξ.toFinset.erase a) (fun b ↦ (ξ : Measure S) {b}) 1
      fun b hb ↦ ξ.isIntegerValued.one_le_apply
        ((mem_toFinset hfin).1 (Finset.mem_of_mem_erase hb))
  have hle : ∑ b ∈ ξ.toFinset, (ξ : Measure S) {b} ≤ ξ.toFinset.card := by
    rw [sum_measure_singleton, ← ENat.toENNReal_coe, ← h, coe_count]
    exact measure_mono (subset_univ _)
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.card_erase_add_one hmem, Nat.cast_add,
    Nat.cast_one, add_comm _ (1 : ℝ≥0∞)] at hle
  exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top _)).1
    ((add_le_add_right hone _).trans hle)

/-! ### Negative controls -/

/-- For measurable singletons, a point of multiplicity `n ≠ 0` is a single atom. For `n ≥ 2` the
point measure of the atoms of `n • δ_a` is `δ_a`, so the simplicity hypothesis of
`TauCeti.PointMeasure.ofFinset_toFinset` cannot be dropped. -/
theorem toFinset_nsmul_dirac [MeasurableSingletonClass S] {n : ℕ} (hn : n ≠ 0) (a : S) :
    (n • PointMeasure.dirac a).toFinset = {a} := by
  rw [toFinset_def, toMeasure_nsmul, toMeasure_dirac, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    Measure.localConfig_smul (by exact_mod_cast hn), Measure.localConfig_dirac]
  simp

end TauCeti.PointMeasure
