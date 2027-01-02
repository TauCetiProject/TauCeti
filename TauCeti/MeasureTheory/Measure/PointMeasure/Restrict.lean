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

The restriction `ξ.restrict A` of a point measure `ξ` to a set `A` is the point measure of the
points of `ξ` in `A`: its underlying measure is `(ξ : Measure S).restrict A`, which is again
finite on compact sets and integer-valued. No measurability of `A` is needed to define it; on a
measurable set `B` its count is the count of `ξ` on `B ∩ A`.

## Main definitions

* `TauCeti.PointMeasure.restrict`: the restriction of a point measure to a set.

## Main statements

* `TauCeti.PointMeasure.count_restrict`: the count of `ξ.restrict A` on a measurable set `B` is
  the count of `ξ` on `B ∩ A`.
* `TauCeti.PointMeasure.factorialCountMoment_restrict`: the factorial count moments of
  `ξ.restrict A` on measurable windows `B j` are those of `ξ` on the windows `B j ∩ A`.
* `TauCeti.PointMeasure.restrict_dirac`: the restriction of `δ_x` to a measurable set `A` is
  `δ_x` if `x ∈ A` and `0` otherwise.
* `TauCeti.PointMeasure.IsSimple.restrict`: the restriction of a simple point measure is simple.
* `TauCeti.PointMeasure.measurable_restrict`: restriction to a measurable set is measurable.
* `TauCeti.PointMeasure.measurable_restrict_compl_of_monotone`: the restriction of a random point
  measure to the complement of a member of a measurable exhaustion is measurable for any σ-algebra
  that makes its restrictions to the later shells measurable.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.PointMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- The restriction of a point measure to a set: the point measure of its points in the set. -/
def restrict (ξ : PointMeasure S) (A : Set S) : PointMeasure S :=
  mk ((ξ : Measure S).restrict A) ξ.isIntegerValued.restrict

/-- The underlying measure of the restriction is the restriction of the underlying measure. -/
@[simp, norm_cast]
theorem toMeasure_restrict (ξ : PointMeasure S) (A : Set S) :
    (ξ.restrict A : Measure S) = (ξ : Measure S).restrict A :=
  toMeasure_mk _ _

/-- The count of the restriction of `ξ` to `A` on a measurable set `B` is the count of `ξ` on
`B ∩ A`. -/
@[simp]
theorem count_restrict (ξ : PointMeasure S) (A : Set S) {B : Set S} (hB : MeasurableSet B) :
    (ξ.restrict A).count B = ξ.count (B ∩ A) := by
  rw [count_def, count_def, toMeasure_restrict, Measure.restrict_apply hB]

/-- The count of the restriction of `ξ` to a measurable set `A` on any set `B` is the count of
`ξ` on `B ∩ A`. -/
theorem count_restrict' (ξ : PointMeasure S) {A : Set S} (hA : MeasurableSet A) (B : Set S) :
    (ξ.restrict A).count B = ξ.count (B ∩ A) := by
  rw [count_def, count_def, toMeasure_restrict, Measure.restrict_apply' hA]

/-- The restriction of `ξ` to `A` has the same count on `A` as `ξ`. -/
@[simp]
theorem count_restrict_self (ξ : PointMeasure S) (A : Set S) :
    (ξ.restrict A).count A = ξ.count A := by
  rw [count_def, count_def, toMeasure_restrict, Measure.restrict_apply_self]

/-- The factorial count moments of the restriction of `ξ` to `A` on measurable windows `B j` are
those of `ξ` on the windows `B j ∩ A`. -/
@[simp]
theorem factorialCountMoment_restrict {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ξ : PointMeasure S) (A : Set S) {B : κ → Set S} (hB : ∀ j, MeasurableSet (B j))
    (c : ι → κ) :
    (ξ.restrict A).factorialCountMoment B c = ξ.factorialCountMoment (fun j ↦ B j ∩ A) c := by
  simp only [factorialCountMoment_def, count_restrict _ _ (hB _)]

/-- Restriction to the whole space does nothing. -/
@[simp]
theorem restrict_univ (ξ : PointMeasure S) : ξ.restrict univ = ξ :=
  ext (by simp)

/-- Restriction to the empty set gives the zero point measure. -/
@[simp]
theorem restrict_empty (ξ : PointMeasure S) : ξ.restrict ∅ = 0 :=
  ext (by simp)

/-- The restriction of the zero point measure is zero. -/
@[simp]
theorem restrict_zero (A : Set S) : (0 : PointMeasure S).restrict A = 0 :=
  ext (by simp)

/-- Restriction commutes with superposition. -/
@[simp]
theorem restrict_add (ξ η : PointMeasure S) (A : Set S) :
    (ξ + η).restrict A = ξ.restrict A + η.restrict A :=
  ext (by simp)

/-- Restriction commutes with natural-number scalar multiplication. -/
@[simp]
theorem restrict_nsmul (n : ℕ) (ξ : PointMeasure S) (A : Set S) :
    (n • ξ).restrict A = n • ξ.restrict A :=
  ext (by simp)

/-- Restriction commutes with finite superposition. -/
@[simp]
theorem restrict_finsetSum {ι : Type*} (s : Finset ι) (ξ : ι → PointMeasure S) (A : Set S) :
    (∑ i ∈ s, ξ i).restrict A = ∑ i ∈ s, (ξ i).restrict A := by
  ext1
  simp only [toMeasure_restrict, toMeasure_finsetSum]
  exact map_sum (Measure.restrictₗ A) (fun i ↦ (ξ i : Measure S)) s

/-- Restricting twice, the second time to a measurable set, restricts to the intersection. -/
@[simp]
theorem restrict_restrict (ξ : PointMeasure S) {A : Set S} (hA : MeasurableSet A) (B : Set S) :
    (ξ.restrict B).restrict A = ξ.restrict (A ∩ B) :=
  ext (by simp [Measure.restrict_restrict hA])

/-- The restriction of `δ_x` to a measurable set `A` is `δ_x` if `x ∈ A` and `0` otherwise. -/
theorem restrict_dirac (x : S) {A : Set S} (hA : MeasurableSet A) [Decidable (x ∈ A)] :
    (PointMeasure.dirac x).restrict A = if x ∈ A then PointMeasure.dirac x else 0 := by
  ext1
  rw [toMeasure_restrict, toMeasure_dirac, restrict_dirac' hA]
  split_ifs <;> simp

/-- The restriction of a simple point measure is simple. -/
theorem IsSimple.restrict {ξ : PointMeasure S} (h : ξ.IsSimple) (A : Set S) :
    (ξ.restrict A).IsSimple :=
  isSimple_def.2 fun x ↦ by
    simpa only [toMeasure_restrict] using
      (Measure.restrict_apply_le A {x}).trans (isSimple_def.1 h x)

/-- A point measure is simple iff its restrictions to all members of a cover are simple. -/
theorem isSimple_iff_forall_restrict {ι : Sort*} {K : ι → Set S} (hK : ⋃ i, K i = univ)
    {ξ : PointMeasure S} : ξ.IsSimple ↔ ∀ i, (ξ.restrict (K i)).IsSimple := by
  refine ⟨fun h i ↦ h.restrict _, fun h ↦ isSimple_def.2 fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hK ▸ mem_univ x)
  have hx := isSimple_def.1 (h i) x
  rwa [toMeasure_restrict, Measure.restrict_eq_self _ (singleton_subset_iff.2 hi)] at hx

/-- Restriction to a measurable set is a measurable operation on point measures. -/
@[fun_prop]
theorem measurable_restrict {A : Set S} (hA : MeasurableSet A) :
    Measurable fun ξ : PointMeasure S ↦ ξ.restrict A :=
  measurable_iff_count.2 fun B hB ↦ by
    simpa only [count_restrict _ _ hB] using measurable_count (hB.inter hA)

/-- The part of a random point measure outside the `n`-th set of an increasing sequence `K` of
measurable sets that cover the space is measurable for any σ-algebra that makes its restrictions
to the shells `disjointed K i`, `n < i`, measurable. The random point measure itself need not be
measurable. -/
theorem measurable_restrict_compl_of_monotone {Ω : Type*} {_ : MeasurableSpace Ω}
    {N : Ω → PointMeasure S} {K : ℕ → Set S} (hmono : Monotone K) (hK : ∀ i, MeasurableSet (K i))
    (hcover : ⋃ i, K i = univ) (n : ℕ)
    (hN : ∀ i, n < i → Measurable fun ω ↦ (N ω : Measure S).restrict (disjointed K i)) :
    Measurable fun ω ↦ (N ω).restrict (K n)ᶜ := by
  refine measurable_iff.2 ?_
  simp only [toMeasure_restrict]
  refine TauCeti.MeasureTheory.measurable_restrict_of_subset_iUnion (ι := {i // n < i})
    (fun i ↦ .disjointed hK i) (hK n).compl (fun x hx ↦ ?_) fun i ↦ hN i i.property
  obtain ⟨i, hi⟩ : ∃ i, x ∈ disjointed K i := by
    rw [← mem_iUnion, iUnion_disjointed, hcover]
    exact mem_univ x
  -- The shells up to the `n`-th lie in the `n`-th set.
  exact mem_iUnion.2 ⟨⟨i, not_le.1 fun hin ↦ hx (hmono hin (disjointed_subset _ i hi))⟩, hi⟩

end TauCeti.PointMeasure
