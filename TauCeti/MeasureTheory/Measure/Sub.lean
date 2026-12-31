/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Removing one occurrence from a measure

Subtracting a Dirac measure removes one unit of mass at its location, leaving the measure
unchanged elsewhere. The formulas here apply even if the location is absent or has infinite
mass. In particular, subtraction is not restriction to the complement of the location: a
multiple point retains all but one occurrence.

These identities provide the measure-level erasure operation used in recursive enumeration
of occurrences and in reduced Palm distributions. The operation is Mathlib's measure
subtraction, not a separate definition.

Subtracting a σ-finite summand recovers the other summand
(`MeasureTheory.Measure.add_sub_cancel_of_sigmaFinite`), which extends Mathlib's
`MeasureTheory.Measure.add_sub_cancel` for a finite one. In the other direction,
`MeasureTheory.Measure.sub_add_cancel_of_le_measure` shows that subtracting a dominated
measure and adding it back recovers the original measure without any finiteness assumption.

For measurable families, dominated subtraction is measurable when the subtrahends are finite
on each member of a common countable measurable cover.

## References

* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, 2018, Chapters 2 and 9.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- **Cancellation.** Subtracting a σ-finite measure `ν` from `μ + ν` gives back `μ`. This fails
for general `ν`: for a point mass `μ = δ_a` and `ν = ∞ • δ_a` the difference is `0`. -/
@[simp]
theorem add_sub_cancel_of_sigmaFinite (μ ν : Measure X) [SigmaFinite ν] : μ + ν - ν = μ := by
  rw [ext_iff_of_iUnion_eq_univ (iUnion_spanningSets ν)]
  intro n
  have : IsFiniteMeasure (ν.restrict (spanningSets ν n)) :=
    isFiniteMeasure_restrict.2 (measure_spanningSets_lt_top ν n).ne
  rw [restrict_sub_eq_restrict_sub_restrict (measurableSet_spanningSets ν n), restrict_add,
    Measure.add_sub_cancel]

/-- Subtracting a dominated measure and adding it back recovers the original measure,
even when the subtracted measure has infinite mass. -/
theorem sub_add_cancel_of_le_measure {μ ν : Measure X} (h : ν ≤ μ) : μ - ν + ν = μ := by
  ext s hs
  by_cases hf : ν s = ∞
  · have hμ : μ s = ∞ := top_unique (hf ▸ h s : ∞ ≤ μ s)
    simp [hf, hμ]
  have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.2 hf
  rw [← restrict_apply_self, restrict_add, restrict_sub_eq_restrict_sub_restrict hs,
    sub_add_cancel_of_le (restrict_mono Subset.rfl h), restrict_apply_self]

/-- Adding the subtracted measure back always bounds the original measure from above. -/
theorem le_sub_add (μ ν : Measure X) : μ ≤ μ - ν + ν := by
  have h : (μ ⊔ ν) - ν ≤ μ - ν := by
    rw [sub_def (μ := μ)]
    exact le_sInf fun d hd ↦ sub_le_of_le_add (sup_le hd (Measure.le_add_left le_rfl))
  exact le_sup_left.trans ((sub_add_cancel_of_le_measure
    (show ν ≤ μ ⊔ ν from le_sup_right)).ge.trans (add_le_add_left h ν))

/-- Dominated subtraction of measurable families is measurable when the subtrahends
are finite on each member of a common countable measurable cover. -/
theorem _root_.Measurable.measure_sub_of_iUnion_eq_univ {α : Type*} [MeasurableSpace α]
    {μ ν : α → Measure X} (hμ : Measurable μ) (hν : Measurable ν)
    {W : ℕ → Set X} (hm : ∀ n, MeasurableSet (W n)) (hu : ⋃ n, W n = univ)
    (hf : ∀ a n, ν a (W n) < ∞) (hle : ∀ a, ν a ≤ μ a) :
    Measurable (fun a ↦ μ a - ν a) := by
  refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
  let B n := C ∩ W n
  have hd : ∀ n, MeasurableSet (disjointed B n) := .disjointed fun n ↦ hC.inter (hm n)
  have he (a : α) : (μ a - ν a) C =
      ∑' n, (μ a (disjointed B n) - ν a (disjointed B n)) := by
    have hc : ⋃ n, disjointed B n = C := by simp [iUnion_disjointed, B, ← inter_iUnion, hu]
    conv_lhs => rw [← hc, measure_iUnion (disjoint_disjointed B) hd]
    refine tsum_congr fun n ↦ ENNReal.eq_sub_of_add_eq
      (measure_ne_top_of_subset ((disjointed_subset B n).trans inter_subset_right) (hf a n).ne) ?_
    rw [← add_apply, sub_add_cancel_of_le_measure (hle a)]
  simp_rw [he]
  exact Measurable.tsum fun n ↦ ((Measure.measurable_coe (hd n)).comp hμ).sub
    ((Measure.measurable_coe (hd n)).comp hν)

/-- Subtracting a dominated finite measure in measurable families is measurable. -/
theorem _root_.Measurable.measure_sub {α : Type*} [MeasurableSpace α]
    {μ ν : α → Measure X} (hμ : Measurable μ) (hν : Measurable ν)
    (hfinite : ∀ a, IsFiniteMeasure (ν a)) (hle : ∀ a, ν a ≤ μ a) :
    Measurable (fun a => μ a - ν a) := by
  exact hμ.measure_sub_of_iUnion_eq_univ (W := fun _ ↦ univ) hν
    (fun _ ↦ .univ) (iUnion_const univ) (fun a _ ↦ measure_lt_top _ _) hle

/-- Removing one occurrence at `x` does not change the mass of a measurable set avoiding `x`. -/
theorem sub_dirac_apply_of_notMem (μ : Measure X) {x : X} {A : Set X}
    (hA : MeasurableSet A) (hx : x ∉ A) : (μ - dirac x) A = μ A := by
  classical
  have h := congrArg (fun ν : Measure X ↦ ν A)
    (restrict_sub_eq_restrict_sub_restrict (μ := μ) (ν := dirac x) hA)
  simpa [restrict_dirac' hA, hx] using h

/-- If there is no mass at the location, erasure leaves the whole measure unchanged. -/
@[simp]
theorem sub_dirac_eq_self_of_apply_singleton_eq_zero (μ : Measure X) {x : X}
    (hx : μ {x} = 0) : μ - dirac x = μ := by
  obtain ⟨N, hxN, hN, hN0⟩ := exists_measurable_superset_of_null hx
  refine le_antisymm sub_le (le_iff.2 fun A hA ↦ ?_)
  calc
    μ A = μ (A \ N) := (measure_sdiff_null hN0).symm
    _ = (μ - dirac x) (A \ N) :=
      (sub_dirac_apply_of_notMem μ (hA.diff hN)
        (notMem_sdiff_of_mem (hxN (mem_singleton x)))).symm
    _ ≤ (μ - dirac x) A := measure_mono sdiff_subset

/-- Reinserting a removed occurrence recovers the measure when the occurrence was present. -/
theorem sub_dirac_add_dirac_of_one_le (μ : Measure X) {x : X} (hx : 1 ≤ μ {x}) :
    μ - dirac x + dirac x = μ :=
  sub_add_cancel_of_le ((dirac_le_iff_one_le_apply_singleton μ x).2 hx)

variable [MeasurableSingletonClass X]

/-- Removing one occurrence subtracts one, with truncation at zero, from its multiplicity. -/
@[simp]
theorem sub_dirac_apply_singleton (μ : Measure X) (x : X) :
    (μ - dirac x) {x} = μ {x} - 1 := by
  classical
  by_cases hx : 1 ≤ μ {x}
  · simpa using sub_apply (measurableSet_singleton x)
      ((dirac_le_iff_one_le_apply_singleton μ x).2 hx)
  · rw [tsub_eq_zero_of_le (le_of_not_ge hx)]
    apply sub_apply_eq_zero_of_restrict_le_restrict _ (measurableSet_singleton x)
    simp only [restrict_singleton, dirac_apply_of_mem (mem_singleton x), one_smul]
    calc
      μ {x} • dirac x ≤ (1 : ℝ≥0∞) • dirac x := by gcongr; exact le_of_not_ge hx
      _ = dirac x := by simp

/-- Erasure separates the unchanged part off the location and its remaining multiplicity. -/
theorem sub_dirac_eq_restrict_add_smul (μ : Measure X) (x : X) :
    μ - dirac x = μ.restrict {x}ᶜ + (μ {x} - 1) • dirac x := by
  classical
  simpa [restrict_sub_eq_restrict_sub_restrict, restrict_dirac, restrict_singleton] using
    (restrict_compl_add_restrict (μ := μ - dirac x) (measurableSet_singleton x)).symm

end MeasureTheory.Measure
