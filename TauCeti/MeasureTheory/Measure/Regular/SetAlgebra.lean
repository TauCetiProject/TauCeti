/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Order.CountableSupClosed
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-!
# Inner regularity with respect to a generating algebra of sets

Let `𝒞` be an algebra of sets generating the σ-algebra of `α`, and let `μ` be a finite measure.
Every measurable set can be approximated in measure from inside by countable intersections of
elements of `𝒞`. This is the form of the approximation theorem which gives sets genuinely contained
in the given one, as opposed to the approximation by elements of `𝒞` up to a small symmetric
difference (`MeasureTheory.Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite`).

## Main results

* `MeasureTheory.IsSetAlgebra.innerRegularWRT_countableInfClosure`: a finite measure is inner
  regular for measurable sets with respect to the countable intersections of elements of a
  generating algebra of sets.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter I.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.IsSetAlgebra

variable {α : Type*} {𝒞 : Set (Set α)} [mα : MeasurableSpace α]

/-- For a finite measure `μ` and an algebra of sets `𝒞` generating the σ-algebra, a measurable set
is covered by countably many elements of `𝒞` whose measures have a sum close to that of the set. -/
theorem exists_subset_iUnion_tsum_measure_lt (h𝒞 : IsSetAlgebra 𝒞)
    (hgen : mα = MeasurableSpace.generateFrom 𝒞) (μ : Measure α) [IsFiniteMeasure μ] {s : Set α}
    (hs : MeasurableSet s) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ t : ℕ → Set α, (∀ n, t n ∈ 𝒞) ∧ s ⊆ ⋃ n, t n ∧ ∑' n, μ (t n) < μ s + ε := by
  have hring := h𝒞.isSetRing
  have hmeas {t : Set α} (ht : t ∈ 𝒞) : MeasurableSet t :=
    hgen ▸ MeasurableSpace.measurableSet_generateFrom ht
  -- `μ` is the measure built by Carathéodory's extension theorem from its restriction to `𝒞`
  let m : AddContent ℝ≥0∞ 𝒞 := hring.addContent_of_union μ measure_empty
    fun _ ht hd ↦ measure_union hd (hmeas ht)
  have hsub : m.IsSigmaSubadditive := fun f _ _ ↦ measure_iUnion_le (μ := μ) f
  have hμ : μ = m.measure hring.isSetSemiring hgen.le hsub :=
    ext_of_generate_finite 𝒞 hgen hring.isSetSemiring.isPiSystem
      (fun t ht ↦ (m.measure_eq hring.isSetSemiring hgen hsub ht).symm)
      (m.measure_eq hring.isSetSemiring hgen hsub h𝒞.univ_mem).symm
  have hlt : inducedOuterMeasure (fun t _ ↦ m t) h𝒞.empty_mem addContent_empty s < μ s + ε := by
    have hle : mα ≤ (inducedOuterMeasure (fun t _ ↦ m t) h𝒞.empty_mem
        addContent_empty).caratheodory := fun t ht ↦
      m.isCaratheodory_inducedOuterMeasure hring.isSetSemiring t (hgen.le t ht)
    calc inducedOuterMeasure (fun t _ ↦ m t) h𝒞.empty_mem addContent_empty s
        = m.measure hring.isSetSemiring hgen.le hsub s :=
          (m.measureCaratheodory_eq_inducedOuterMeasure hring.isSetSemiring hsub).symm.trans
            (trim_measurableSet_eq hle hs).symm
      _ = μ s := by rw [← hμ]
      _ < μ s + ε := ENNReal.lt_add_right (measure_ne_top μ s) hε
  rw [inducedOuterMeasure, OuterMeasure.ofFunction_eq_iInf_mem (P := (· ∈ 𝒞)) _ _
    fun t ht ↦ extend_eq_top _ ht] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨t, ht, hst, hlt⟩ := hlt
  refine ⟨t, ht, hst, (tsum_congr fun n ↦ ?_).trans_lt hlt⟩
  exact (extend_eq (fun t _ ↦ m t) (ht n)).symm

/-- **Inner approximation by a generating algebra of sets.** A finite measure is inner regular for
measurable sets with respect to the countable intersections of elements of an algebra of sets
generating the σ-algebra. -/
theorem innerRegularWRT_countableInfClosure (h𝒞 : IsSetAlgebra 𝒞)
    (hgen : mα = MeasurableSpace.generateFrom 𝒞) (μ : Measure α) [IsFiniteMeasure μ] :
    μ.InnerRegularWRT (· ∈ countableInfClosure 𝒞) MeasurableSet := by
  intro s hs r hr
  obtain ⟨t, ht, hst, hlt⟩ := h𝒞.exists_subset_iUnion_tsum_measure_lt hgen μ hs.compl
    (tsub_pos_of_lt hr).ne'
  have hU : MeasurableSet (⋃ n, t n) :=
    .iUnion fun n ↦ hgen ▸ MeasurableSpace.measurableSet_generateFrom (ht n)
  refine ⟨(⋃ n, t n)ᶜ, compl_subset_comm.1 hst, ?_, ?_⟩
  · exact mem_countableInfClosure_iff_iInf.2
      ⟨fun n ↦ (t n)ᶜ, fun n ↦ h𝒞.compl_mem (ht n), (compl_iUnion t).symm⟩
  -- the part of `s` lost in the approximation is `s ∩ ⋃ n, t n`, of measure less than `μ s - r`
  have hlost : μ (s ∩ ⋃ n, t n) < μ s - r := by
    refine lt_of_add_lt_add_left (a := μ sᶜ) (lt_of_le_of_lt ?_ hlt)
    calc μ sᶜ + μ (s ∩ ⋃ n, t n) = μ ((⋃ n, t n) \ s) + μ ((⋃ n, t n) ∩ s) := by
          rw [sdiff_eq, inter_eq_right.2 hst, inter_comm]
      _ = μ (⋃ n, t n) := measure_sdiff_add_inter _ hs
      _ ≤ ∑' n, μ (t n) := measure_iUnion_le t
  by_contra! hle
  refine (measure_inter_add_sdiff (μ := μ) s hU).not_lt ?_
  calc μ (s ∩ ⋃ n, t n) + μ (s \ ⋃ n, t n) ≤ μ (s ∩ ⋃ n, t n) + r := by
        gcongr
        exact (measure_mono (sdiff_subset_compl _ _)).trans hle
    _ < μ s - r + r := ENNReal.add_lt_add_right (hr.trans_le le_top).ne hlost
    _ = μ s := tsub_add_cancel_of_le hr.le

end MeasureTheory.IsSetAlgebra
