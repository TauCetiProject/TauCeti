/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Order.CountableSupClosed
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import TauCeti.Order.CountableSupClosed

/-!
# Regularity with respect to a generating semiring or algebra of sets

Let `𝒞` be a semiring of sets generating the σ-algebra of `α`. If `α` is a countable union of
members of `𝒞` of finite measure, then every set of finite measure is covered by countably many
members of `𝒞` with total measure close to that of the set. If the measure is s-finite and `α` is a
countable union of members of `𝒞`, then a null-measurable set is, up to a null set, a decreasing
intersection of countable unions of members of `𝒞` containing it.

If `𝒞` is an algebra of sets and the measure is s-finite, taking complements shows that
every measurable set can be approximated in measure from inside by countable intersections of
elements of `𝒞`. This is the form of the approximation theorem which gives sets genuinely contained
in the given one, as opposed to the approximation by elements of `𝒞` up to a small symmetric
difference (`MeasureTheory.Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite`).

## Main results

* `MeasureTheory.IsSetSemiring.exists_subset_iUnion_tsum_measure_lt`: countable covers by members
  of a generating semiring of sets, with arbitrarily small excess.
* `MeasureTheory.IsSetSemiring.exists_superset_measure_sdiff_lt`: outer approximation of
  null-measurable sets by countable unions of members of the semiring.
* `MeasureTheory.IsSetSemiring.exists_antitone_measure_iInter_sdiff_eq_zero`: a null-measurable
  set is a decreasing intersection of such unions with a null set removed.
* `MeasureTheory.IsSetAlgebra.innerRegularWRT_countableInfClosure`: an s-finite measure is inner
  regular for measurable sets with respect to the countable intersections of elements of a
  generating algebra of sets.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter I.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {𝒞 : Set (Set α)} [mα : MeasurableSpace α] {μ : Measure α} {s : Set α}
  {ε : ℝ≥0∞}

/-- Let `𝒞` be a semiring of sets generating the σ-algebra, and suppose that the space is a
countable union of members of `𝒞` of finite measure. Then every set of finite outer measure, even
a non-measurable one, is covered by countably many members of `𝒞` whose measures have a sum close to
that of the set. -/
theorem IsSetSemiring.exists_subset_iUnion_tsum_measure_lt (h𝒞 : IsSetSemiring 𝒞)
    (hgen : mα = MeasurableSpace.generateFrom 𝒞) (S : μ.FiniteSpanningSetsIn 𝒞) (hs : μ s ≠ ∞)
    (hε : ε ≠ 0) :
    ∃ t : ℕ → Set α, (∀ n, t n ∈ 𝒞) ∧ s ⊆ ⋃ n, t n ∧ ∑' n, μ (t n) < μ s + ε := by
  have hmeas {t : Set α} (ht : t ∈ 𝒞) : MeasurableSet t :=
    hgen ▸ MeasurableSpace.measurableSet_generateFrom ht
  -- `μ` is the measure built by Carathéodory's extension theorem from its restriction to `𝒞`
  let m : AddContent ℝ≥0∞ 𝒞 :=
    { toFun := μ
      empty' := measure_empty
      sUnion' := fun I hI hd _ ↦ by
        rw [sUnion_eq_biUnion]
        exact measure_biUnion_finset hd fun t ht ↦ hmeas (hI ht) }
  have hsub : m.IsSigmaSubadditive := fun f _ _ ↦ measure_iUnion_le (μ := μ) f
  have hμ : μ = m.measure h𝒞 hgen.le hsub :=
    S.ext hgen h𝒞.isPiSystem fun t ht ↦ (m.measure_eq h𝒞 hgen hsub ht).symm
  have hlt : inducedOuterMeasure (fun t _ ↦ m t) h𝒞.empty_mem addContent_empty
      (toMeasurable μ s) < μ s + ε := by
    have hle : mα ≤ (inducedOuterMeasure (fun t _ ↦ m t) h𝒞.empty_mem
        addContent_empty).caratheodory := fun t ht ↦
      m.isCaratheodory_inducedOuterMeasure h𝒞 t (hgen.le t ht)
    calc inducedOuterMeasure (fun t _ ↦ m t) h𝒞.empty_mem addContent_empty (toMeasurable μ s)
        = m.measure h𝒞 hgen.le hsub (toMeasurable μ s) :=
          (m.measureCaratheodory_eq_inducedOuterMeasure h𝒞 hsub).symm.trans
            (trim_measurableSet_eq hle (measurableSet_toMeasurable μ s)).symm
      _ = μ s := by rw [← hμ, measure_toMeasurable]
      _ < μ s + ε := ENNReal.lt_add_right hs hε
  rw [inducedOuterMeasure, OuterMeasure.ofFunction_eq_iInf_mem (P := (· ∈ 𝒞)) _ _
    fun t ht ↦ extend_eq_top _ ht] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨t, ht, hst, hlt⟩ := hlt
  refine ⟨t, ht, (subset_toMeasurable μ s).trans hst, (tsum_congr fun n ↦ ?_).trans_lt hlt⟩
  exact (extend_eq (fun t _ ↦ m t) (ht n)).symm

/-- **Outer approximation by a generating semiring of sets.** Let `𝒞` be a semiring of sets
generating the σ-algebra, and suppose that the space is a countable union of members of `𝒞` of
finite measure. Every null-measurable set, also one of infinite measure, is contained in a countable
union of members of `𝒞` which exceeds it by a set of measure less than `ε`. -/
theorem IsSetSemiring.exists_superset_measure_sdiff_lt (h𝒞 : IsSetSemiring 𝒞)
    (hgen : mα = MeasurableSpace.generateFrom 𝒞) (S : μ.FiniteSpanningSetsIn 𝒞)
    (hs : NullMeasurableSet s μ) (hε : ε ≠ 0) :
    ∃ U ∈ countableSupClosure 𝒞, s ⊆ U ∧ μ (U \ s) < ε := by
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  -- cover the pieces of `s` in the sets of finite measure separately
  have hfin (i : ℕ) : μ (s ∩ S.set i) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt (S.finite i)).ne
  choose t ht hst hlt using fun i ↦
    h𝒞.exists_subset_iUnion_tsum_measure_lt hgen S (hfin i) (hδ i).ne'
  refine ⟨⋃ i, ⋃ n, t i n, countableSupClosed_countableSupClosure.iSup_mem fun i ↦
    iSup_mem_countableSupClosure (ht i), fun x hx ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (S.spanning.symm ▸ mem_univ x : x ∈ ⋃ i, S.set i)
    exact mem_iUnion.2 ⟨i, hst i ⟨hx, hi⟩⟩
  have hSm (i : ℕ) : MeasurableSet (S.set i) :=
    hgen.ge _ (MeasurableSpace.measurableSet_generateFrom (S.set_mem i))
  calc μ ((⋃ i, ⋃ n, t i n) \ s)
      ≤ μ (⋃ i, (⋃ n, t i n) \ (s ∩ S.set i)) := by
        rw [iUnion_sdiff]
        gcongr
        exact inter_subset_left
    _ ≤ ∑' i, μ ((⋃ n, t i n) \ (s ∩ S.set i)) := measure_iUnion_le _
    _ ≤ ∑' i, δ i := by
        gcongr with i
        exact (measure_sdiff_lt_of_lt_add (hs.inter (hSm i).nullMeasurableSet) (hst i) (hfin i)
          ((measure_iUnion_le _).trans_lt (hlt i))).le
    _ < ε := hδε

/-- Let `𝒞` be a semiring of sets generating the σ-algebra, and suppose that the space is a
countable union of members of `𝒞`. For an s-finite measure, every null-measurable set `s` has the
form `(⋂ n, G n) \ N`, where `G` is a decreasing sequence of countable unions of members of `𝒞`
containing `s` and `N` is a null set, namely the difference `(⋂ n, G n) \ s`. -/
theorem IsSetSemiring.exists_antitone_measure_iInter_sdiff_eq_zero [SFinite μ]
    (h𝒞 : IsSetSemiring 𝒞) (hgen : mα = MeasurableSpace.generateFrom 𝒞)
    (huniv : univ ∈ countableSupClosure 𝒞) (hs : NullMeasurableSet s μ) :
    ∃ G : ℕ → Set α, (∀ n, G n ∈ countableSupClosure 𝒞) ∧ Antitone G ∧ s ⊆ ⋂ n, G n ∧
      μ ((⋂ n, G n) \ s) = 0 := by
  obtain ⟨t, ht, htu⟩ := mem_countableSupClosure_iff_iSup.1 huniv
  -- approximate for a finite measure with the same null sets
  choose U hU hsU hlt using fun n : ℕ ↦ h𝒞.exists_superset_measure_sdiff_lt (μ := μ.toFinite) hgen
    ⟨t, ht, fun _ ↦ measure_lt_top _ _, htu⟩ (hs.mono_ac (toFinite_absolutelyContinuous μ))
    (ε := (n : ℝ≥0∞)⁻¹) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  have hinf : InfClosed (countableSupClosure 𝒞) :=
    InfClosed.countableSupClosure fun a ha b hb ↦ h𝒞.inter_mem a ha b hb
  obtain ⟨G, hG, hanti, hGU⟩ := hinf.mem_countableInfClosure_iff_antitone.1
    (iInf_mem_countableInfClosure hU)
  rw [iInf_eq_iInter, iInf_eq_iInter] at hGU
  refine ⟨G, hG, hanti, hGU ▸ subset_iInter hsU, hGU ▸ absolutelyContinuous_toFinite μ ?_⟩
  refine le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n ↦ ?_) (by simp)
  exact (measure_mono (sdiff_subset_sdiff_left (iInter_subset U n))).trans (hlt n).le

/-- **Inner approximation by a generating algebra of sets.** An s-finite measure is inner regular
for measurable sets with respect to the countable intersections of elements of an algebra of sets
generating the σ-algebra. -/
theorem IsSetAlgebra.innerRegularWRT_countableInfClosure (h𝒞 : IsSetAlgebra 𝒞)
    (hgen : mα = MeasurableSpace.generateFrom 𝒞) (μ : Measure α) [SFinite μ] :
    μ.InnerRegularWRT (· ∈ countableInfClosure 𝒞) MeasurableSet := by
  intro s hs r hr
  obtain ⟨G, hG, hanti, hsG, hN⟩ :=
    h𝒞.isSetRing.isSetSemiring.exists_antitone_measure_iInter_sdiff_eq_zero (μ := μ) hgen
      (subset_countableSupClosure h𝒞.univ_mem) hs.compl.nullMeasurableSet
  -- up to a null set, `s` is the increasing union of the complements of the sets `G n`
  have hle : μ s ≤ ⨆ n, μ (G n)ᶜ := by
    have hmono : Monotone fun n ↦ (G n)ᶜ := fun i j hij ↦ compl_subset_compl.2 (hanti hij)
    rw [← hmono.measure_iUnion, ← compl_iInter]
    refine measure_mono_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hx hxs hxG
    exact hx ⟨hxG, fun h ↦ h hxs⟩
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 (hr.trans_le hle)
  refine ⟨(G n)ᶜ, compl_subset_comm.1 (hsG.trans (iInter_subset G n)), ?_, hn⟩
  obtain ⟨t, ht, hGt⟩ := mem_countableSupClosure_iff_iSup.1 (hG n)
  exact mem_countableInfClosure_iff_iInf.2
    ⟨fun k ↦ (t k)ᶜ, fun k ↦ h𝒞.compl_mem (ht k), hGt ▸ (compl_iUnion t).symm⟩

end MeasureTheory
