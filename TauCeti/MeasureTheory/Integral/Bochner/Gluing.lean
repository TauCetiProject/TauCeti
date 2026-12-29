/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Basic
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Gluing

/-!
# Gluing functions with consistent set integrals

A function integrable on a set `s` is determined almost everywhere on `s` by its integrals over the
measurable subsets of `s` of finite measure
(`MeasureTheory.IntegrableOn.ae_eq_of_forall_setIntegral_eq`). So functions `g i`, each integrable
on a member `R i` of a countable family of measurable sets, come from a single function as soon as
their integrals are consistent: `g i` and `g j` have the same integral over every measurable subset
of `R i ∩ R j` of finite measure.

This is the form in which densities known only locally are assembled: a set function defined on the
measurable subsets of each `R i`, but not of the union, may have a density `g i` on each `R i`, and
the glued function is a density on all the `R i` at once. In probability the `R i` are predictable
sets exhausting time and sample space, on which an increasing process is integrable.

## Main results

* `TauCeti.exists_stronglyMeasurable_forall_ae_eq_restrict_of_forall_setIntegral_eq`: gluing of
  functions with consistent integrals.
* `TauCeti.exists_forall_setIntegral_eq_of_norm_le`: essentially bounded integrable functions with
  consistent integrals glue to one function with the same bound.
* `TauCeti.exists_forall_setIntegral_eq_of_monotone`: the case of an increasing sequence of sets of
  finite measure, where it is enough to compare consecutive functions.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §15.

## Provenance

The name and the form of the statement of `TauCeti.exists_forall_setIntegral_eq_of_monotone` follow
`MeasureTheory.exists_forall_setIntegral_eq_of_monotone` in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Compensator/Banach.lean` by Rémy Degenne. The hypotheses are weaker here and the
proof is different: that file sums the functions over the disjointed sets, whereas here the result
is deduced from the gluing of a countable family of functions which agree almost everywhere on
overlaps.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Gluing functions with consistent integrals.** Let `R i` be countably many measurable sets and
`g i` functions integrable on `R i`, such that `g i` and `g j` have the same integral over every
measurable subset of `R i ∩ R j` of finite measure. There is a strongly measurable function which
agrees almost everywhere with `g i` on `R i` for every `i`, and which vanishes off `⋃ i, R i`. -/
theorem exists_stronglyMeasurable_forall_ae_eq_restrict_of_forall_setIntegral_eq [CompleteSpace E]
    {ι : Type*} [Countable ι] {R : ι → Set α} (hR : ∀ i, MeasurableSet (R i)) {g : ι → α → E}
    (hg : ∀ i, IntegrableOn (g i) (R i) μ)
    (h : ∀ i j t, MeasurableSet t → t ⊆ R i ∩ R j → μ t < ∞ →
      ∫ x in t, g i x ∂μ = ∫ x in t, g j x ∂μ) :
    ∃ g' : α → E, StronglyMeasurable g' ∧ (∀ i, g' =ᵐ[μ.restrict (R i)] g i) ∧
      ∀ x ∉ ⋃ i, R i, g' x = 0 := by
  have hmk (i : ι) := (hg i).aestronglyMeasurable.ae_eq_mk
  have hgg (i j : ι) : g i =ᵐ[μ.restrict (R i ∩ R j)] g j :=
    ((hg i).mono_set inter_subset_left).ae_eq_of_forall_setIntegral_eq
      ((hg j).mono_set inter_subset_right) ((hR i).inter (hR j)) (h i j)
  -- Glue strongly measurable representatives.
  obtain ⟨g', hg'm, hg', -, hg'0⟩ := exists_stronglyMeasurable_forall_ae_eq_restrict (μ := μ) hR
    (fun i ↦ (hg i).aestronglyMeasurable.stronglyMeasurable_mk) stronglyMeasurable_zero fun i j ↦ by
      filter_upwards [hgg i j, ae_restrict_of_ae_restrict_of_subset inter_subset_left (hmk i),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hmk j)] with x hij hi hj
      rw [← hi, ← hj, hij]
  exact ⟨g', hg'm, fun i ↦ (hg' i).trans (hmk i).symm, hg'0⟩

/-- **Gluing bounded functions with consistent integrals.** Let `R i` be countably many measurable
sets and `g i` functions integrable on `R i` and bounded by `C` almost everywhere on `R i`, such
that `g i` and `g j` have the same integral over every measurable subset of `R i ∩ R j` of finite
measure. There is one strongly measurable function, bounded by `C` everywhere and integrable on
every `R i`, which has the integrals of `g i` over all the subsets of `R i`, measurable or not and
of finite measure or not, for every `i`. The sets `R i` may have infinite measure, and the space `E`
need not be complete. -/
theorem exists_forall_setIntegral_eq_of_norm_le {ι : Type*} [Countable ι] {R : ι → Set α}
    (hR : ∀ i, MeasurableSet (R i)) {g : ι → α → E}
    (hg : ∀ i, IntegrableOn (g i) (R i) μ) {C : ℝ} (hC : 0 ≤ C)
    (hgC : ∀ i, ∀ᵐ x ∂μ.restrict (R i), ‖g i x‖ ≤ C)
    (h : ∀ i j t, MeasurableSet t → t ⊆ R i ∩ R j → μ t < ∞ →
      ∫ x in t, g i x ∂μ = ∫ x in t, g j x ∂μ) :
    ∃ g' : α → E, StronglyMeasurable g' ∧ (∀ x, ‖g' x‖ ≤ C) ∧ (∀ i, IntegrableOn g' (R i) μ) ∧
      ∀ i t, t ⊆ R i → ∫ x in t, g' x ∂μ = ∫ x in t, g i x ∂μ := by
  by_cases hE : CompleteSpace E
  swap
  · exact ⟨0, stronglyMeasurable_zero, by simp [hC], fun _ ↦ integrableOn_zero,
      by simp [integral_of_not_completeSpace hE]⟩
  obtain ⟨f, hfm, hf, -⟩ :=
    exists_stronglyMeasurable_forall_ae_eq_restrict_of_forall_setIntegral_eq hR hg h
  -- The glued function is bounded almost everywhere on the union; truncate it.
  have hfC : ∀ᵐ x ∂μ.restrict (⋃ i, R i), ‖f x‖ ≤ C := (ae_restrict_iUnion_iff _ _).2 fun i ↦ by
    filter_upwards [hf i, hgC i] with x hx hxC using hx ▸ hxC
  obtain ⟨g', hg'm, hfg', hg'C⟩ :=
    hfm.aestronglyMeasurable.exists_stronglyMeasurable_ae_eq_norm_le hfC
  have hg'g (i : ι) : g' =ᵐ[μ.restrict (R i)] g i := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_iUnion R i) hfg', hf i]
      with x hx hxi using hx.symm.trans hxi
  exact ⟨g', hg'm, by simpa only [max_eq_left hC] using hg'C, fun i ↦ (hg i).congr (hg'g i).symm,
    fun i t hti ↦ integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hti (hg'g i))⟩

/-- **Gluing of densities along an increasing sequence.** Let `R n` be an increasing sequence of
measurable sets of finite measure and `g n` functions almost everywhere strongly measurable on
`R n` and bounded by `C` almost everywhere on `R n`, such that `g n` and `g (n + 1)` have the same
integral over every measurable subset of `R n`. There is one strongly measurable function, bounded
by `C` everywhere, which has the integrals of `g n` over all the subsets of `R n`, measurable or
not, for every `n`. -/
theorem exists_forall_setIntegral_eq_of_monotone {R : ℕ → Set α} (hR : ∀ n, MeasurableSet (R n))
    (hRmono : Monotone R) (hRfin : ∀ n, μ (R n) ≠ ⊤) {g : ℕ → α → E}
    (hg : ∀ n, AEStronglyMeasurable (g n) (μ.restrict (R n))) {C : ℝ} (hC : 0 ≤ C)
    (hgC : ∀ n, ∀ᵐ x ∂μ.restrict (R n), ‖g n x‖ ≤ C)
    (h : ∀ n t, MeasurableSet t → t ⊆ R n → ∫ x in t, g n x ∂μ = ∫ x in t, g (n + 1) x ∂μ) :
    ∃ g' : α → E, StronglyMeasurable g' ∧ (∀ x, ‖g' x‖ ≤ C) ∧
      ∀ n t, t ⊆ R n → ∫ x in t, g' x ∂μ = ∫ x in t, g n x ∂μ := by
  have hle (j n : ℕ) (hjn : j ≤ n) (t : Set α) (ht : MeasurableSet t) (htj : t ⊆ R j) :
      ∫ x in t, g j x ∂μ = ∫ x in t, g n x ∂μ := by
    induction n, hjn using Nat.le_induction with
    | base => rfl
    | succ n hjn ih => exact ih.trans (h n t ht (htj.trans (hRmono hjn)))
  obtain ⟨g', hg', hg'C, -, hg'g⟩ := exists_forall_setIntegral_eq_of_norm_le hR
    (fun n ↦ .of_bound (hRfin n).lt_top (hg n) C (hgC n)) hC hgC fun i j t ht hts _ ↦ by
      rcases le_total i j with hij | hij
      · exact hle i j hij t ht (hts.trans inter_subset_left)
      · exact (hle j i hij t ht (hts.trans inter_subset_right)).symm
  exact ⟨g', hg', hg'C, hg'g⟩

end TauCeti
