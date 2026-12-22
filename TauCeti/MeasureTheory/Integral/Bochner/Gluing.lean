/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Gluing

/-!
# Gluing functions with consistent set integrals

A function integrable on a set `s` is determined almost everywhere on `s` by its integrals over the
measurable subsets of `s`. So functions `g i`, each integrable on a member `R i` of a countable
family of measurable sets, come from a single function as soon as their integrals are consistent:
`g i` and `g j` have the same integral over every measurable subset of `R i ∩ R j`.

This is the form in which densities known only locally are assembled: a set function defined on the
measurable subsets of each `R i`, but not of the union, may have a density `g i` on each `R i`, and
the glued function is a density on all the `R i` at once. In probability the `R i` are predictable
sets exhausting time and sample space, on which an increasing process is integrable.

## Main results

* `MeasureTheory.IntegrableOn.ae_eq_of_forall_setIntegral_eq`: a function integrable on `s` is
  determined almost everywhere on `s` by its integrals over the measurable subsets of `s`.
* `TauCeti.ae_eq_restrict_iUnion_of_forall_setIntegral_eq`: uniqueness of a function on
  `⋃ i, R i` with given integrals over the measurable subsets of every `R i`.
* `TauCeti.exists_stronglyMeasurable_forall_ae_eq_restrict_of_forall_setIntegral_eq`: gluing of
  functions with consistent integrals.
* `TauCeti.exists_forall_setIntegral_eq_of_norm_le`: uniformly bounded functions with consistent
  integrals on sets of finite measure glue to one function with the same bound.
* `TauCeti.exists_forall_setIntegral_eq_of_monotone`: the case of an increasing sequence of sets,
  where it is enough to compare consecutive functions.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §15.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two functions integrable on `s` with the same integral over every measurable subset of `s`
agree almost everywhere on `s`. The measure of `s` may be infinite. -/
theorem _root_.MeasureTheory.IntegrableOn.ae_eq_of_forall_setIntegral_eq [CompleteSpace E]
    {s : Set α} {f g : α → E} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hs : MeasurableSet s)
    (h : ∀ t, MeasurableSet t → t ⊆ s → ∫ x in t, f x ∂μ = ∫ x in t, g x ∂μ) :
    f =ᵐ[μ.restrict s] g := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq f g hf hg fun t ht _ ↦ ?_
  rw [Measure.restrict_restrict ht]
  exact h _ (ht.inter hs) inter_subset_right

/-- **Uniqueness of a locally integrable density.** Two functions integrable on each of countably
many measurable sets `R i`, with the same integral over every measurable subset of every `R i`,
agree almost everywhere on `⋃ i, R i`. -/
theorem ae_eq_restrict_iUnion_of_forall_setIntegral_eq [CompleteSpace E] {ι : Type*} [Countable ι]
    {R : ι → Set α} (hR : ∀ i, MeasurableSet (R i)) {f g : α → E}
    (hf : ∀ i, IntegrableOn f (R i) μ) (hg : ∀ i, IntegrableOn g (R i) μ)
    (h : ∀ i t, MeasurableSet t → t ⊆ R i → ∫ x in t, f x ∂μ = ∫ x in t, g x ∂μ) :
    f =ᵐ[μ.restrict (⋃ i, R i)] g :=
  (ae_restrict_iUnion_iff _ _).2 fun i ↦
    (hf i).ae_eq_of_forall_setIntegral_eq (hg i) (hR i) (h i)

/-- **Gluing functions with consistent integrals.** Let `R i` be countably many measurable sets and
`g i` strongly measurable functions integrable on `R i`, such that `g i` and `g j` have the same
integral over every measurable subset of `R i ∩ R j`. There is a strongly measurable function which
agrees almost everywhere with `g i` on `R i` for every `i`. At each point of `⋃ i, R i` its value is
that of some `g i` with the point in `R i`, and it vanishes off `⋃ i, R i`. -/
theorem exists_stronglyMeasurable_forall_ae_eq_restrict_of_forall_setIntegral_eq [CompleteSpace E]
    {ι : Type*} [Countable ι] {R : ι → Set α} (hR : ∀ i, MeasurableSet (R i)) {g : ι → α → E}
    (hg : ∀ i, StronglyMeasurable (g i)) (hgi : ∀ i, IntegrableOn (g i) (R i) μ)
    (h : ∀ i j t, MeasurableSet t → t ⊆ R i ∩ R j → ∫ x in t, g i x ∂μ = ∫ x in t, g j x ∂μ) :
    ∃ g' : α → E, StronglyMeasurable g' ∧ (∀ i, g' =ᵐ[μ.restrict (R i)] g i) ∧
      (∀ x ∈ ⋃ i, R i, ∃ i, x ∈ R i ∧ g' x = g i x) ∧ ∀ x ∉ ⋃ i, R i, g' x = 0 :=
  exists_stronglyMeasurable_forall_ae_eq_restrict hR hg stronglyMeasurable_zero fun i j ↦
    ((hgi i).mono_set inter_subset_left).ae_eq_of_forall_setIntegral_eq
      ((hgi j).mono_set inter_subset_right) ((hR i).inter (hR j)) (h i j)

/-- **Gluing bounded functions with consistent integrals.** Let `R i` be countably many measurable
sets of finite measure and `g i` strongly measurable functions, bounded by `C` on `R i`, such that
`g i` and `g j` have the same integral over every measurable subset of `R i ∩ R j`. There is one
strongly measurable function, bounded by `C` everywhere, which has the integrals of `g i` over the
measurable subsets of `R i` for every `i`. The space `E` need not be complete. -/
theorem exists_forall_setIntegral_eq_of_norm_le {ι : Type*} [Countable ι] {R : ι → Set α}
    (hR : ∀ i, MeasurableSet (R i)) (hRfin : ∀ i, μ (R i) ≠ ⊤) {g : ι → α → E}
    (hg : ∀ i, StronglyMeasurable (g i)) {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ i, ∀ x ∈ R i, ‖g i x‖ ≤ C)
    (h : ∀ i j t, MeasurableSet t → t ⊆ R i ∩ R j → ∫ x in t, g i x ∂μ = ∫ x in t, g j x ∂μ) :
    ∃ g' : α → E, StronglyMeasurable g' ∧ (∀ x, ‖g' x‖ ≤ C) ∧
      ∀ i t, MeasurableSet t → t ⊆ R i → ∫ x in t, g' x ∂μ = ∫ x in t, g i x ∂μ := by
  by_cases hE : CompleteSpace E
  swap
  · exact ⟨0, stronglyMeasurable_zero, by simp [hC], by simp [integral_of_not_completeSpace hE]⟩
  have hgi (i : ι) : IntegrableOn (g i) (R i) μ :=
    .of_bound (hRfin i).lt_top (hg i).aestronglyMeasurable C
      (ae_restrict_of_forall_mem (hR i) (hgC i))
  obtain ⟨g', hg'm, hg', hmem, hnot⟩ :=
    exists_stronglyMeasurable_forall_ae_eq_restrict_of_forall_setIntegral_eq hR hg hgi h
  refine ⟨g', hg'm, fun x ↦ ?_, fun i t _ hti ↦
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hti (hg' i))⟩
  by_cases hx : x ∈ ⋃ i, R i
  · obtain ⟨i, hxi, hi⟩ := hmem x hx
    exact hi ▸ hgC i x hxi
  · simp [hnot x hx, hC]

/-- **Gluing of densities along an increasing sequence.** Let `R n` be an increasing sequence of
measurable sets of finite measure and `g n` strongly measurable functions, bounded by `C` on `R n`,
such that `g n` and `g (n + 1)` have the same integral over every measurable subset of `R n`. There
is one strongly measurable function, bounded by `C` everywhere, which has the integrals of `g n`
over the measurable subsets of `R n` for every `n`. -/
theorem exists_forall_setIntegral_eq_of_monotone {R : ℕ → Set α} (hR : ∀ n, MeasurableSet (R n))
    (hRmono : Monotone R) (hRfin : ∀ n, μ (R n) ≠ ⊤) {g : ℕ → α → E}
    (hg : ∀ n, StronglyMeasurable (g n)) {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ n, ∀ x ∈ R n, ‖g n x‖ ≤ C)
    (h : ∀ n t, MeasurableSet t → t ⊆ R n → ∫ x in t, g n x ∂μ = ∫ x in t, g (n + 1) x ∂μ) :
    ∃ g' : α → E, StronglyMeasurable g' ∧ (∀ x, ‖g' x‖ ≤ C) ∧
      ∀ n t, MeasurableSet t → t ⊆ R n → ∫ x in t, g' x ∂μ = ∫ x in t, g n x ∂μ := by
  have hle (j n : ℕ) (hjn : j ≤ n) (t : Set α) (ht : MeasurableSet t) (htj : t ⊆ R j) :
      ∫ x in t, g j x ∂μ = ∫ x in t, g n x ∂μ := by
    induction n, hjn using Nat.le_induction with
    | base => rfl
    | succ n hjn ih => exact ih.trans (h n t ht (htj.trans (hRmono hjn)))
  refine exists_forall_setIntegral_eq_of_norm_le hR hRfin hg hC hgC fun i j t ht hts ↦ ?_
  rcases le_total i j with hij | hij
  · exact hle i j hij t ht (hts.trans inter_subset_left)
  · exact (hle j i hij t ht (hts.trans inter_subset_right)).symm

end TauCeti
