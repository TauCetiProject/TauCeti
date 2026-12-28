/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Identifying a function by its set integrals

Mathlib's `MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite` identifies two functions
with the same integral over every set of finite measure, when both are integrable on every such
set. Integrability of one of them is enough: if `g` is integrable on sets of finite measure and an
a.e. strongly measurable `f` has the same set integrals, then `f = g` almost everywhere, and in
particular `f` inherits the integrability of `g`. The Bochner integral of a non-integrable
function is `0` by convention, so the content of the statement is that the set integrals of `f`
over the sublevel sets `{‖f‖ ≤ n}`, where `f` is bounded, already determine `f`.

This is how a function given only by a family of flux identities, such as a velocity field `w`
with `∫ x in s, w x ∂ν = ∫ x in s, g x ∂ν` for every measurable `s`, is shown to be integrable.

When both functions are integrable on a measurable set `s`, no σ-finiteness is needed: they agree
almost everywhere on `s` as soon as they have the same integral over every measurable subset of
`s` of finite measure. The same holds on a countable union of such sets, on which the functions need
not be integrable.

## Main results

* `TauCeti.ae_eq_of_forall_setIntegral_eq_of_integrableOn_right`: an a.e. strongly measurable
  function with the same set integrals as a function integrable on sets of finite measure agrees
  with it almost everywhere, for a σ-finite measure.
* `MeasureTheory.IntegrableOn.ae_eq_of_forall_setIntegral_eq`: a function integrable on `s` is
  determined almost everywhere on `s` by its integrals over the measurable subsets of `s` of finite
  measure.
* `TauCeti.ae_eq_restrict_iUnion_of_forall_setIntegral_eq`: uniqueness of a function on
  `⋃ i, R i` with given integrals over the measurable subsets of finite measure of every `R i`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- Let `μ` be σ-finite, `g` integrable on every set of finite measure, and `f` a.e. strongly
measurable with `∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ` for every measurable `s` of finite measure.
Then `f = g` almost everywhere. Unlike
`MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite`, no integrability of `f` is assumed:
the identities on the sublevel sets `{‖f‖ ≤ n}` force it. -/
theorem ae_eq_of_forall_setIntegral_eq_of_integrableOn_right [SigmaFinite μ] {f g : α → E}
    (hf : AEStronglyMeasurable f μ) (hg : ∀ s, MeasurableSet s → μ s < ∞ → IntegrableOn g s μ)
    (hfg : ∀ s, MeasurableSet s → μ s < ∞ → ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ) :
    f =ᵐ[μ] g := by
  obtain ⟨f', hm, hff'⟩ := hf
  refine hff'.trans ?_
  -- the sublevel sets of a strongly measurable version `f'` of `f` exhaust the space
  set S : ℕ → Set α := fun n ↦ {x | ‖f' x‖ ≤ n}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le hm.norm.measurable measurable_const
  have hSU : ⋃ n, S n = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.2 (exists_nat_ge ‖f' x‖)
  rw [Filter.EventuallyEq, ← Measure.restrict_univ (μ := μ), ← hSU, ae_restrict_iUnion_iff]
  intro n
  -- on each sublevel set both functions are integrable on sets of finite measure
  have hfin {s : Set α} (hs : MeasurableSet s) (hμs : μ.restrict (S n) s < ∞) :
      μ (s ∩ S n) < ∞ := by rwa [Measure.restrict_apply hs] at hμs
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s hs hμs ↦ ?_) (fun s hs hμs ↦ ?_)
    (fun s hs hμs ↦ ?_)
  · rw [IntegrableOn, Measure.restrict_restrict hs]
    refine IntegrableOn.of_bound (hfin hs hμs) hm.aestronglyMeasurable n ?_
    exact (ae_restrict_mem (hs.inter (hS n))).mono fun x hx ↦ hx.2
  · rw [IntegrableOn, Measure.restrict_restrict hs]
    exact hg _ (hs.inter (hS n)) (hfin hs hμs)
  · rw [Measure.restrict_restrict hs]
    exact (integral_congr_ae (ae_restrict_of_ae hff'.symm)).trans
      (hfg _ (hs.inter (hS n)) (hfin hs hμs))

/-- Two functions integrable on `s` with the same integral over every measurable subset of `s` of
finite measure agree almost everywhere on `s`. The measure of `s` may be infinite. -/
theorem _root_.MeasureTheory.IntegrableOn.ae_eq_of_forall_setIntegral_eq
    {s : Set α} {f g : α → E} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hs : MeasurableSet s)
    (h : ∀ t, MeasurableSet t → t ⊆ s → μ t < ∞ → ∫ x in t, f x ∂μ = ∫ x in t, g x ∂μ) :
    f =ᵐ[μ.restrict s] g := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq f g hf hg fun t ht hμt ↦ ?_
  rw [Measure.restrict_apply ht] at hμt
  rw [Measure.restrict_restrict ht]
  exact h _ (ht.inter hs) inter_subset_right hμt

/-- **Uniqueness of a locally integrable density.** Two functions integrable on each of countably
many measurable sets `R i`, with the same integral over every measurable subset of finite measure of
every `R i`, agree almost everywhere on `⋃ i, R i`. -/
theorem ae_eq_restrict_iUnion_of_forall_setIntegral_eq {ι : Type*} [Countable ι]
    {R : ι → Set α} (hR : ∀ i, MeasurableSet (R i)) {f g : α → E}
    (hf : ∀ i, IntegrableOn f (R i) μ) (hg : ∀ i, IntegrableOn g (R i) μ)
    (h : ∀ i t, MeasurableSet t → t ⊆ R i → μ t < ∞ → ∫ x in t, f x ∂μ = ∫ x in t, g x ∂μ) :
    f =ᵐ[μ.restrict (⋃ i, R i)] g :=
  (ae_restrict_iUnion_iff _ _).2 fun i ↦
    (hf i).ae_eq_of_forall_setIntegral_eq (hg i) (hR i) (h i)

end TauCeti
