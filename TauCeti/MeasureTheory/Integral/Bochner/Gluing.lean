/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Gluing functions with compatible set integrals

Let `R n` be measurable sets and `g n` strongly measurable functions with values in a Banach space,
for `n` in a countable index type, with `g n` integrable on `R n`, such that `g j` and `g n` have
the same integrals over the measurable subsets of `R j ∩ R n`. Then there is one strongly measurable
function `f` which has the integrals of `g n` over the measurable subsets of `R n`, for every `n`.
This is how local densities, for instance Radon–Nikodym derivatives on the sets of a
countable cover, are assembled into a global one.

The function `f` takes at each point the value of some `g n`, so that it inherits every pointwise
bound which the functions `g n` satisfy.

## Main statement

* `TauCeti.exists_stronglyMeasurable_forall_setIntegral_eq`: the gluing lemma.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: the
declaration `MeasureTheory.exists_forall_setIntegral_eq_of_monotone` in
`BrownianMotion/Compensator/Banach.lean`. Here the index type is any countable type, the sets need
not be increasing, no bound is put on the functions, and the sets may have infinite measure.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **Gluing functions with compatible set integrals.** Let `g n` be strongly measurable functions
with values in a Banach space, for `n` in a countable index type, with `g n` integrable on the
measurable set `R n`, such that `g j` and `g n` have the same integrals over the measurable subsets
of `R j ∩ R n`. Then there is a strongly measurable function `f`, each of whose values is a value of
some `g n` at the same point, which is integrable on every `R n` and has there the integrals of
`g n` over measurable subsets. -/
theorem exists_stronglyMeasurable_forall_setIntegral_eq [CompleteSpace E] {κ : Type*}
    [Countable κ] [Nonempty κ]
    {R : κ → Set α} (hR : ∀ n, MeasurableSet (R n)) {g : κ → α → E}
    (hg : ∀ n, StronglyMeasurable (g n)) (hg_int : ∀ n, IntegrableOn (g n) (R n) μ)
    (h : ∀ j n s, MeasurableSet s → s ⊆ R j → s ⊆ R n →
      ∫ x in s, g j x ∂μ = ∫ x in s, g n x ∂μ) :
    ∃ f : α → E, StronglyMeasurable f ∧ (∀ x, ∃ n, f x = g n x) ∧
      ∀ n, IntegrableOn f (R n) μ ∧
        ∀ s, MeasurableSet s → s ⊆ R n → ∫ x in s, f x ∂μ = ∫ x in s, g n x ∂μ := by
  let : MeasurableSpace κ := ⊤
  -- `N x` is an index with `x ∈ R (N x)`, if there is one
  obtain ⟨N, hN_meas, hN⟩ := exists_measurable_eq_of_mem_iUnion hR (f := fun n _ ↦ n)
    fun _ ↦ measurable_const
  have hf := stronglyMeasurable_eval_of_countable hN_meas hg
  -- two of the functions agree almost everywhere on the overlap of their sets
  have hgg (j n : κ) : g j =ᵐ[μ.restrict (R j ∩ R n)] g n :=
    Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((hg_int j).mono_set inter_subset_left)
      ((hg_int n).mono_set inter_subset_right) fun s hs _ ↦ by
        rw [Measure.restrict_restrict hs]
        exact h j n _ (hs.inter ((hR j).inter (hR n)))
          (inter_subset_right.trans inter_subset_left)
          (inter_subset_right.trans inter_subset_right)
  have hfg (n : κ) : (fun x ↦ g (N x) x) =ᵐ[μ.restrict (R n)] g n := by
    have hall : ∀ᵐ x ∂μ.restrict (R n), ∀ j, x ∈ R j → g j x = g n x := ae_all_iff.2 fun j ↦ by
      rw [← ae_restrict_iff' (hR j), Measure.restrict_restrict (hR j)]
      exact hgg j n
    filter_upwards [hall, ae_restrict_mem (hR n)] with x hx hxn
    obtain ⟨j, hxj, hj⟩ := hN x (mem_iUnion.2 ⟨n, hxn⟩)
    rw [hj]
    exact hx j hxj
  exact ⟨_, hf, fun x ↦ ⟨_, rfl⟩, fun n ↦ ⟨(hg_int n).congr_fun_ae (hfg n).symm, fun s _ hsn ↦
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsn (hfg n))⟩⟩

end TauCeti
