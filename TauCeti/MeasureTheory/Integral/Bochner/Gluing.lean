/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Gluing functions with compatible set integrals

Let `R n` be measurable sets and `g n` strongly measurable functions, for `n` in a countable index
type, with `g n` integrable on `R n`, such that `g j` and `g n` have the same integrals over the
measurable subsets of `R j ∩ R n`. Then there is one strongly measurable function `f` which has the
integrals of `g n` over the measurable subsets of `R n`, for every `n`.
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

/-- The gluing lemma `exists_stronglyMeasurable_forall_setIntegral_eq` for sequences. -/
private theorem exists_stronglyMeasurable_forall_setIntegral_eq_nat {R : ℕ → Set α}
    (hR : ∀ n, MeasurableSet (R n)) {g : ℕ → α → E} (hg : ∀ n, StronglyMeasurable (g n))
    (hg_int : ∀ n, IntegrableOn (g n) (R n) μ)
    (h : ∀ j n s, MeasurableSet s → s ⊆ R j → s ⊆ R n →
      ∫ x in s, g j x ∂μ = ∫ x in s, g n x ∂μ) :
    ∃ f : α → E, StronglyMeasurable f ∧ (∀ x, ∃ n, f x = g n x) ∧
      ∀ n, IntegrableOn f (R n) μ ∧
        ∀ s, MeasurableSet s → s ⊆ R n → ∫ x in s, f x ∂μ = ∫ x in s, g n x ∂μ := by
  classical
  -- `N x` is the first index `n` with `x ∈ R n`, and `0` if there is none
  have hN (x : α) : ∃ n, x ∈ R n ∨ ∀ m, x ∉ R m := by
    by_cases hx : ∃ n, x ∈ R n
    · exact hx.imp fun _ ↦ Or.inl
    · exact ⟨0, .inr (not_exists.1 hx)⟩
  have hN_meas : Measurable fun x ↦ Nat.find (hN x) := measurable_find hN fun n ↦ by
    simp only [ofPred_or, ofPred_forall, ofPred_mem_eq, ← mem_compl_iff]
    exact (hR n).union (.iInter fun m ↦ (hR m).compl)
  have hf := stronglyMeasurable_eval_of_countable hN_meas hg
  refine ⟨_, hf, fun x ↦ ⟨_, rfl⟩, fun n ↦ ?_⟩
  -- on the `j`th disjointed set, the glued function is `g j`
  have hfg (j : ℕ) : EqOn (fun x ↦ g (Nat.find (hN x)) x) (g j) (disjointed R j) := by
    intro x hx
    rw [disjointed_eq_inter_compl] at hx
    have hj : Nat.find (hN x) = j :=
      (Nat.find_eq_iff _).2 ⟨.inl hx.1, fun i hi hx' ↦
        hx'.elim (mem_iInter₂.1 hx.2 i hi) fun h' ↦ h' j hx.1⟩
    simp only [hj]
  have hD (j : ℕ) : MeasurableSet (disjointed R j) := MeasurableSet.disjointed hR j
  -- a measurable subset of `R n` splits along the first `n + 1` disjointed sets
  have key (s : Set α) (hs : MeasurableSet s) (hsn : s ⊆ R n) :
      IntegrableOn (fun x ↦ g (Nat.find (hN x)) x) s μ ∧
        ∫ x in s, g (Nat.find (hN x)) x ∂μ = ∫ x in s, g n x ∂μ := by
    have hs_eq : ⋃ j ∈ Finset.range (n + 1), s ∩ disjointed R j = s := by
      simp only [← inter_iUnion₂, inter_eq_left]
      rw [← partialSups_eq_biUnion_range, partialSups_disjointed]
      exact hsn.trans (le_partialSups R n)
    have hsD (j : ℕ) : s ∩ disjointed R j ⊆ R j := inter_subset_right.trans (disjointed_subset R j)
    have hint (j : ℕ) : IntegrableOn (fun x ↦ g (Nat.find (hN x)) x) (s ∩ disjointed R j) μ :=
      ((hg_int j).mono_set (hsD j)).congr_fun ((hfg j).symm.mono inter_subset_right)
        (hs.inter (hD j))
    have hint_n (j : ℕ) : IntegrableOn (g n) (s ∩ disjointed R j) μ :=
      (hg_int n).mono_set (inter_subset_left.trans hsn)
    have hdisj : Set.Pairwise (Finset.range (n + 1))
        (Function.onFun Disjoint fun j ↦ s ∩ disjointed R j) := fun i _ j _ hij ↦
      (disjoint_disjointed R hij).mono inter_subset_right inter_subset_right
    refine ⟨hs_eq ▸ (integrableOn_finset_iUnion).2 fun j _ ↦ hint j, ?_⟩
    have hsum (F : α → E) (hF : ∀ j, IntegrableOn F (s ∩ disjointed R j) μ) :
        ∫ x in s, F x ∂μ = ∑ j ∈ Finset.range (n + 1), ∫ x in s ∩ disjointed R j, F x ∂μ := by
      conv_lhs => rw [← hs_eq]
      exact integral_biUnion_finset _ (fun j _ ↦ hs.inter (hD j)) hdisj fun j _ ↦ hF j
    rw [hsum _ hint, hsum _ hint_n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [setIntegral_congr_fun (hs.inter (hD j)) ((hfg j).mono inter_subset_right)]
    exact h j n _ (hs.inter (hD j)) (hsD j) (inter_subset_left.trans hsn)
  exact ⟨(key _ (hR n) Subset.rfl).1, fun s hs hsn ↦ (key s hs hsn).2⟩

/-- **Gluing functions with compatible set integrals.** Let `g n` be strongly measurable functions,
for `n` in a countable index type, with `g n` integrable on the measurable set `R n`, such that
`g j` and `g n` have the same integrals over the measurable subsets of `R j ∩ R n`. Then there is a
strongly measurable function `f`, each of whose values is a value of some `g n` at the same point,
which is integrable on every `R n` and has there the integrals of `g n` over measurable subsets. -/
theorem exists_stronglyMeasurable_forall_setIntegral_eq {κ : Type*} [Countable κ] [Nonempty κ]
    {R : κ → Set α} (hR : ∀ n, MeasurableSet (R n)) {g : κ → α → E}
    (hg : ∀ n, StronglyMeasurable (g n)) (hg_int : ∀ n, IntegrableOn (g n) (R n) μ)
    (h : ∀ j n s, MeasurableSet s → s ⊆ R j → s ⊆ R n →
      ∫ x in s, g j x ∂μ = ∫ x in s, g n x ∂μ) :
    ∃ f : α → E, StronglyMeasurable f ∧ (∀ x, ∃ n, f x = g n x) ∧
      ∀ n, IntegrableOn f (R n) μ ∧
        ∀ s, MeasurableSet s → s ⊆ R n → ∫ x in s, f x ∂μ = ∫ x in s, g n x ∂μ := by
  obtain ⟨e, he⟩ := exists_surjective_nat κ
  obtain ⟨f, hf, hf_val, hf_int⟩ := exists_stronglyMeasurable_forall_setIntegral_eq_nat
    (fun n ↦ hR (e n)) (fun n ↦ hg (e n)) (fun n ↦ hg_int (e n)) fun j n ↦ h (e j) (e n)
  exact ⟨f, hf, fun x ↦ (hf_val x).elim fun n hn ↦ ⟨e n, hn⟩, he.forall.2 hf_int⟩

end TauCeti
