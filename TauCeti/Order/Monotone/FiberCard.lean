/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Monotone.Monovary
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma

/-!
# Monotone maps with prescribed fiber cardinalities

On a finite linear order `ι`, a monotone (or antitone) map `f : ι → α` into any partial order `α`
with decidable equality is uniquely determined by the cardinalities `#{i | f i = a}` of its fibers
(`Monotone.eq_of_card_filter_eq`, `Antitone.eq_of_card_filter_eq`). Since the fibers partition
the domain, the cardinalities of all fibers but one determine the last
(`Finset.card_filter_eq_of_forall_ne`).

Conversely, for finite linear orders `ι` and `κ`, every family of natural numbers `m : κ → ℕ`
summing to `Fintype.card ι` arises as the fiber cardinalities `#{i : ι | b i = a}` of a unique
monotone map `b : ι → κ` (`TauCeti.existsUnique_monotone_card_fiber`) and a unique antitone map
(`TauCeti.existsUnique_antitone_card_fiber`).

Transporting the linear order along an injective map `e : ι → β` into a linear order `β` yields the
`Monovary` and `Antivary` counterparts (`Function.Injective.existsUnique_monovary_card_fiber`,
`Function.Injective.existsUnique_antivary_card_fiber`).

## Main results

* `Finset.card_filter_eq_of_forall_ne`: two maps on a finite type whose fibers over every value
  other than `c` have equal cardinalities also have fibers of equal cardinality over `c`.
* `Monotone.eq_of_card_filter_eq` and `Antitone.eq_of_card_filter_eq`: two monotone (resp.
  antitone) maps on a finite linear order with the same fiber cardinalities are equal.
* `TauCeti.existsUnique_monotone_card_fiber` and `TauCeti.existsUnique_antitone_card_fiber`:
  existence and uniqueness of a monotone (resp. antitone) map `ι → κ` with prescribed fiber
  cardinalities summing to `Fintype.card ι`.
* `Function.Injective.existsUnique_monovary_card_fiber` and
  `Function.Injective.existsUnique_antivary_card_fiber`: existence and uniqueness of maps
  `b : ι → κ` monovarying or antivarying with an injective `e : ι → β` and having prescribed fiber
  cardinalities.
* `Fintype.exists_monovary_card_fiber`: existence of a map `b : n → ι` monovarying with an
  arbitrary (not necessarily injective) score map `e : n → α` and having prescribed fiber
  cardinalities.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/Lib/LocalGL/Iwahori/SortedExponents.lean`
(`New.exists_monovary_card_fiber`), generalized from equivalences `e : n ≃ Fin N` and `Fin r` to
arbitrary finite linear orders `ι`, `κ` and injective maps `e : ι → β`, and strengthened from
existence to existence and uniqueness.
-/

public section

open Finset

section Fibers

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {f g : ι → α}

/-- If two maps on a finite type take every value other than `c` equally often, then they also
take the value `c` equally often. -/
theorem Finset.card_filter_eq_of_forall_ne {c : α} (h : ∀ a ≠ c, #{i | f i = a} = #{i | g i = a}) :
    #{i | f i = c} = #{i | g i = c} := by
  set s := (univ.image f ∪ univ.image g).erase c
  -- The indices where a map is not `c` are counted fiberwise over the values in `s`.
  have hne (u : ι → α) (hu : ∀ i, u i ≠ c → u i ∈ s) :
      #{i | u i ≠ c} = ∑ a ∈ s, #{i | u i = a} := by
    rw [card_eq_sum_card_fiberwise fun i hi ↦ hu i (mem_filter.1 hi).2]
    refine sum_congr rfl fun a ha ↦ congrArg card ?_
    ext i
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hi ↦ hi ▸ ne_of_mem_erase ha
  have hf := hne f fun i hi ↦ mem_erase.2 ⟨hi, mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩
  have hg := hne g fun i hi ↦ mem_erase.2 ⟨hi, mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩
  have hsum : ∑ a ∈ s, #{i | f i = a} = ∑ a ∈ s, #{i | g i = a} :=
    sum_congr rfl fun a ha ↦ h a (ne_of_mem_erase ha)
  have hf' := card_filter_add_card_filter_not (s := univ) (fun i ↦ f i = c)
  have hg' := card_filter_add_card_filter_not (s := univ) (fun i ↦ g i = c)
  simp only [ne_eq] at hf hg
  omega

end Fibers

section Uniqueness

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] [PartialOrder α] [DecidableEq α] {f g : ι → α}

/-- Two monotone maps on a finite linear order in which every value occurs equally often are
equal. -/
theorem Monotone.eq_of_card_filter_eq (hf : Monotone f) (hg : Monotone g)
    (h : ∀ a, #{i | f i = a} = #{i | g i = a}) : f = g := by
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  have hcomp : f ∘ e = g ∘ e := by
    refine List.ofFn_injective ((List.perm_iff_count.2 fun a ↦ ?_).eq_of_sortedLE
      (hf.comp e.monotone).sortedLE_ofFn (hg.comp e.monotone).sortedLE_ofFn)
    have hre (u : ι → α) : #{k | (u ∘ e) k = a} = #{i | u i = a} := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivOfSubtype (p := (u · = a)) e.toEquiv)
    rw [List.count_ofFn, List.count_ofFn, hre f, hre g, h]
  funext i
  simpa using congrFun hcomp (e.symm i)

/-- Two antitone maps on a finite linear order in which every value occurs equally often are
equal. -/
theorem Antitone.eq_of_card_filter_eq (hf : Antitone f) (hg : Antitone g)
    (h : ∀ a, #{i | f i = a} = #{i | g i = a}) : f = g := by
  have hcomp : OrderDual.toDual ∘ f = OrderDual.toDual ∘ g :=
    Monotone.eq_of_card_filter_eq (monotone_toDual_comp_iff.2 hf) (monotone_toDual_comp_iff.2 hg)
      fun a ↦ by
        simpa [Function.comp_apply, ← Equiv.eq_symm_apply] using
          h (OrderDual.ofDual a)
  funext i
  exact OrderDual.toDual.injective (congrFun hcomp i)

end Uniqueness

namespace TauCeti

/-- For finite linear orders `ι` and `κ` and prescribed fiber sizes `m : κ → ℕ` summing to
`Fintype.card ι`, there is a unique monotone map `b : ι → κ` with `#{i : ι | b i = a} = m a`
for every `a : κ`. -/
theorem existsUnique_monotone_card_fiber {ι κ : Type*} [LinearOrder ι] [Fintype ι]
    [LinearOrder κ] [Fintype κ] {m : κ → ℕ} (hm : ∑ a : κ, m a = Fintype.card ι) :
    ∃! b : ι → κ, Monotone b ∧ ∀ a : κ, #{i : ι | b i = a} = m a := by
  let e : ι ≃o Fin (Fintype.card ι) := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  let u : Fin (Fintype.card ι) ≃ Σ a : κ, Fin (m a) :=
    Fintype.equivOfCardEq (by simp [hm])
  let τ : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort (Sigma.fst ∘ u)
  let b : ι → κ := Sigma.fst ∘ u ∘ τ ∘ e
  have hb : Monotone b := (Tuple.monotone_sort (Sigma.fst ∘ u)).comp e.monotone
  have hcard_b (a : κ) : #{i : ι | b i = a} = m a := by
    have hfiber : {i : ι // b i = a} ≃ Fin (m a) :=
      (Equiv.subtypeEquivOfSubtype (e.toEquiv.trans (τ.trans u))).trans (.sigmaSubtype a)
    rw [← Fintype.card_subtype]
    simpa using Fintype.card_congr hfiber
  refine ⟨b, ⟨hb, hcard_b⟩, ?_⟩
  rintro b' ⟨hb', hcard'⟩
  exact hb'.eq_of_card_filter_eq hb fun a ↦ (hcard' a).trans (hcard_b a).symm

/-- Antitone dual of `TauCeti.existsUnique_monotone_card_fiber`. -/
theorem existsUnique_antitone_card_fiber {ι κ : Type*} [LinearOrder ι] [Fintype ι]
    [LinearOrder κ] [Fintype κ] {m : κ → ℕ} (hm : ∑ a : κ, m a = Fintype.card ι) :
    ∃! b : ι → κ, Antitone b ∧ ∀ a : κ, #{i : ι | b i = a} = m a := by
  have hm' : ∑ a : κᵒᵈ, m (OrderDual.ofDual a) = Fintype.card ι :=
    (Fintype.sum_equiv OrderDual.ofDual _ _ fun _ ↦ rfl).trans hm
  obtain ⟨b, ⟨hb, hcard⟩, huniq⟩ :=
    existsUnique_monotone_card_fiber (ι := ι) (κ := κᵒᵈ) (m := m ∘ OrderDual.ofDual) hm'
  refine ⟨OrderDual.ofDual ∘ b, ⟨fun _ _ hij ↦ OrderDual.ofDual_le_ofDual.2 (hb hij), fun a ↦ ?_⟩,
    ?_⟩
  · simpa [Function.comp_apply, ← Equiv.eq_symm_apply] using hcard (OrderDual.toDual a)
  · rintro b' ⟨hb', hcard'⟩
    have h : OrderDual.toDual ∘ b' = b := huniq (OrderDual.toDual ∘ b')
      ⟨monotone_toDual_comp_iff.2 hb', fun a ↦ by
        simpa [Function.comp_apply, ← Equiv.eq_symm_apply] using
          hcard' (OrderDual.ofDual a)⟩
    exact congrArg (OrderDual.ofDual ∘ ·) h

end TauCeti

namespace Function.Injective

/-- Given a finite type `ι`, an injective map `e : ι → β` into a linear order `β`, a finite linear
order `κ`, and fiber sizes `m : κ → ℕ` summing to `Fintype.card ι`, there is a unique map
`b : ι → κ` monovarying with `e` (`Monovary e b`) such that `#{i : ι | b i = a} = m a` for every
`a : κ`. -/
theorem existsUnique_monovary_card_fiber {ι β κ : Type*} [Fintype ι] [LinearOrder β]
    [LinearOrder κ] [Fintype κ] {e : ι → β} (he : Function.Injective e) {m : κ → ℕ}
    (hm : ∑ a : κ, m a = Fintype.card ι) :
    ∃! b : ι → κ, Monovary e b ∧ ∀ a : κ, #{i : ι | b i = a} = m a := by
  let : LinearOrder ι := LinearOrder.lift' e he
  -- Under `LinearOrder.lift' e he`, `i < j` is definitionally `e i < e j`, so `Monovary e b`
  -- coincides with `∀ ⦃i j⦄, i < j → b i ≤ b j` (`Monotone b` via `monovary_comm`).
  have hiff (b : ι → κ) : Monovary e b ↔ Monotone b :=
    monovary_comm.trans monotone_iff_forall_lt.symm
  simpa only [hiff] using TauCeti.existsUnique_monotone_card_fiber (ι := ι) (κ := κ) hm

/-- Antivary dual of `Function.Injective.existsUnique_monovary_card_fiber`. -/
theorem existsUnique_antivary_card_fiber {ι β κ : Type*} [Fintype ι] [LinearOrder β]
    [LinearOrder κ] [Fintype κ] {e : ι → β} (he : Function.Injective e) {m : κ → ℕ}
    (hm : ∑ a : κ, m a = Fintype.card ι) :
    ∃! b : ι → κ, Antivary e b ∧ ∀ a : κ, #{i : ι | b i = a} = m a := by
  let : LinearOrder ι := LinearOrder.lift' e he
  -- Under `LinearOrder.lift' e he`, `i < j` is definitionally `e i < e j`, so `Antivary e b`
  -- coincides with `∀ ⦃i j⦄, i < j → b j ≤ b i` (`Antitone b` via `antivary_comm`).
  have hiff (b : ι → κ) : Antivary e b ↔ Antitone b :=
    antivary_comm.trans antitone_iff_forall_lt.symm
  simpa only [hiff] using TauCeti.existsUnique_antitone_card_fiber (ι := ι) (κ := κ) hm

end Function.Injective

namespace Fintype

/-- For any function `e : n → α` from a finite type into a linear order `α`, and prescribed fiber
sizes `m : ι → ℕ` summing to `Fintype.card n`, there exists a map `b : n → ι` with `Monovary e b`
whose fiber over each `a : ι` has cardinality `#{i : n | b i = a} = m a`. -/
theorem exists_monovary_card_fiber {n α ι : Type*} [Fintype n] [LinearOrder α]
    [Fintype ι] [LinearOrder ι] (e : n → α) {m : ι → ℕ}
    (hm : ∑ a : ι, m a = Fintype.card n) :
    ∃ b : n → ι, Monovary e b ∧ ∀ a : ι, #{i : n | b i = a} = m a := by
  let f : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let g : Fin (Fintype.card n) ≃ n := (Tuple.sort (e ∘ f)).trans f
  have hg : Monotone (e ∘ g) := Tuple.monotone_sort (e ∘ f)
  obtain ⟨b₀, hb₀, hcard⟩ :=
    (TauCeti.existsUnique_monotone_card_fiber (ι := Fin (Fintype.card n))
      (by simpa using hm)).exists
  refine ⟨b₀ ∘ g.symm, ?_, fun a ↦ ?_⟩
  · simpa [Function.comp_def] using (hg.monovary hb₀).comp_right g.symm
  · exact (Fintype.card_subtype _).symm.trans
      ((Fintype.card_congr (Equiv.subtypeEquiv g.symm fun _ ↦ Iff.rfl)).trans
        ((Fintype.card_subtype _).trans (hcard a)))

end Fintype
