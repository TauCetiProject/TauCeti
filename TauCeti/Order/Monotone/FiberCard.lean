/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Monotone.Monovary
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Sigma
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Monotone maps with prescribed fiber cardinalities

On a finite linear order `ι`, a monotone (or antitone) map `b : ι → κ` into any partial order `κ`
with decidable equality is uniquely determined by the cardinalities `#{i : ι | b i = a}` of its
fibers (`TauCeti.eq_of_monotone_of_card_fiber_eq`, `TauCeti.eq_of_antitone_of_card_fiber_eq`),
lifting `Monotone.eq_of_card_filter_eq` from `Fin n` to arbitrary finite linear orders.

Conversely, when `κ` is a finite linear order, every family of natural numbers `m : κ → ℕ` summing
to `Fintype.card ι` arises as the fiber cardinalities of a unique monotone map
(`TauCeti.existsUnique_monotone_card_fiber`) and a unique antitone map
(`TauCeti.existsUnique_antitone_card_fiber`). Transporting the linear order along an injective map
`e : ι → β` into a linear order `β` yields the `Monovary` and `Antivary` counterparts
(`TauCeti.existsUnique_monovary_card_fiber`, `TauCeti.existsUnique_antivary_card_fiber`).

## Main results

* `TauCeti.eq_of_monotone_of_card_fiber_eq` and `TauCeti.eq_of_antitone_of_card_fiber_eq`: two
  monotone (resp. antitone) maps `ι → κ` on a finite linear order with identical fiber
  cardinalities are equal.
* `TauCeti.existsUnique_monotone_card_fiber` and `TauCeti.existsUnique_antitone_card_fiber`:
  existence and uniqueness of a monotone (resp. antitone) map `ι → κ` with prescribed fiber
  cardinalities summing to `Fintype.card ι`.
* `TauCeti.existsUnique_monovary_card_fiber` and `TauCeti.existsUnique_antivary_card_fiber`:
  existence and uniqueness of maps `b : ι → κ` monovarying or antivarying with an injective
  `e : ι → β` and having prescribed fiber cardinalities.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/Lib/LocalGL/Iwahori/SortedExponents.lean`
(`New.exists_monovary_card_fiber`), generalized from equivalences `e : n ≃ Fin N` and `Fin r` to
arbitrary finite linear orders `ι`, `κ` and injective maps `e : ι → β`, and strengthened from
existence to existence and uniqueness.
-/

public section

namespace TauCeti

open Finset

/-- Two monotone maps from a finite linear order `ι` to a partial order `κ` with the same fiber
cardinalities are equal. -/
theorem eq_of_monotone_of_card_fiber_eq {ι κ : Type*} [LinearOrder ι] [Fintype ι]
    [PartialOrder κ] [DecidableEq κ] {b₁ b₂ : ι → κ} (hb₁ : Monotone b₁) (hb₂ : Monotone b₂)
    (hcard : ∀ a : κ, #{i : ι | b₁ i = a} = #{i : ι | b₂ i = a}) :
    b₁ = b₂ := by
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  have hcomp : b₁ ∘ e = b₂ ∘ e :=
    (hb₁.comp e.monotone).eq_of_card_filter_eq (hb₂.comp e.monotone) fun a ↦ by
      have hre (b : ι → κ) : #{k | (b ∘ e) k = a} = #{i | b i = a} := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact Fintype.card_congr (Equiv.subtypeEquivOfSubtype (p := (b · = a)) e.toEquiv)
      rw [hre b₁, hre b₂, hcard a]
  funext i
  simpa using congrFun hcomp (e.symm i)

/-- Two antitone maps from a finite linear order `ι` to a partial order `κ` with the same fiber
cardinalities are equal. -/
theorem eq_of_antitone_of_card_fiber_eq {ι κ : Type*} [LinearOrder ι] [Fintype ι]
    [PartialOrder κ] [DecidableEq κ] {b₁ b₂ : ι → κ} (hb₁ : Antitone b₁) (hb₂ : Antitone b₂)
    (hcard : ∀ a : κ, #{i : ι | b₁ i = a} = #{i : ι | b₂ i = a}) :
    b₁ = b₂ :=
  eq_of_monotone_of_card_fiber_eq (κ := κᵒᵈ) hb₁ hb₂ hcard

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
  have hcard_b (a : κ) : #{i : ι | b i = a} = m a := by
    have hfiber : {i : ι // b i = a} ≃ Fin (m a) :=
      (Equiv.subtypeEquivOfSubtype (e.toEquiv.trans (τ.trans u))).trans (.sigmaSubtype a)
    rw [← Fintype.card_subtype]
    simpa using Fintype.card_congr hfiber
  refine ⟨b, ⟨(Tuple.monotone_sort (Sigma.fst ∘ u)).comp e.monotone, hcard_b⟩, ?_⟩
  rintro b' ⟨hb', hcard'⟩
  exact eq_of_monotone_of_card_fiber_eq hb'
    ((Tuple.monotone_sort (Sigma.fst ∘ u)).comp e.monotone) fun a ↦
    (hcard' a).trans (hcard_b a).symm

/-- Antitone dual of `TauCeti.existsUnique_monotone_card_fiber`. -/
theorem existsUnique_antitone_card_fiber {ι κ : Type*} [LinearOrder ι] [Fintype ι]
    [LinearOrder κ] [Fintype κ] {m : κ → ℕ} (hm : ∑ a : κ, m a = Fintype.card ι) :
    ∃! b : ι → κ, Antitone b ∧ ∀ a : κ, #{i : ι | b i = a} = m a := by
  have hm' : ∑ a : κᵒᵈ, m (OrderDual.ofDual a) = Fintype.card ι :=
    (Fintype.sum_equiv OrderDual.ofDual _ _ fun _ ↦ rfl).trans hm
  obtain ⟨b, ⟨hb, hcard⟩, huniq⟩ :=
    existsUnique_monotone_card_fiber (ι := ι) (κ := κᵒᵈ) (m := m ∘ OrderDual.ofDual) hm'
  refine ⟨OrderDual.ofDual ∘ b, ⟨hb, fun a ↦ hcard (OrderDual.toDual a)⟩, ?_⟩
  rintro b' ⟨hb', hcard'⟩
  have h : OrderDual.toDual ∘ b' = b := huniq (OrderDual.toDual ∘ b') ⟨hb', fun a ↦ hcard' _⟩
  exact congrArg (OrderDual.ofDual ∘ ·) h

/-- Given a finite type `ι`, an injective map `e : ι → β` into a linear order `β`, a finite linear
order `κ`, and fiber sizes `m : κ → ℕ` summing to `Fintype.card ι`, there is a unique map
`b : ι → κ` monovarying with `e` (`Monovary e b`) such that `#{i : ι | b i = a} = m a` for every
`a : κ`. -/
theorem existsUnique_monovary_card_fiber {ι β κ : Type*} [Fintype ι] [LinearOrder β]
    [LinearOrder κ] [Fintype κ] {e : ι → β} (he : Function.Injective e) {m : κ → ℕ}
    (hm : ∑ a : κ, m a = Fintype.card ι) :
    ∃! b : ι → κ, Monovary e b ∧ ∀ a : κ, #{i : ι | b i = a} = m a := by
  let : LinearOrder ι := LinearOrder.lift' e he
  have hiff (b : ι → κ) : Monovary e b ↔ Monotone b :=
    monovary_comm.trans monotone_iff_forall_lt.symm
  simpa only [hiff] using existsUnique_monotone_card_fiber (ι := ι) (κ := κ) hm

/-- Antivary dual of `TauCeti.existsUnique_monovary_card_fiber`. -/
theorem existsUnique_antivary_card_fiber {ι β κ : Type*} [Fintype ι] [LinearOrder β]
    [LinearOrder κ] [Fintype κ] {e : ι → β} (he : Function.Injective e) {m : κ → ℕ}
    (hm : ∑ a : κ, m a = Fintype.card ι) :
    ∃! b : ι → κ, Antivary e b ∧ ∀ a : κ, #{i : ι | b i = a} = m a := by
  have hm' : ∑ a : κᵒᵈ, m (OrderDual.ofDual a) = Fintype.card ι :=
    (Fintype.sum_equiv OrderDual.ofDual _ _ fun _ ↦ rfl).trans hm
  obtain ⟨b, ⟨hb, hcard⟩, huniq⟩ :=
    existsUnique_monovary_card_fiber (ι := ι) (κ := κᵒᵈ) he (m := m ∘ OrderDual.ofDual) hm'
  refine ⟨OrderDual.ofDual ∘ b, ⟨monovary_toDual_right.1 hb, fun a ↦ hcard (OrderDual.toDual a)⟩,
    ?_⟩
  rintro b' ⟨hb', hcard'⟩
  have h : OrderDual.toDual ∘ b' = b :=
    huniq (OrderDual.toDual ∘ b') ⟨monovary_toDual_right.2 hb', fun a ↦ hcard' _⟩
  exact congrArg (OrderDual.ofDual ∘ ·) h

end TauCeti
