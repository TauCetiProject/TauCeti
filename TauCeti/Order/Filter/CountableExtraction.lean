/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Order.Filter.Cofinite

/-!
# Subsequences realizing countably many filter limits

A filter `l` on `ℕ` whose intersection with the cofinite filter is nontrivial admits a strictly
increasing sequence eventually belonging to each of countably many prescribed members. Consequently,
countably many limits along `l` into countably generated filters hold along one subsequence.

These statements apply in particular to nonprincipal ultrafilters, allowing a construction of
countably many limits by compactness to be realized along a single subsequence.
The extraction mechanism is Mathlib's `Filter.subseq_tendsto_of_neBot`.
-/

public section

open Filter Set

namespace Filter

variable {l : Filter ℕ}

/-- Countably many members of a filter on `ℕ` whose intersection with cofinite is nontrivial
contain the tail of one strictly increasing sequence. -/
theorem exists_strictMono_forall_eventually_mem (hl : (l ⊓ cofinite).NeBot)
    {ι : Type*} [Countable ι] {T : ι → Set ℕ} (hT : ∀ m, T m ∈ l) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, ∀ᶠ j in atTop, φ j ∈ T m := by
  let L : Filter ℕ := ⨅ m, 𝓟 (T m)
  have : L.IsCountablyGenerated := isCountablyGenerated_seq T
  have hlL : l ≤ L := le_iInf fun m ↦ le_principal_iff.2 (hT m)
  have : (L ⊓ map id atTop).NeBot := by
    simpa [Nat.cofinite_eq_atTop] using hl.mono (inf_le_inf_right cofinite hlL)
  obtain ⟨φ, hφ, hφL⟩ := subseq_tendsto_of_neBot this
  exact ⟨φ, hφ, fun m ↦ hφL (mem_iInf_of_mem m (mem_principal_self _))⟩

/-- Countably many limits along a filter on `ℕ` whose intersection with cofinite is nontrivial,
into countably generated filters, hold along one strictly increasing sequence. -/
theorem exists_strictMono_forall_tendsto (hl : (l ⊓ cofinite).NeBot)
    {ι : Type*} [Countable ι] {α : ι → Type*} {u : ∀ m, ℕ → α m} {L : ∀ m, Filter (α m)}
    [∀ m, (L m).IsCountablyGenerated] (h : ∀ m, Tendsto (u m) l (L m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, Tendsto (u m ∘ φ) atTop (L m) := by
  choose B hB using fun m ↦ (L m).exists_antitone_basis
  obtain ⟨φ, hφ, hmem⟩ := exists_strictMono_forall_eventually_mem hl
    (T := fun p : ι × ℕ ↦ u p.1 ⁻¹' B p.1 p.2) fun p ↦ h p.1 ((hB p.1).mem p.2)
  exact ⟨φ, hφ, fun m ↦ (hB m).tendsto_right_iff.2 fun k _ ↦ hmem (m, k)⟩

end Filter
