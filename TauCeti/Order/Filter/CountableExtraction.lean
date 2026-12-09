/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Subsequences realizing countably many filter limits

A nontrivial filter `l` on `ℕ` finer than the cofinite filter admits a strictly increasing
sequence eventually belonging to each of countably many prescribed members. Consequently,
countably many limits along `l` into countably generated filters hold along one subsequence.
The same conclusion holds for countably many uniform limits when the target uniformities are
countably generated.

These statements apply in particular to nonprincipal ultrafilters, allowing a construction of
countably many limits by compactness to be realized along a single subsequence.
-/

public section

open Filter Set
open scoped Topology Uniformity

namespace Filter

variable {l : Filter ℕ} [l.NeBot]

/-- Countably many members of a nontrivial filter on `ℕ` finer than the cofinite filter contain the
tail of one strictly increasing sequence. -/
theorem exists_strictMono_forall_eventually_mem (hl : l ≤ cofinite)
    {ι : Type*} [Countable ι] {T : ι → Set ℕ} (hT : ∀ m, T m ∈ l) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, ∀ᶠ j in atTop, φ j ∈ T m := by
  let L : Filter ℕ := ⨅ m, 𝓟 (T m)
  have : L.IsCountablyGenerated := isCountablyGenerated_seq T
  have hlL : l ≤ L := le_iInf fun m ↦ le_principal_iff.2 (hT m)
  have : (L ⊓ map id atTop).NeBot :=
    Filter.neBot_of_le (le_inf hlL (by simpa [Nat.cofinite_eq_atTop] using hl))
  obtain ⟨φ, hφ, hφL⟩ := subseq_tendsto_of_neBot this
  exact ⟨φ, hφ, fun m ↦ hφL (mem_iInf_of_mem m (mem_principal_self _))⟩

/-- Countably many limits along a nontrivial filter on `ℕ` finer than the cofinite filter, into
countably generated filters, hold along one strictly increasing sequence. -/
theorem exists_strictMono_forall_tendsto (hl : l ≤ cofinite)
    {ι : Type*} [Countable ι] {α : ι → Type*} {u : ∀ m, ℕ → α m} {L : ∀ m, Filter (α m)}
    [∀ m, (L m).IsCountablyGenerated] (h : ∀ m, Tendsto (u m) l (L m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, Tendsto (u m ∘ φ) atTop (L m) := by
  choose B hB using fun m ↦ (L m).exists_antitone_basis
  obtain ⟨φ, hφ, hmem⟩ := exists_strictMono_forall_eventually_mem hl
    (T := fun p : ι × ℕ ↦ u p.1 ⁻¹' B p.1 p.2) fun p ↦ h p.1 ((hB p.1).mem p.2)
  exact ⟨φ, hφ, fun m ↦ (hB m).tendsto_right_iff.2 fun k _ ↦ hmem (m, k)⟩

/-- Countably many uniform limits on sets along a nontrivial filter on `ℕ` finer than the cofinite
filter hold along one strictly increasing sequence, when the uniformities of the targets are
countably generated. -/
theorem exists_strictMono_forall_tendstoUniformlyOn (hl : l ≤ cofinite)
    {ι : Type*} [Countable ι] {α β : ι → Type*} [∀ m, UniformSpace (β m)]
    [∀ m, (𝓤 (β m)).IsCountablyGenerated] {F : ∀ m, ℕ → α m → β m} {G : ∀ m, α m → β m}
    {s : ∀ m, Set (α m)} (h : ∀ m, TendstoUniformlyOn (F m) (G m) l (s m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ m, TendstoUniformlyOn (fun j ↦ F m (φ j)) (G m) atTop (s m) := by
  choose B hB using fun m ↦ (𝓤 (β m)).exists_antitone_basis
  obtain ⟨φ, hφ, hmem⟩ := exists_strictMono_forall_eventually_mem hl
    (T := fun p : ι × ℕ ↦ {i | ∀ x ∈ s p.1, (G p.1 x, F p.1 i x) ∈ B p.1 p.2})
    fun p ↦ h p.1 _ ((hB p.1).mem p.2)
  refine ⟨φ, hφ, fun m V hV ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hB m).mem_iff.1 hV
  filter_upwards [hmem (m, k)] with j hj x hx
  exact hk (hj x hx)

end Filter
