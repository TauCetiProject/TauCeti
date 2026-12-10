/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# The VC dimension of a family inside a finite set

Mathlib's Sauer-Shelah bound `Finset.card_shatterer_le_sum_vcDim` counts the sets shattered by a
family of subsets of a finite type. This file gives the bound for a family whose members all lie
in a finite set `A` of an arbitrary type, with `#A` in place of the cardinality of the type, and
the characterization of an upper bound on the VC dimension through the shattered sets.

## Main statements

* `Finset.vcDim_le_iff`: `𝒜.vcDim ≤ d` exactly when every set shattered by `𝒜` has at most `d`
  elements.
* `Finset.card_shatterer_le_sum_vcDim_of_forall_subset`: if every member of `𝒜` lies in `A`, then
  `𝒜` shatters at most `∑ i ≤ 𝒜.vcDim, (#A).choose i` sets.
-/

public section

open scoped FinsetFamily

namespace Finset

variable {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)} {A : Finset α} {d : ℕ}

/-- The VC dimension of `𝒜` is at most `d` exactly when every set shattered by `𝒜` has at most
`d` elements. -/
theorem vcDim_le_iff : 𝒜.vcDim ≤ d ↔ ∀ ⦃s⦄, 𝒜.Shatters s → #s ≤ d := by
  simp only [vcDim, Finset.sup_le_iff, mem_shatterer]

/-- The **Sauer-Shelah lemma** relative to a finite set `A` of any type: if every member of `𝒜` is
a subset of `A`, then `𝒜` shatters at most `∑ i ≤ 𝒜.vcDim, (#A).choose i` sets. Mathlib's
`Finset.card_shatterer_le_sum_vcDim` is the case `A = univ` of a finite type. -/
theorem card_shatterer_le_sum_vcDim_of_forall_subset (h : ∀ t ∈ 𝒜, t ⊆ A) :
    #𝒜.shatterer ≤ ∑ k ∈ Iic 𝒜.vcDim, (#A).choose k := by
  simp_rw [← card_powersetCard]
  refine (card_le_card fun s hs ↦ mem_biUnion.2 ⟨#s, ?_⟩).trans card_biUnion_le
  have hs := mem_shatterer.1 hs
  obtain ⟨t, ht, hst⟩ := hs.exists_superset
  exact ⟨mem_Iic.2 hs.card_le_vcDim, mem_powersetCard.2 ⟨hst.trans (h t ht), rfl⟩⟩

end Finset
