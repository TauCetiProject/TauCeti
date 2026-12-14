/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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
  -- Apply `Finset.card_shatterer_le_sum_vcDim` to the family `ℬ` of the members of `𝒜` seen as
  -- subsets of the finite type `↥A`, and carry shattered sets between `α` and `↥A`.
  set ℬ : Finset (Finset A) := 𝒜.image fun t ↦ t.subtype (· ∈ A)
  have hsub {s : Finset α} (hs : 𝒜.Shatters s) :
      (s.subtype (· ∈ A)).map (Function.Embedding.subtype _) = s := by
    obtain ⟨t, ht, hst⟩ := hs.exists_superset
    exact subtype_map_of_mem fun x hx ↦ h t ht (hst hx)
  have h𝒜ℬ {s : Finset α} (hs : 𝒜.Shatters s) : ℬ.Shatters (s.subtype (· ∈ A)) := by
    intro t ht
    obtain ⟨u, hu, hsu⟩ := @hs (t.map (Function.Embedding.subtype _))
      (by rw [← hsub hs]; exact map_subset_map.2 ht)
    refine ⟨u.subtype (· ∈ A), mem_image_of_mem _ hu,
      map_injective (Function.Embedding.subtype _) ?_⟩
    rw [map_inter, hsub hs, subtype_map_of_mem (h u hu), hsu]
  have hℬ𝒜 {s : Finset A} (hs : ℬ.Shatters s) :
      𝒜.Shatters (s.map (Function.Embedding.subtype _)) := by
    intro t ht
    have htA : (t.subtype (· ∈ A)).map (Function.Embedding.subtype _) = t :=
      subtype_map_of_mem fun x hx ↦ by
        obtain ⟨y, -, rfl⟩ := mem_map.1 (ht hx)
        exact y.property
    obtain ⟨u', hu', hsu⟩ := @hs (t.subtype (· ∈ A)) (map_subset_map.1 (by rwa [htA]))
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hu'
    refine ⟨u, hu, ?_⟩
    rw [← subtype_map_of_mem (h u hu), ← map_inter, hsu, htA]
  have hvc : ℬ.vcDim ≤ 𝒜.vcDim := vcDim_le_iff.2 fun s hs ↦
    (card_map (Function.Embedding.subtype _)).symm.trans_le (hℬ𝒜 hs).card_le_vcDim
  calc #𝒜.shatterer ≤ #ℬ.shatterer :=
        card_le_card_of_injOn (·.subtype (· ∈ A))
          (fun s hs ↦ mem_shatterer.2 (h𝒜ℬ (mem_shatterer.1 hs)))
          (fun s hs t ht hst ↦ (hsub (mem_shatterer.1 hs)).symm.trans
            ((congrArg (map (Function.Embedding.subtype _)) hst).trans (hsub (mem_shatterer.1 ht))))
    _ ≤ ∑ k ∈ Iic ℬ.vcDim, (Fintype.card A).choose k := card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Iic 𝒜.vcDim, (#A).choose k := by
      rw [Fintype.card_coe]
      exact sum_le_sum_of_subset (Iic_subset_Iic.2 hvc)

end Finset
