/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Finset.Sort
import TauCeti.Algebra.BigOperators.Fin

/-!
# Cutting a finite set into ordered blocks of given sizes

A finite subset `H` of a linear order, listed in increasing order, can be cut into consecutive
blocks of any prescribed sizes `s i` with `∑ i, s i ≤ #H`: subsets `D i ⊆ H` with `#(D i) = s i`
such that every element of `D i` is less than every element of `D j` for `i < j`.

## Main results

* `Finset.exists_orderedBlocks_card_eq`: the blocks exist.
-/

public section

namespace Finset

/-- **Ordered blocks of given sizes.** If `∑ i, s i ≤ #H`, then the finite set `H` has subsets
`D i` with `s i` elements such that every element of `D i` is less than every element of `D j`
whenever `i < j`. -/
theorem exists_orderedBlocks_card_eq {α : Type*} [LinearOrder α] {m : ℕ} (H : Finset α)
    (s : Fin m → ℕ) (hs : ∑ i, s i ≤ #H) :
    ∃ D : Fin m → Finset α, (∀ i, D i ⊆ H) ∧ (∀ i, #(D i) = s i) ∧
      ∀ i j, i < j → ∀ a ∈ D i, ∀ b ∈ D j, a < b := by
  -- List the pairs `⟨i, k⟩` with `k < s i` lexicographically, and send each to the element of `H`
  -- at its position.
  let f (x : (i : Fin m) × Fin (s i)) : α :=
    H.orderEmbOfFin rfl (Fin.castLE hs (finSigmaFinEquiv x))
  have hf : Function.Injective f := (H.orderEmbOfFin rfl).injective.comp
    ((Fin.castLE_injective hs).comp finSigmaFinEquiv.injective)
  refine ⟨fun i ↦ univ.image fun k ↦ f ⟨i, k⟩, fun i ↦ image_subset_iff.2 fun k _ ↦
    H.orderEmbOfFin_mem rfl _, fun i ↦ ?_, fun i j hij a ha b hb ↦ ?_⟩
  · exact (card_image_of_injective _ (hf.comp sigma_mk_injective)).trans (card_fin _)
  · obtain ⟨k, -, rfl⟩ := mem_image.1 ha
    obtain ⟨l, -, rfl⟩ := mem_image.1 hb
    exact (H.orderEmbOfFin rfl).strictMono <| (Fin.castLEOrderEmb hs).strictMono <|
      finSigmaFinEquiv_lt_of_fst_lt hij

end Finset
