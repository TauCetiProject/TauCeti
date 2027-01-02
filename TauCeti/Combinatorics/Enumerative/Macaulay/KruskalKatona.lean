/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Squarefree
import TauCeti.Combinatorics.Enumerative.Macaulay.ClementsLindstrom
import TauCeti.Data.Finsupp.Multiset

/-!
# The Kruskal–Katona theorem for upper shadows

Order the `d`-element subsets of a finite linearly ordered set `α` lexicographically: of two such
sets, the one that contains the smallest element lying in only one of them comes first. Among the
families of `d`-element sets of a given size, those that consist of the first sets in this order
have the smallest upper shadow. This is the Kruskal–Katona theorem for upper shadows. It is the case
of the Clements–Lindström theorem in which all bounds on the exponents are `2`, because the
monomials below these bounds are the squarefree ones, which correspond to the subsets of the
variables (`TauCeti.boxMonomials_two`).

Mathlib proves the theorem for lower shadows and initial segments of the colexicographic order
(`Finset.kruskal_katona`). Taking complements exchanges the two shadows
(`Finset.upShadow_compls`), and it takes the lexicographic order to the colexicographic order for
the reversed order on `α`. So the two families of extremal sets correspond
(`TauCeti.isLexSegment_two_image_iff_isInitSeg`).

## Main result

* `TauCeti.IsLexSegment.card_upShadow_le`: the Kruskal–Katona theorem for upper shadows.

## References

* G. F. Clements and B. Lindström, *A generalization of a combinatorial theorem of Macaulay*,
  J. Combinatorial Theory 7 (1969), 230–238.
* J. Mermin and I. Peeva, *Hilbert functions and lex ideals*, J. Algebra 313 (2007), Introduction.
-/

public section

open Finset Finsupp
open scoped FinsetFamily

namespace TauCeti

variable {α : Type*} [Fintype α] [LinearOrder α] {d : ℕ} {𝒜 𝒞 : Finset (Finset α)}

/-- The **Kruskal–Katona theorem** for upper shadows. Among the families of `d`-element sets, a lex
segment `𝒞` has the smallest upper shadow: it has at most as many members as that of any family `𝒜`
of `d`-element sets with at least as many members as `𝒞`. The lex segments are described in terms
of sets by `TauCeti.isLexSegment_two_image_iff`, and in terms of Mathlib's colexicographic initial
segments by `TauCeti.isLexSegment_two_image_iff_isInitSeg`. -/
theorem IsLexSegment.card_upShadow_le
    (h𝒞 : IsLexSegment 2 d (𝒞.image fun s ↦ ∑ i ∈ s, single i 1))
    (h𝒜 : (𝒜 : Set (Finset α)).Sized d) (hcard : #𝒞 ≤ #𝒜) : #(∂⁺ 𝒞) ≤ #(∂⁺ 𝒜) := by
  have hinj := sum_single_one_injective (ι := α) (R := ℕ)
  have h := h𝒞.card_filter_monomialUpShadow_le (A := 𝒜.image fun s ↦ ∑ i ∈ s, single i 1)
    (monotone_const.monotoneOn _)
    (by rw [boxMonomials_two, coe_image]; exact Set.image_mono fun _ hs ↦ h𝒜 hs)
    (by rwa [card_image_of_injective _ hinj, card_image_of_injective _ hinj])
  simpa only [Pi.ofNat_apply, Nat.cast_lt_ofNat, filter_monomialUpShadow_image_sum_single_one,
    card_image_of_injective _ hinj] using h

end TauCeti
