/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Squarefree
public import Mathlib.Combinatorics.Colex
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

## Main results

* `TauCeti.IsLexSegment.card_upShadow_le`: the Kruskal–Katona theorem for upper shadows.
* `TauCeti.isLexSegment_two_image_iff_isInitSeg`: a family of sets is a lex segment if and only if
  the complements of its members form an initial segment of the colexicographic order for the
  reversed order.

## References

* G. F. Clements and B. Lindström, *A generalization of a combinatorial theorem of Macaulay*,
  J. Combinatorial Theory 7 (1969), 230–238.
* J. Mermin and I. Peeva, *Hilbert functions and lex ideals*, J. Algebra 313 (2007), Introduction.
-/

public section

open Finset Finsupp OrderDual
open scoped FinsetFamily

namespace TauCeti

variable {α : Type*} [Fintype α] [LinearOrder α] {d : ℕ} {𝒜 𝒞 : Finset (Finset α)}

/-- The **Kruskal–Katona theorem** for upper shadows. Among the families of `d`-element sets, a lex
segment `𝒞` has the smallest upper shadow: it has at most as many members as that of any family `𝒜`
of `d`-element sets with at least as many members as `𝒞`. The lex segments are described in terms
of sets by `TauCeti.isLexSegment_two_image_iff`. -/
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

/-- The squarefree monomials of a family `𝒜` of sets form a lex segment if and only if the
complements of the members of `𝒜` form an initial segment of the colexicographic order for the
reversed order on the variables. -/
theorem isLexSegment_two_image_iff_isInitSeg (hd : d ≤ Fintype.card α) :
    IsLexSegment 2 d (𝒜.image fun s ↦ ∑ i ∈ s, single i 1) ↔
      Finset.Colex.IsInitSeg (𝒜.image fun s ↦ sᶜ.map toDual.toEmbedding) (Fintype.card α - d) := by
  -- the complement of `t` precedes the complement of `s` when `t` is lexicographically larger
  have hlt (s t : Finset α) : toColex (tᶜ.map toDual.toEmbedding) <
      toColex (sᶜ.map toDual.toEmbedding) ↔ ∃ a ∈ t, a ∉ s ∧ ∀ b < a, b ∈ s ↔ b ∈ t := by
    simp only [Colex.lt_iff_exists_filter_lt, Finset.ext_iff, mem_sdiff, mem_filter,
      mem_map_equiv, toDual_symm_eq, mem_compl, OrderDual.exists, OrderDual.forall, ofDual_toDual,
      toDual_lt_toDual]
    refine exists_congr fun a ↦ ?_
    grind
  have hcard (s : Finset α) : #(sᶜ.map toDual.toEmbedding) = Fintype.card α - d ↔ #s = d := by
    rw [card_map, card_compl]
    have := s.card_le_univ
    omega
  have hinj : Function.Injective fun s : Finset α ↦ sᶜ.map toDual.toEmbedding :=
    (map_injective _).comp compl_injective
  rw [isLexSegment_two_image_iff, Finset.Colex.IsInitSeg]
  refine and_congr ?_ ⟨fun h s' t' hs' ht' ↦ ?_, fun h s t hs ht a hat has hb ↦ ?_⟩
  · simp only [Set.Sized, coe_image, Set.forall_mem_image, mem_coe, hcard]
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    obtain ⟨t, rfl⟩ : ∃ t : Finset α, tᶜ.map toDual.toEmbedding = t' :=
      ⟨(t'.map ofDual.toEmbedding)ᶜ, by ext; simp⟩
    obtain ⟨a, hat, has, hb⟩ := (hlt s t).1 ht'.1
    exact mem_image_of_mem _ (h hs ((hcard t).1 ht'.2) a hat has hb)
  · exact hinj.mem_finset_image.1
      (h (mem_image_of_mem _ hs) ⟨(hlt s t).2 ⟨a, hat, has, hb⟩, (hcard t).2 ht⟩)

end TauCeti
