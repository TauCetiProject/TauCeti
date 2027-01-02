/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macaulay.KruskalKatona

/-!
# Examples for the Clements–Lindström theorem

Among the sets of a given number of monomials of degree `d` whose exponents are below given bounds,
the lex segment has the smallest upper shadow below the bounds, if the bounds increase along the
variables (`TauCeti.IsLexSegment.card_filter_monomialUpShadow_le`).

* If all bounds are `2`, this is the Kruskal–Katona theorem. In a set with four elements
  `0 < 1 < 2 < 3`, the pairs `{0, 1}` and `{0, 2}` form a lex segment and are contained in three
  triples. So any two pairs are contained in at least three triples altogether.
* The condition on the bounds cannot be omitted. In two variables with bounds `3` and `2`, the lex
  segment `{X 0}` has the two products `X 0 ^ 2` and `X 0 * X 1` below the bounds, and `{X 1}` has
  only `X 0 * X 1`.

## References

* J. Mermin and I. Peeva, *Hilbert functions and lex ideals*, J. Algebra 313 (2007).
-/

public section

open Finset Finsupp TauCeti
open scoped FinsetFamily

namespace TauCeti.Examples.ClementsLindstrom

/-- The pairs `{0, 1}` and `{0, 2}` form a lex segment of the pairs in a set with four elements. So
any two pairs in such a set are contained in at least three triples altogether. -/
example {𝒜 : Finset (Finset (Fin 4))} (h𝒜 : (𝒜 : Set (Finset (Fin 4))).Sized 2) (h2 : 2 ≤ #𝒜) :
    3 ≤ #(∂⁺ 𝒜) := by
  have h : IsLexSegment 2 2 (({{0, 1}, {0, 2}} : Finset (Finset (Fin 4))).image
      fun s ↦ ∑ i ∈ s, single i 1) := by
    refine isLexSegment_two_image_iff.2 ⟨fun s hs ↦ ?_, fun s t hs ht ↦ ?_⟩
    · rcases (by simpa using hs : s = {0, 1} ∨ s = {0, 2}) with rfl | rfl <;>
        exact card_pair (by decide)
    · have hpairs : powersetCard 2 (univ : Finset (Fin 4)) =
          {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
      have ht' := hpairs ▸ mem_powersetCard_univ.2 ht
      simp only [mem_insert, mem_singleton] at hs ht'
      rcases hs with rfl | rfl <;> rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  calc
    3 = #(∂⁺ ({{0, 1}, {0, 2}} : Finset (Finset (Fin 4)))) := by decide
    _ ≤ #(∂⁺ 𝒜) := h.card_upShadow_le h𝒜 (by rw [card_pair (by decide)]; exact h2)

/-- The bounds `3` and `2` on the exponents of two variables do not increase, and the conclusion of
the Clements–Lindström theorem fails for the lex segment `{X 0}` and the set `{X 1}`. -/
example : ∃ L A : Finset (Fin 2 →₀ ℕ), IsLexSegment ![3, 2] 1 L ∧
    (A : Set (Fin 2 →₀ ℕ)) ⊆ boxMonomials ![3, 2] 1 ∧ #L = #A ∧
    #{v ∈ A.monomialUpShadow | ∀ i : Fin 2, (v i : ℕ∞) < ![3, 2] i} <
      #{v ∈ L.monomialUpShadow | ∀ i : Fin 2, (v i : ℕ∞) < ![3, 2] i} := by
  refine ⟨{single 0 1}, {single 1 1}, ⟨?_, fun u v hu hv huv ↦ ?_⟩, ?_, by simp, ?_⟩
  · simp [Fin.forall_fin_two]
  · -- `X 0` is the largest monomial of degree one
    obtain rfl := mem_singleton.1 hu
    have hle := toLex_le_toLex_single_degree (u := v) (s := 0) fun j _ ↦ Fin.zero_le j
    rw [(mem_boxMonomials.1 hv).1] at hle
    exact mem_singleton.2 (toLex_inj.1 (hle.antisymm huv))
  · simp [Fin.forall_fin_two]
  · calc
      _ ≤ #({single 1 1 + single 0 1} : Finset (Fin 2 →₀ ℕ)) := card_le_card fun v hv ↦ by
        obtain ⟨hv, hbox⟩ := mem_filter.1 hv
        obtain ⟨u, hu, i, rfl⟩ := mem_monomialUpShadow.1 hv
        obtain rfl := mem_singleton.1 hu
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
        · exact mem_singleton_self _
        · simpa [one_add_one_eq_two] using hbox 1
      _ < #({single 0 1 + single 0 1, single 0 1 + single 1 1} : Finset (Fin 2 →₀ ℕ)) := by
        rw [card_singleton, card_pair (by simp [single_left_inj])]
        exact one_lt_two
      _ ≤ _ := card_le_card fun v hv ↦ by
        rcases (by simpa using hv : v = _ ∨ v = _) with rfl | rfl <;>
          refine mem_filter.2 ⟨add_single_mem_monomialUpShadow (mem_singleton_self _) _, ?_⟩
        · simpa [Fin.forall_fin_two, one_add_one_eq_two] using
            Nat.cast_lt.2 (Nat.lt_succ_self 2)
        · simp [Fin.forall_fin_two]

end TauCeti.Examples.ClementsLindstrom
