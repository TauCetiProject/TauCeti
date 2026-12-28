/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Shelling.Basic
public import Mathlib.Order.Prod.Lex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Link
import TauCeti.AlgebraicTopology.SimplicialComplex.Shelling.Link

/-!
# Joins of shellable complexes

The facets of a join are the disjoint unions of a facet of each factor. Shellings of the two
factors give a shelling of the join, in the lexicographic order of the pairs of facets. Conversely
each factor is the link in the join of a facet of the other factor, and links of shellable
complexes are shellable. So the join of two nonvoid complexes is shellable exactly when both
factors are.

## Main statements

* `PreAbstractSimplicialComplex.IsShelling.join`: the lexicographic shelling of a join.
* `PreAbstractSimplicialComplex.isShellable_join_iff`: a join of nonvoid complexes is shellable if
  and only if both factors are, and then the dimension is `m + n + 1`.

## References

* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226v2, Theorem 3.1.6.
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {α β κ μ : Type*} [DecidableEq α] [DecidableEq β] [LinearOrder κ] [LinearOrder μ]
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {d m n : ℕ}

private theorem disjSum_inter_disjSum (s s' : Finset α) (t t' : Finset β) :
    s.disjSum t ∩ s'.disjSum t' = (s ∩ s').disjSum (t ∩ t') := by
  rw [eq_disjSum_iff, toLeft_inter, toRight_inter]
  simp

/-- The disjoint unions of a facet of `K` and a facet of `L`, in the lexicographic order of a
shelling of `K` and a shelling of `L`, form a shelling of the join. -/
theorem IsShelling.join [Nonempty κ] [Nonempty μ] {F : κ → Finset α} {G : μ → Finset β}
    (hF : IsShelling K m F) (hG : IsShelling L n G) :
    IsShelling (join K L) (m + n + 1)
      fun p : κ ×ₗ μ => (F (ofLex p).1).disjSum (G (ofLex p).2) where
  mem p := disjSum_mem_join (hF.mem _) (hG.mem _)
  card_eq p := by
    rw [card_disjSum, hF.card_eq, hG.card_eq]
    omega
  exists_subset σ hσ := by
    obtain ⟨-, hl, hr⟩ := mem_join_iff.mp hσ
    obtain ⟨i, hi⟩ : ∃ i, σ.toLeft ⊆ F i := hl.elim
      (fun h => ⟨Classical.arbitrary κ, h ▸ empty_subset _⟩) (hF.exists_subset _)
    obtain ⟨j, hj⟩ : ∃ j, σ.toRight ⊆ G j := hr.elim
      (fun h => ⟨Classical.arbitrary μ, h ▸ empty_subset _⟩) (hG.exists_subset _)
    exact ⟨toLex (i, j), subset_disjSum.mpr ⟨hi, hj⟩⟩
  exists_card_inter_eq p q hpq := by
    simp only [disjSum_inter_disjSum, card_disjSum]
    rcases Prod.Lex.lt_iff.mp hpq with hlt | ⟨-, hlt⟩
    · -- Change the first facet and keep the second one.
      obtain ⟨k, hk, hsub, hcard⟩ := hF.exists_card_inter_eq hlt
      refine ⟨toLex (k, (ofLex q).2), Prod.Lex.lt_iff.mpr (Or.inl hk),
        disjSum_mono hsub inter_subset_right, ?_⟩
      simp only [ofLex_toLex, inter_self, hcard, hG.card_eq]
      omega
    · obtain ⟨k, hk, hsub, hcard⟩ := hG.exists_card_inter_eq hlt
      refine ⟨toLex ((ofLex q).1, k), Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hk⟩),
        disjSum_mono inter_subset_right hsub, ?_⟩
      simp only [ofLex_toLex, inter_self, hcard, hF.card_eq]
      omega

/-- A nonvoid complex has a nonempty shelling. -/
private theorem IsShelling.nonempty {F : κ → Finset α} (hF : IsShelling K d F) (hK : K ≠ ⊥) :
    Nonempty κ := by
  obtain ⟨σ, hσ, -⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hK)
  exact ⟨(hF.exists_subset σ hσ).choose⟩

/-- The join of two nonvoid shellable complexes is shellable. -/
theorem IsShellable.join (hKm : IsShellable K m) (hLn : IsShellable L n) (hK : K ≠ ⊥)
    (hL : L ≠ ⊥) : IsShellable (join K L) (m + n + 1) := by
  obtain ⟨s, F, hF⟩ := isShellable_iff.mp hKm
  obtain ⟨t, G, hG⟩ := isShellable_iff.mp hLn
  have := hF.nonempty hK
  have := hG.nonempty hL
  exact (hF.join hG).isShellable

/-- If the join of `K` and `L` is shellable, so is `K`: it is the link of a facet `t` of `L`. -/
private theorem IsShellable.of_join (h : IsShellable (PreAbstractSimplicialComplex.join K L) d)
    {s : Finset α} {t : Finset β} (hs : s ∈ K) (ht : t ∈ L) (hcard : #s + #t = d + 1) :
    IsShellable K (d - #t) := by
  -- The face `t` is a facet of `L`, because `s ∪ t` is a facet of the join.
  have hbot : PreAbstractSimplicialComplex.link L t = ⊥ := by
    refine eq_bot_iff.mpr fun ρ hρ => ?_
    obtain ⟨hne, hdis, hρt⟩ := mem_link_nonempty.mp hρ
    have hle := h.isPure.card_le (disjSum_mem_join hs hρt)
    rw [card_disjSum, card_union_of_disjoint hdis] at hle
    have := hne.card_pos
    omega
  have hlink := h.link ((∅ : Finset α).disjSum t)
  rwa [link_join (Or.inl rfl) (Or.inr ht), link_empty, hbot, join_bot,
    isShellable_map_iff Sum.inl_injective, card_disjSum, card_empty, zero_add] at hlink

/-- **Joins of shellable complexes.** The join of two nonvoid complexes is shellable if and only if
both factors are shellable, and the dimensions then add up to one less than that of the join. For
a void factor the join is the other factor. -/
theorem isShellable_join_iff (hK : K ≠ ⊥) (hL : L ≠ ⊥) :
    IsShellable (join K L) d ↔ ∃ m n, d = m + n + 1 ∧ IsShellable K m ∧ IsShellable L n := by
  constructor
  · intro h
    obtain ⟨s₀, hs₀, -⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hK)
    obtain ⟨t₀, ht₀, -⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hL)
    -- A facet of the join that meets both sides is the union of a facet of each factor.
    obtain ⟨σ, hσ, hsub, hcard⟩ := h.isPure.exists_coface (disjSum_mem_join hs₀ ht₀)
    obtain ⟨hsub₁, hsub₂⟩ := disjSum_subset.mp hsub
    have hne₁ := (K.isRelLowerSet_faces hs₀).1.mono hsub₁
    have hne₂ := (L.isRelLowerSet_faces ht₀).1.mono hsub₂
    obtain ⟨-, hl, hr⟩ := mem_join_iff.mp hσ
    have hs := hl.resolve_left hne₁.ne_empty
    have ht := hr.resolve_left hne₂.ne_empty
    have hsum : #σ.toLeft + #σ.toRight = d + 1 := card_toLeft_add_card_toRight.trans hcard
    have hpos₁ := hne₁.card_pos
    have hpos₂ := hne₂.card_pos
    refine ⟨d - #σ.toRight, d - #σ.toLeft, by omega, h.of_join hs ht hsum, ?_⟩
    rw [← isShellable_map_iff Sum.swap_leftInverse.injective, map_join_swap] at h
    exact h.of_join ht hs (by omega)
  · rintro ⟨m, n, rfl, hKm, hLn⟩
    exact hKm.join hLn hK hL

end PreAbstractSimplicialComplex
