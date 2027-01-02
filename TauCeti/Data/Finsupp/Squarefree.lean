/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.LexSegment
public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.SetFamily.Shadow
import TauCeti.Combinatorics.Colex
import TauCeti.Data.Finsupp.Multiset

/-!
# Squarefree monomials as sets of variables

A finite set `s` of variables has the squarefree monomial `∏ i ∈ s, X i`, whose exponent vector is
`∑ i ∈ s, single i 1`. This identifies the finite sets of variables with the monomials whose
exponents are all less than `2`. Under this identification

* the members of `TauCeti.boxMonomials 2 d` are the `d`-element sets;
* the members of `Finset.monomialUpShadow` with exponents less than `2` are the members of Mathlib's
  upper shadow `∂⁺ 𝒜 = Finset.upShadow 𝒜` of a family of sets, in which an element is added to a
  member of `𝒜`;
* the lexicographic order on monomials compares two sets by the smallest element that lies in only
  one of them, and the set that contains it is the larger one.

So statements on monomials with bounded exponents specialise to statements on families of sets. The
Clements–Lindström theorem becomes the Kruskal–Katona theorem for upper shadows, in
`TauCeti.Combinatorics.Enumerative.Macaulay.KruskalKatona`.

## Main results

* `Finsupp.sum_support_single_one_eq_iff`: a monomial is the squarefree monomial of its support if
  and only if its exponents are at most `1`.
* `Finsupp.toLex_sum_single_one_lt_iff`: the lexicographic order on squarefree monomials.
* `TauCeti.boxMonomials_two`: the monomials of degree `d` with exponents less than `2` are those of
  the `d`-element sets.
* `Finset.filter_monomialUpShadow_image_sum_single_one`: comparison of the two upper shadows.
* `TauCeti.isLexSegment_two_image_iff`: the lex segments of squarefree monomials in terms of sets.
* `TauCeti.isLexSegment_two_image_iff_isInitSeg`: a family of sets is a lex segment if and only if
  the complements of its members form an initial segment of the colexicographic order for the
  reversed order.
-/

public section

open Finset Finsupp OrderDual
open scoped FinsetFamily

namespace Finsupp

variable {σ : Type*}

/-- A monomial is the squarefree monomial of the set of its variables if and only if all its
exponents are at most `1`. -/
theorem sum_support_single_one_eq_iff {u : σ →₀ ℕ} :
    ∑ i ∈ u.support, single i 1 = u ↔ ∀ i, u i ≤ 1 := by
  classical
  simp only [Finsupp.ext_iff, finsetSum_single_one_apply, mem_support_iff]
  refine forall_congr' fun i ↦ ?_
  split_ifs <;> omega

/-- The squarefree monomial of `s` is lexicographically smaller than that of `t` if and only if `t`
has an element `a ∉ s` such that `s` and `t` have the same elements less than `a`. For a linear
order this says that the smallest element that lies in only one of the two sets lies in `t`. -/
theorem toLex_sum_single_one_lt_iff [LT σ] {R : Type*} [AddCommMonoidWithOne R]
    [PartialOrder R] [ZeroLEOneClass R] [NeZero (1 : R)] {s t : Finset σ} :
    toLex (∑ i ∈ s, single i (1 : R)) < toLex (∑ i ∈ t, single i 1) ↔
      ∃ a ∈ t, a ∉ s ∧ ∀ b < a, b ∈ s ↔ b ∈ t := by
  classical
  simp only [Lex.lt_iff, ofLex_toLex, finsetSum_single_one_apply]
  refine exists_congr fun a ↦ ?_
  have hb (b : σ) : ((if b ∈ s then (1 : R) else 0) = if b ∈ t then 1 else 0) ↔
      (b ∈ s ↔ b ∈ t) := by
    by_cases b ∈ s <;> by_cases b ∈ t <;> simp_all
  have ha : ((if a ∈ s then (1 : R) else 0) < if a ∈ t then 1 else 0) ↔ a ∈ t ∧ a ∉ s := by
    by_cases a ∈ s <;> by_cases a ∈ t <;> simp_all [zero_le_one.not_gt]
  simp only [hb, ha]
  tauto

end Finsupp

namespace Finset

variable {σ : Type*} [DecidableEq σ] [Fintype σ]

/-- The squarefree monomials in the upper shadow of the squarefree monomials of a family `𝒜` of sets
are those of the members of the upper shadow `∂⁺ 𝒜`. -/
theorem filter_monomialUpShadow_image_sum_single_one (𝒜 : Finset (Finset σ)) :
    {v ∈ (𝒜.image fun s ↦ ∑ i ∈ s, single i 1).monomialUpShadow | ∀ i, v i < 2} =
      (∂⁺ 𝒜).image fun s ↦ ∑ i ∈ s, single i 1 := by
  ext v
  simp only [mem_filter, mem_monomialUpShadow, mem_image, exists_exists_and_eq_and,
    mem_upShadow_iff]
  constructor
  · rintro ⟨⟨s, hs, i, rfl⟩, hv⟩
    have hi : i ∉ s := fun hi ↦ by
      have := hv i
      simp only [add_apply, finsetSum_single_one_apply, hi, ite_true, single_eq_same] at this
      omega
    exact ⟨insert i s, ⟨s, hs, i, hi, rfl⟩, by rw [sum_insert hi, add_comm]⟩
  · rintro ⟨_, ⟨s, hs, i, hi, rfl⟩, rfl⟩
    refine ⟨⟨s, hs, i, by rw [sum_insert hi, add_comm]⟩, fun j ↦ ?_⟩
    rw [finsetSum_single_one_apply]
    split_ifs <;> simp

end Finset

namespace TauCeti

variable {σ : Type*}

/-- The monomials of degree `d` with exponents less than `2` are the squarefree monomials of the
`d`-element sets of variables. -/
theorem boxMonomials_two (d : ℕ) :
    boxMonomials (2 : σ → ℕ∞) d = (fun s : Finset σ ↦ ∑ i ∈ s, single i 1) '' {s | #s = d} := by
  classical
  ext u
  simp only [mem_boxMonomials, Pi.ofNat_apply, Nat.cast_lt_ofNat, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨rfl, hu⟩
    have h := sum_support_single_one_eq_iff.2 fun i ↦ Nat.le_of_lt_succ (hu i)
    exact ⟨u.support, by conv_rhs => rw [← h]; simp, h⟩
  · rintro ⟨s, rfl, rfl⟩
    refine ⟨by simp, fun i ↦ ?_⟩
    rw [finsetSum_single_one_apply]
    split_ifs <;> simp

/-- The squarefree monomials of the members of a family `𝒜` of sets form a lex segment of the
squarefree monomials of degree `d` if and only if all members of `𝒜` have `d` elements and `𝒜`
contains, with each of its members `s`, every `d`-element set `t` that is lexicographically larger:
the smallest element that lies in only one of `s` and `t` lies in `t`. -/
theorem isLexSegment_two_image_iff [LinearOrder σ] {d : ℕ} {𝒜 : Finset (Finset σ)} :
    IsLexSegment 2 d (𝒜.image fun s ↦ ∑ i ∈ s, single i 1) ↔
      (𝒜 : Set (Finset σ)).Sized d ∧ ∀ ⦃s t : Finset σ⦄, s ∈ 𝒜 → #t = d →
        ∀ a ∈ t, a ∉ s → (∀ b < a, b ∈ s ↔ b ∈ t) → t ∈ 𝒜 := by
  have hinj := sum_single_one_injective (ι := σ) (R := ℕ)
  have hsub : (𝒜.image fun s ↦ ∑ i ∈ s, single i 1 : Set (σ →₀ ℕ)) ⊆ boxMonomials 2 d ↔
      (𝒜 : Set (Finset σ)).Sized d := by
    rw [boxMonomials_two, coe_image, Set.image_subset_image_iff hinj]
    exact Iff.rfl
  constructor
  · refine fun h ↦ ⟨hsub.1 h.subset_boxMonomials, fun s t hs ht a hat has hb ↦ ?_⟩
    refine (hinj.mem_finset_image).1 (h.mem_of_toLex_le (mem_image_of_mem _ hs) ?_
      (toLex_sum_single_one_lt_iff.2 ⟨a, hat, has, hb⟩).le)
    rw [boxMonomials_two]
    exact ⟨t, ht, rfl⟩
  · refine fun ⟨hd, h⟩ ↦ ⟨hsub.2 hd, fun u v hu hv huv ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hu
    rw [boxMonomials_two] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    refine mem_image_of_mem _ ?_
    rcases huv.eq_or_lt with heq | hlt
    · rwa [← hinj (toLex_inj.1 heq)]
    · obtain ⟨a, hat, has, hb⟩ := toLex_sum_single_one_lt_iff.1 hlt
      exact h hs ht a hat has hb

/-- The squarefree monomials of a family `𝒜` of sets form a lex segment if and only if the
complements of the members of `𝒜` form an initial segment of the colexicographic order for the
reversed order on the variables. -/
theorem isLexSegment_two_image_iff_isInitSeg [Fintype σ] [LinearOrder σ] {d : ℕ}
    {𝒜 : Finset (Finset σ)} (hd : d ≤ Fintype.card σ) :
    IsLexSegment 2 d (𝒜.image fun s ↦ ∑ i ∈ s, single i 1) ↔
      Finset.Colex.IsInitSeg (𝒜.image fun s ↦ sᶜ.map toDual.toEmbedding) (Fintype.card σ - d) := by
  have hcard (s : Finset σ) : #(sᶜ.map toDual.toEmbedding) = Fintype.card σ - d ↔ #s = d := by
    rw [card_map, card_compl]
    have := s.card_le_univ
    omega
  have hinj : Function.Injective fun s : Finset σ ↦ sᶜ.map toDual.toEmbedding :=
    (map_injective _).comp compl_injective
  rw [isLexSegment_two_image_iff, Finset.Colex.IsInitSeg]
  refine and_congr ?_ ⟨fun h s' t' hs' ht' ↦ ?_, fun h s t hs ht a hat has hb ↦ ?_⟩
  · simp only [Set.Sized, coe_image, Set.forall_mem_image, mem_coe, hcard]
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    obtain ⟨t, rfl⟩ : ∃ t : Finset σ, tᶜ.map toDual.toEmbedding = t' :=
      ⟨(t'.map ofDual.toEmbedding)ᶜ, by ext; simp⟩
    obtain ⟨a, hat, has, hb⟩ := Colex.toColex_map_toDual_compl_lt_iff.1 ht'.1
    exact mem_image_of_mem _ (h hs ((hcard t).1 ht'.2) a hat has hb)
  · exact hinj.mem_finset_image.1 (h (mem_image_of_mem _ hs)
      ⟨Colex.toColex_map_toDual_compl_lt_iff.2 ⟨a, hat, has, hb⟩, (hcard t).2 ht⟩)

end TauCeti
