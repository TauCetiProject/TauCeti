/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Card

/-!
# The 2-colourability defect of a set family

A family `𝓕` of finite subsets of `α` is *2-colourable* when some map `c : α → Bool` takes both
values on every member of `𝓕`. The 2-colourability defect `𝓕.twoColorabilityDefect`, written
`cd₂ 𝓕` in the literature, is the least number of points of `α` whose removal leaves a
2-colourable family, where removing a set `Y` of points discards the members of `𝓕` that meet `Y`.
It is `⊤` when no finite set of points will do; for finite `α` this happens only when
`∅ ∈ 𝓕`, since the empty set survives every removal and contains no two points.

The defect measures how far a family is from being 2-colourable. When every member of the family is
nonempty, Dol'nikov's theorem `TauCeti.twoColorabilityDefect_le_chromaticNumber` bounds it by the
chromatic number of the Kneser graph of the family. For the `k`-subsets of an `n`-set, `k ≥ 1`, the
defect is `n + 2 - 2k`, where the subtraction is truncated at `0`: a 2-colouring of `m` points makes
no `k`-subset monochromatic exactly when each of its two colour classes has at most `k - 1` points,
and such a colouring exists exactly when `m ≤ 2k - 2`.

## Main definitions

* `Set.twoColorabilityDefect`: the 2-colourability defect of a family of finite sets.

## Main results

* `Set.twoColorabilityDefect_le_natCast_iff`: the defect is at most `r` exactly when some set of
  at most `r` points can be removed to leave a 2-colourable family.
* `Set.twoColorabilityDefect_eq_zero_iff`: the defect is `0` exactly when the family is
  2-colourable.
* `Set.twoColorabilityDefect_eq_top_iff`: on a finite ground set the defect is `⊤` exactly when the
  family contains `∅`.
* `Set.twoColorabilityDefect_setOf_card_eq`: for `k ≥ 1`, the `k`-subsets of a finite set `α` have
  defect `|α| + 2 - 2k`, truncated at `0`.

## References

* V. L. Dol'nikov, *A certain combinatorial inequality*, Siberian Math. J. 29 (1988), 375–379.
* G. M. Ziegler, *Generalized Kneser coloring theorems with combinatorial proofs*, Invent. Math.
  147 (2002), 671–691, arXiv:math/0103146: §2 (the colourability defect, p. 3) and Lemma 3.2 (the
  defect of the `k`-subsets, pp. 4–5).
-/

public section

open Finset

namespace Set

variable {α : Type*} {𝓕 𝓖 : Set (Finset α)}

/-- The 2-colourability defect of a family `𝓕` of finite subsets of `α`: the least number of points
of `α` whose removal leaves a family that can be 2-coloured, that is, the least size of a finite set
`Y` for which some `c : α → Bool` takes both values on every member of `𝓕` disjoint from `Y`. It is
`⊤` when there is no such `Y`. -/
noncomputable def twoColorabilityDefect (𝓕 : Set (Finset α)) : ℕ∞ :=
  ⨅ (Y : Finset α)
    (_ : ∃ c : α → Bool, ∀ S ∈ 𝓕, Disjoint S Y → ∃ a ∈ S, ∃ b ∈ S, c a ≠ c b), (#Y : ℕ∞)

/-- The defect as an infimum over the finite sets whose removal leaves a 2-colourable family. -/
theorem twoColorabilityDefect_eq_biInf (𝓕 : Set (Finset α)) :
    𝓕.twoColorabilityDefect = ⨅ (Y : Finset α)
      (_ : ∃ c : α → Bool, ∀ S ∈ 𝓕, Disjoint S Y → ∃ a ∈ S, ∃ b ∈ S, c a ≠ c b), (#Y : ℕ∞) :=
  (rfl)

/-- A lower bound for the defect is a lower bound for the size of every finite set whose removal
leaves a 2-colourable family. -/
theorem le_twoColorabilityDefect_iff {n : ℕ∞} :
    n ≤ 𝓕.twoColorabilityDefect ↔ ∀ (Y : Finset α) (c : α → Bool),
      (∀ S ∈ 𝓕, Disjoint S Y → ∃ a ∈ S, ∃ b ∈ S, c a ≠ c b) → n ≤ #Y := by
  simp [twoColorabilityDefect]

/-- Removing `Y` to leave a 2-colourable family bounds the defect by the size of `Y`. -/
theorem twoColorabilityDefect_le_card {Y : Finset α} {c : α → Bool}
    (h : ∀ S ∈ 𝓕, Disjoint S Y → ∃ a ∈ S, ∃ b ∈ S, c a ≠ c b) :
    𝓕.twoColorabilityDefect ≤ #Y :=
  le_twoColorabilityDefect_iff.1 le_rfl Y c h

/-- The defect is at most `r` exactly when some set of at most `r` points can be removed to leave
a 2-colourable family. -/
theorem twoColorabilityDefect_le_natCast_iff {r : ℕ} :
    𝓕.twoColorabilityDefect ≤ r ↔ ∃ Y : Finset α, #Y ≤ r ∧
      ∃ c : α → Bool, ∀ S ∈ 𝓕, Disjoint S Y → ∃ a ∈ S, ∃ b ∈ S, c a ≠ c b := by
  simp_rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top r), twoColorabilityDefect_eq_biInf,
    iInf_lt_iff, exists_prop, ENat.lt_add_one_iff (ENat.natCast_ne_top r), ENat.natCast_le_natCast,
    and_comm (a := ∃ _, _)]

/-- The defect is `0` exactly when the family is 2-colourable. -/
theorem twoColorabilityDefect_eq_zero_iff :
    𝓕.twoColorabilityDefect = 0 ↔ ∃ c : α → Bool, ∀ S ∈ 𝓕, ∃ a ∈ S, ∃ b ∈ S, c a ≠ c b := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, twoColorabilityDefect_le_natCast_iff]
  simp

/-- The empty family is 2-colourable. -/
@[simp]
theorem twoColorabilityDefect_empty : (∅ : Set (Finset α)).twoColorabilityDefect = 0 :=
  twoColorabilityDefect_eq_zero_iff.2 ⟨fun _ => true, by simp⟩

/-- A smaller family has a smaller defect. -/
@[gcongr]
theorem twoColorabilityDefect_mono (h : 𝓕 ⊆ 𝓖) :
    𝓕.twoColorabilityDefect ≤ 𝓖.twoColorabilityDefect :=
  le_twoColorabilityDefect_iff.2 fun _ _ hc =>
    twoColorabilityDefect_le_card fun S hS => hc S (h hS)

/-- A family containing the empty set has defect `⊤`: the empty set avoids every removed set and
contains no two points. -/
theorem twoColorabilityDefect_eq_top_of_empty_mem (h : ∅ ∈ 𝓕) : 𝓕.twoColorabilityDefect = ⊤ :=
  top_le_iff.1 <| le_twoColorabilityDefect_iff.2 fun Y _ hc => by
    simpa using hc ∅ h (disjoint_empty_left Y)

/-- Removing every point of a finite ground set discards all nonempty sets, so a family without
the empty set has defect at most the number of points. -/
theorem twoColorabilityDefect_le_fintype_card [Fintype α] (h : ∅ ∉ 𝓕) :
    𝓕.twoColorabilityDefect ≤ Fintype.card α :=
  twoColorabilityDefect_le_card (Y := Finset.univ) (c := fun _ => true) fun S hS hSY => by
    obtain rfl : S = ∅ := disjoint_top.1 hSY
    exact (h hS).elim

/-- On a finite ground set, the defect is `⊤` exactly when the family contains the empty set. -/
@[simp]
theorem twoColorabilityDefect_eq_top_iff [Finite α] :
    𝓕.twoColorabilityDefect = ⊤ ↔ ∅ ∈ 𝓕 := by
  have := Fintype.ofFinite α
  refine ⟨fun h => ?_, twoColorabilityDefect_eq_top_of_empty_mem⟩
  by_contra h'
  exact ((twoColorabilityDefect_le_fintype_card h').trans_lt (ENat.natCast_lt_top _)).ne h

/-- For `k ≥ 1`, the `k`-subsets of a finite set `α` have 2-colourability defect `|α| + 2 - 2k`,
truncated at `0`. A 2-colouring of the points outside `Y` leaves no monochromatic `k`-subset exactly
when both colour classes have fewer than `k` points, which needs `|α| - |Y| ≤ 2k - 2`. -/
theorem twoColorabilityDefect_setOf_card_eq [Fintype α] {k : ℕ} (hk : 0 < k) :
    {S : Finset α | #S = k}.twoColorabilityDefect = (Fintype.card α + 2 - 2 * k : ℕ) := by
  classical
  apply le_antisymm
  · -- keep at most `2k - 2` points and give each colour to at most `k - 1` of them
    obtain ⟨Y, -, hY⟩ := exists_subset_card_eq (s := Finset.univ (α := α))
      (n := Fintype.card α + 2 - 2 * k) (by rw [Finset.card_univ]; omega)
    obtain ⟨A, hA, hAk⟩ := exists_subset_card_eq (min_le_left #Yᶜ (k - 1))
    rw [← hY]
    refine twoColorabilityDefect_le_card (c := fun a => decide (a ∈ A))
      fun S (hS : #S = k) hSY => ?_
    have hSY' : S ⊆ Yᶜ := fun a ha => Finset.mem_compl.2 (Finset.disjoint_left.1 hSY ha)
    have hYc : #Yᶜ ≤ 2 * k - 2 := by rw [card_compl]; omega
    -- `S` is larger than `A`, and too large to be disjoint from `A` inside `Yᶜ`
    obtain ⟨a, ha, haA⟩ := exists_mem_notMem_of_card_lt_card (show #A < #S by omega)
    obtain ⟨b, hb⟩ := inter_nonempty_of_card_lt_card_add_card hSY' hA (by omega)
    obtain ⟨hbS, hbA⟩ := Finset.mem_inter.1 hb
    exact ⟨a, ha, b, hbS, by simp [haA, hbA]⟩
  · refine le_twoColorabilityDefect_iff.2 fun Y c hc => ENat.natCast_le_natCast.2 ?_
    -- outside `Y`, each colour class of `c` has fewer than `k` points
    have hlt (b : Bool) : #(Yᶜ.filter (c · = b)) < k := by
      by_contra! h
      obtain ⟨S, hS, hSk⟩ := exists_subset_card_eq h
      obtain ⟨a, ha, a', ha', hne⟩ := hc S hSk
        (Finset.disjoint_left.2 fun x hx => Finset.mem_compl.1 (Finset.mem_filter.1 (hS hx)).1)
      exact hne ((Finset.mem_filter.1 (hS ha)).2.trans (Finset.mem_filter.1 (hS ha')).2.symm)
    have hsum := card_filter_add_card_filter_not (s := Yᶜ) (c · = true)
    simp only [Bool.not_eq_true, card_compl] at hsum
    have := hlt true
    have := hlt false
    omega

end Set
