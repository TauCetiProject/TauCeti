/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.ENat.Lattice

/-!
# The VC dimension of a family of sets

A family `C` of sets in a type `X` shatters a finite set `s` when every subset `u` of `s` is the
trace on `s` of a member of `C`: some `A ∈ C` contains exactly the points of `u` among those of
`s`. The VC dimension `Set.vcDimSet C` is the supremum in `ℕ∞` of the sizes of the finite sets
that `C` shatters. The empty family shatters no set, not even `∅`, and has VC dimension `0`.

Mathlib's `Finset.vcDim` is the same notion for a finite family `𝒜 : Finset (Finset α)`, with
values in `ℕ`. The family of sets in an arbitrary type can be infinite and its VC dimension can
be infinite, so `Set.vcDimSet` takes values in `ℕ∞`. The two agree on finite families
(`Set.vcDimSet_image_coe`).

## Main definitions

* `Set.vcDimSet C`: the VC dimension of a family `C : Set (Set X)`, in `ℕ∞`.

## Main statements

* `Set.le_vcDimSet`, `Set.vcDimSet_le_iff`: the size of each shattered set is at most the VC
  dimension, and the VC dimension is the least such bound.
* `Set.vcDimSet_mono`: the VC dimension is monotone in the family.
* `Set.vcDimSet_image_coe`: on a finite family of finite sets, `Set.vcDimSet` is
  `Finset.vcDim`.
* `Set.vcDimSet_range_Iio`: in a nontrivial linear order, the initial segments have VC
  dimension `1`.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §2.6.1, p. 199.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Example 21.4, for the initial segments.
-/

public section

namespace Set

variable {X : Type*} {C D : Set (Set X)} {s : Finset X} {n : ℕ∞}

/-- The VC dimension of a family `C` of sets: the supremum in `ℕ∞` of the sizes of the finite
sets `s` such that every subset `u` of `s` is the trace on `s` of a member of `C`. It is `0` for
the empty family, which shatters no set, not even `∅`. -/
noncomputable def vcDimSet (C : Set (Set X)) : ℕ∞ :=
  ⨆ (s : Finset X) (_ : ∀ u ⊆ s, ∃ A ∈ C, ∀ x ∈ s, x ∈ A ↔ x ∈ u), (s.card : ℕ∞)

/-- The size of a finite set shattered by `C` is at most the VC dimension of `C`. -/
theorem le_vcDimSet (hs : ∀ u ⊆ s, ∃ A ∈ C, ∀ x ∈ s, x ∈ A ↔ x ∈ u) :
    (s.card : ℕ∞) ≤ C.vcDimSet :=
  le_iSup₂ (f := fun (s : Finset X) (_ : ∀ u ⊆ s, ∃ A ∈ C, ∀ x ∈ s, x ∈ A ↔ x ∈ u) ↦
    (s.card : ℕ∞)) s hs

/-- A bound on the VC dimension of `C` is a bound on the size of every finite set that `C`
shatters. -/
theorem vcDimSet_le_iff :
    C.vcDimSet ≤ n ↔
      ∀ s : Finset X, (∀ u ⊆ s, ∃ A ∈ C, ∀ x ∈ s, x ∈ A ↔ x ∈ u) → (s.card : ℕ∞) ≤ n := by
  simp only [vcDimSet, iSup₂_le_iff]

/-- The VC dimension is monotone in the family. -/
@[gcongr]
theorem vcDimSet_mono (h : C ⊆ D) : C.vcDimSet ≤ D.vcDimSet :=
  vcDimSet_le_iff.2 fun _ hs ↦ le_vcDimSet fun u hu ↦
    let ⟨A, hA, hAu⟩ := hs u hu
    ⟨A, h hA, hAu⟩

/-- The empty family has VC dimension `0`: it shatters no set, not even `∅`. -/
@[simp]
theorem vcDimSet_empty : (∅ : Set (Set X)).vcDimSet = 0 :=
  nonpos_iff_eq_zero.1 <| vcDimSet_le_iff.2 fun s hs ↦
    let ⟨_, hA, _⟩ := hs ∅ s.empty_subset
    absurd hA (notMem_empty _)

/-- On a finite family `𝒜` of finite sets, the VC dimension of the family of the underlying sets
is Mathlib's `Finset.vcDim 𝒜`. -/
theorem vcDimSet_image_coe [DecidableEq X] (𝒜 : Finset (Finset X)) :
    ((fun t : Finset X ↦ (t : Set X)) '' 𝒜).vcDimSet = 𝒜.vcDim := by
  -- Shattering by the coerced family is `Finset.Shatters`.
  have key (s : Finset X) : (∀ u ⊆ s, ∃ A ∈ (fun t : Finset X ↦ (t : Set X)) '' 𝒜,
      ∀ x ∈ s, x ∈ A ↔ x ∈ u) ↔ 𝒜.Shatters s := by
    simp only [Finset.Shatters, mem_image, Finset.mem_coe, exists_exists_and_eq_and]
    refine forall₂_congr fun u hu ↦ exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    simp only [Finset.ext_iff, Finset.mem_inter]
    exact ⟨fun h x ↦ ⟨fun hx ↦ (h x hx.1).1 hx.2, fun hx ↦ ⟨hu hx, (h x (hu hx)).2 hx⟩⟩,
      fun h x hx ↦ ⟨fun ht ↦ (h x).1 ⟨hx, ht⟩, fun hu ↦ ((h x).2 hu).2⟩⟩
  refine le_antisymm (vcDimSet_le_iff.2 fun s hs ↦ ?_) ?_
  · exact_mod_cast ((key s).1 hs).card_le_vcDim
  · rcases 𝒜.shatterer.eq_empty_or_nonempty with h | h
    · simp [Finset.vcDim, h]
    · obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup _ h Finset.card
      rw [Finset.vcDim, hsup]
      exact le_vcDimSet ((key s).2 (Finset.mem_shatterer.1 hs))

/-- In a nontrivial linear order, the initial segments `Set.Iio a` have VC dimension `1`: for
`x < y` they shatter `{x}`, and for `a < b` no initial segment contains `b` but not `a`. -/
@[simp]
theorem vcDimSet_range_Iio {α : Type*} [LinearOrder α] [Nontrivial α] :
    (range (Iio : α → Set α)).vcDimSet = 1 := by
  refine le_antisymm (vcDimSet_le_iff.2 fun s hs ↦ ?_) ?_
  · -- An initial segment that contains `b` contains each `a < b`.
    have key : ∀ a ∈ s, ∀ b ∈ s, ¬a < b := by
      intro a ha b hb hab
      obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hs {b} (Finset.singleton_subset_iff.2 hb)
      have hbc : b < c := mem_Iio.1 ((hc b hb).2 (Finset.mem_singleton_self b))
      exact hab.ne (Finset.mem_singleton.1 ((hc a ha).1 (mem_Iio.2 (hab.trans hbc))))
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb ↦
      le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))
  · obtain ⟨x, y, hxy⟩ := exists_pair_lt α
    have h : (({x} : Finset α).card : ℕ∞) ≤ (range (Iio : α → Set α)).vcDimSet :=
      le_vcDimSet fun u hu ↦ by
        rcases Finset.subset_singleton_iff.1 hu with rfl | rfl
        · exact ⟨Iio x, ⟨x, rfl⟩, by simp⟩
        · exact ⟨Iio y, ⟨y, rfl⟩, by simp [hxy]⟩
    simpa using h

end Set
