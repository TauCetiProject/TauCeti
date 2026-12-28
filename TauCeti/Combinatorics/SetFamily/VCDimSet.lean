/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.ENat.Lattice

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Combinatorics.SetFamily.Shatter

/-!
# The VC dimension of a family of sets

A family `C` of sets in a type `X` shatters a finite set `s` when every subset `u` of `s` is the
trace on `s` of a member of `C`: some `A ∈ C` contains exactly the points of `u` among those of
`s`. The VC dimension `Set.vcDimSet C` is the supremum in `ℕ∞` of the sizes of the finite sets
that `C` shatters. The empty family shatters no set, not even `∅`, and has VC dimension `0`.

Mathlib's `Finset.vcDim` is the same notion for a finite family `𝒜 : Finset (Finset α)`, with
values in `ℕ`. The family of sets in an arbitrary type can be infinite and its VC dimension can
be infinite, so `Set.vcDimSet` takes values in `ℕ∞`. The two agree on finite families of finite
sets, after the coercion to sets (`Finset.vcDimSet_image_coe`). For an arbitrary family, the
finite family `Set.traceFinset C s` of its traces on a finite set `s` connects the two notions.

## Main definitions

* `Set.vcDimSet C`: the VC dimension of a family `C : Set (Set X)`, in `ℕ∞`.
* `Set.traceFinset C s`: the traces of the members of `C` on a finite set `s`.

## Main statements

* `Set.card_le_vcDimSet`, `Set.vcDimSet_le_iff`: the size of each shattered set is at most the
  VC dimension, and the VC dimension is the least such bound.
* `Set.natCast_lt_vcDimSet_iff`: `n < C.vcDimSet` exactly when `C` shatters a finite set of size
  `n + 1`.
* `Set.vcDimSet_mono`: the VC dimension is monotone in the family.
* `Set.vcDimSet_le_one_of_isChain`, `Set.vcDimSet_eq_one_of_isChain`: a chain for inclusion has
  VC dimension at most `1`, and exactly `1` when it has two members.
* `Set.vcDimSet_range_Iio`: in a nontrivial linear order, the initial segments have VC
  dimension `1`.
* `Finset.shatters_iff_image_coe`, `Finset.vcDimSet_image_coe`: on a finite family of finite
  sets, shattering is `Finset.Shatters` and `Set.vcDimSet` is `Finset.vcDim`.
* `Set.shatters_traceFinset_iff`, `Set.vcDim_traceFinset_le`, `Set.vcDim_traceFinset_univ`: the
  traces on `s` shatter a subset of `s` exactly when `C` does, so their `Finset.vcDim` is at most
  `C.vcDimSet`, with equality on a finite type when `s` is the whole type.
* `Set.card_traceFinset_le`: the Sauer–Shelah lemma for the traces on `s`.
* `Set.card_le_sum_choose_of_vcDimSet_le`: the same bound for the number of members of `C` that
  `n` points tell apart.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §2.6.1, p. 199.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Example 21.4, for the initial segments.
-/

public section

namespace Finset

/-- The `Finset.vcDim` of `𝒜`, cast to `ℕ∞`, is the supremum of the sizes of the sets that `𝒜`
shatters. -/
theorem natCast_vcDim {X : Type*} [DecidableEq X] (𝒜 : Finset (Finset X)) :
    (𝒜.vcDim : ℕ∞) = 𝒜.shatterer.sup fun s ↦ (s.card : ℕ∞) := by
  rw [vcDim, apply_sup_eq_sup_comp_of_linearOrder _ (fun _ _ ↦ ENat.natCast_le_natCast.2) rfl]
  rfl

end Finset

open scoped symmDiff

namespace Set

variable {X : Type*} {C D : Set (Set X)} {s : Finset X} {n : ℕ∞}

/-- The VC dimension of a family `C` of sets: the supremum in `ℕ∞` of the sizes of the finite
sets `s` such that every subset `u` of `s` is the trace on `s` of a member of `C`. It is `0` for
the empty family, which shatters no set, not even `∅`. -/
noncomputable def vcDimSet (C : Set (Set X)) : ℕ∞ :=
  ⨆ (s : Finset X) (_ : ∀ u ⊆ s, ∃ A ∈ C, ∀ x ∈ s, x ∈ A ↔ x ∈ u), (s.card : ℕ∞)

/-- The defining equation of `Set.vcDimSet`. -/
theorem vcDimSet_def (C : Set (Set X)) :
    C.vcDimSet =
      ⨆ (s : Finset X) (_ : ∀ u ⊆ s, ∃ A ∈ C, ∀ x ∈ s, x ∈ A ↔ x ∈ u), (s.card : ℕ∞) := by
  rw [vcDimSet]

/-- The size of a finite set shattered by `C` is at most the VC dimension of `C`. -/
theorem card_le_vcDimSet (hs : ∀ u ⊆ s, ∃ A ∈ C, ∀ x ∈ s, x ∈ A ↔ x ∈ u) :
    (s.card : ℕ∞) ≤ C.vcDimSet :=
  le_iSup₂ (f := fun (s : Finset X) (_ : ∀ u ⊆ s, ∃ A ∈ C, ∀ x ∈ s, x ∈ A ↔ x ∈ u) ↦
    (s.card : ℕ∞)) s hs

/-- A bound on the VC dimension of `C` is a bound on the size of every finite set that `C`
shatters. -/
theorem vcDimSet_le_iff :
    C.vcDimSet ≤ n ↔
      ∀ s : Finset X, (∀ u ⊆ s, ∃ A ∈ C, ∀ x ∈ s, x ∈ A ↔ x ∈ u) → (s.card : ℕ∞) ≤ n := by
  simp only [vcDimSet, iSup₂_le_iff]

/-- If `C` shatters a finite set `s`, then `C` shatters each subset `r` of `s`. -/
theorem shatters_of_subset {r : Finset X} (hrs : r ⊆ s)
    (hs : ∀ u ⊆ s, ∃ A ∈ C, ∀ x ∈ s, x ∈ A ↔ x ∈ u) :
    ∀ u ⊆ r, ∃ A ∈ C, ∀ x ∈ r, x ∈ A ↔ x ∈ u := fun u hu ↦
  let ⟨A, hA, hAu⟩ := hs u (hu.trans hrs)
  ⟨A, hA, fun x hx ↦ hAu x (hrs hx)⟩

/-- The VC dimension of `C` exceeds `n` exactly when `C` shatters a finite set of size `n + 1`.
The strict form also holds for the empty family, which shatters no set. -/
theorem natCast_lt_vcDimSet_iff {n : ℕ} :
    (n : ℕ∞) < C.vcDimSet ↔
      ∃ s : Finset X, s.card = n + 1 ∧ ∀ u ⊆ s, ∃ A ∈ C, ∀ x ∈ s, x ∈ A ↔ x ∈ u := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs, hsh⟩ ↦ ?_⟩
  · by_contra hn
    refine h.not_ge (vcDimSet_le_iff.2 fun s hs ↦ le_of_not_gt fun hlt ↦ hn ?_)
    -- A subset of size `n + 1` of a shattered set is shattered.
    obtain ⟨r, hrs, hr⟩ := Finset.exists_subset_card_eq (ENat.natCast_lt_natCast.1 hlt)
    exact ⟨r, hr, shatters_of_subset hrs hs⟩
  · exact (ENat.natCast_lt_natCast.2 (Nat.lt_add_one n)).trans_le (hs ▸ card_le_vcDimSet hsh)

/-- The VC dimension is monotone in the family. -/
@[gcongr]
theorem vcDimSet_mono (h : C ⊆ D) : C.vcDimSet ≤ D.vcDimSet :=
  vcDimSet_le_iff.2 fun _ hs ↦ card_le_vcDimSet fun u hu ↦
    let ⟨A, hA, hAu⟩ := hs u hu
    ⟨A, h hA, hAu⟩

/-- The empty family has VC dimension `0`: it shatters no set, not even `∅`. -/
@[simp]
theorem vcDimSet_empty : (∅ : Set (Set X)).vcDimSet = 0 :=
  nonpos_iff_eq_zero.1 <| vcDimSet_le_iff.2 fun s hs ↦
    let ⟨_, hA, _⟩ := hs ∅ s.empty_subset
    absurd hA (notMem_empty _)

/-- A chain for inclusion has VC dimension at most `1`. -/
theorem vcDimSet_le_one_of_isChain (hC : IsChain (· ⊆ ·) C) : C.vcDimSet ≤ 1 := by
  refine vcDimSet_le_iff.2 fun s hs ↦ ?_
  -- For two points `a ≠ b`, the members with the traces `{a}` and `{b}` on `{a, b}` are not
  -- nested.
  have key : ∀ a ∈ s, ∀ b ∈ s, a = b := by
    intro a ha b hb
    by_contra hab
    obtain ⟨A, hA, hAa⟩ := hs {a} (Finset.singleton_subset_iff.2 ha)
    obtain ⟨B, hB, hBb⟩ := hs {b} (Finset.singleton_subset_iff.2 hb)
    rcases hC.total hA hB with h | h
    · have haB := h ((hAa a ha).2 (Finset.mem_singleton_self a))
      exact hab (Finset.mem_singleton.1 ((hBb a ha).1 haB))
    · have hbA := h ((hBb b hb).2 (Finset.mem_singleton_self b))
      exact hab (Finset.mem_singleton.1 ((hAa b hb).1 hbA)).symm
  exact_mod_cast Finset.card_le_one.2 key

/-- A chain for inclusion with two different members has VC dimension `1`. -/
theorem vcDimSet_eq_one_of_isChain (hC : IsChain (· ⊆ ·) C) (hC' : C.Nontrivial) :
    C.vcDimSet = 1 := by
  refine le_antisymm (vcDimSet_le_one_of_isChain hC) ?_
  -- A point of the larger member that is not in the smaller one is shattered.
  obtain ⟨A, hA, B, hB, hAB⟩ := hC'
  wlog h : A ⊆ B generalizing A B
  · exact this B hB A hA hAB.symm ((hC.total hA hB).resolve_left h)
  obtain ⟨x, hxB, hxA⟩ := exists_of_ssubset (h.ssubset_of_ne hAB)
  have hx : (({x} : Finset X).card : ℕ∞) ≤ C.vcDimSet := card_le_vcDimSet fun u hu ↦ by
    rcases Finset.subset_singleton_iff.1 hu with rfl | rfl
    · exact ⟨A, hA, by simp [hxA]⟩
    · exact ⟨B, hB, by simp [hxB]⟩
  simpa using hx

/-- In a nontrivial linear order, the initial segments `Set.Iio a` have VC dimension `1`. -/
@[simp]
theorem vcDimSet_range_Iio {α : Type*} [LinearOrder α] [Nontrivial α] :
    (range (Iio : α → Set α)).vcDimSet = 1 := by
  -- The initial segments form a chain for inclusion, and `Iio x ≠ Iio y` for `x < y`.
  obtain ⟨x, y, hxy⟩ := exists_pair_lt α
  refine vcDimSet_eq_one_of_isChain (fun A hA B hB _ ↦ ?_)
    ⟨Iio x, mem_range_self x, Iio y, mem_range_self y, fun h ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := mem_range.1 hA
    obtain ⟨b, rfl⟩ := mem_range.1 hB
    exact (le_total a b).imp Iio_subset_Iio Iio_subset_Iio
  · exact lt_irrefl x ((Set.ext_iff.1 h x).2 hxy)

/-- The traces on a finite set `s` of the members of a family `C`: the subsets `u` of `s` such
that some member of `C` contains exactly the points of `u` among those of `s`. -/
noncomputable def traceFinset (C : Set (Set X)) (s : Finset X) : Finset (Finset X) := by
  classical exact s.powerset.filter fun u ↦ ∃ A ∈ C, ∀ x ∈ s, x ∈ A ↔ x ∈ u

/-- The traces of `C` on `s` are the subsets of `s` cut out by the members of `C`. -/
@[simp]
theorem mem_traceFinset {u : Finset X} :
    u ∈ C.traceFinset s ↔ u ⊆ s ∧ ∃ A ∈ C, ∀ x ∈ s, x ∈ A ↔ x ∈ u := by
  simp only [traceFinset, Finset.mem_filter, Finset.mem_powerset]

/-- For `r ⊆ s`, the traces of `C` on `s` shatter `r` exactly when `C` shatters `r`. -/
theorem shatters_traceFinset_iff [DecidableEq X] {r : Finset X} (hr : r ⊆ s) :
    (C.traceFinset s).Shatters r ↔ ∀ u ⊆ r, ∃ A ∈ C, ∀ x ∈ r, x ∈ A ↔ x ∈ u := by
  simp only [Finset.Shatters]
  refine forall₂_congr fun u hu ↦ ⟨fun ⟨t, ht, hrt⟩ ↦ ?_, fun ⟨A, hA, hAu⟩ ↦ ?_⟩
  · obtain ⟨-, A, hA, hAt⟩ := mem_traceFinset.1 ht
    exact ⟨A, hA, fun x hx ↦ by rw [hAt x (hr hx), ← hrt, Finset.mem_inter, and_iff_right hx]⟩
  · classical
    refine ⟨s.filter (· ∈ A), mem_traceFinset.2 ⟨Finset.filter_subset _ _, A, hA, fun x hx ↦ ?_⟩,
      ?_⟩
    · rw [Finset.mem_filter, and_iff_right hx]
    · ext x
      rw [Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨hx, _, hxA⟩ ↦ (hAu x hx).1 hxA,
        fun hx ↦ ⟨hu hx, hr (hu hx), (hAu x (hu hx)).2 hx⟩⟩

/-- The `Finset.vcDim` of the traces of `C` on a finite set is at most `C.vcDimSet`. -/
theorem vcDim_traceFinset_le [DecidableEq X] (C : Set (Set X)) (s : Finset X) :
    ((C.traceFinset s).vcDim : ℕ∞) ≤ C.vcDimSet := by
  rw [Finset.natCast_vcDim]
  refine Finset.sup_le fun r hr ↦ ?_
  have hr := Finset.mem_shatterer.1 hr
  obtain ⟨t, ht, hrt⟩ := hr.exists_superset
  exact card_le_vcDimSet ((shatters_traceFinset_iff (hrt.trans (mem_traceFinset.1 ht).1)).1 hr)

/-- **The Sauer–Shelah lemma for traces.** A family of VC dimension at most `d` has at most
`∑ k ≤ d, (#s).choose k` traces on a finite set `s`. -/
theorem card_traceFinset_le {d : ℕ} (hd : C.vcDimSet ≤ d) (s : Finset X) :
    (C.traceFinset s).card ≤ ∑ k ∈ Finset.range (d + 1), s.card.choose k := by
  classical
  have hvc : (C.traceFinset s).vcDim ≤ d := by exact_mod_cast (vcDim_traceFinset_le C s).trans hd
  refine (Finset.card_le_card_shatterer _).trans
    ((Finset.card_shatterer_le_sum_vcDim_of_forall_subset fun t ht ↦ (mem_traceFinset.1 ht).1).trans
      (Finset.sum_le_sum_of_subset fun k hk ↦ ?_))
  exact Finset.mem_range_succ_iff.2 ((Finset.mem_Iic.1 hk).trans hvc)

/-- If every two different members of a finite family `G ⊆ C` differ at one of `n` points, and `C`
has VC dimension at most `d`, then `G` has at most `∑ k ≤ d, n.choose k` members. -/
theorem card_le_sum_choose_of_vcDimSet_le {G : Finset (Set X)} {d n : ℕ} (hd : C.vcDimSet ≤ d)
    (hGC : ↑G ⊆ C) {x : Fin n → X} (hx : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → ∃ i, x i ∈ A ∆ B) :
    G.card ≤ ∑ k ∈ Finset.range (d + 1), n.choose k := by
  classical
  set s : Finset X := Finset.univ.image x
  have hs : s.card ≤ n := Finset.card_image_le.trans_eq (Finset.card_fin n)
  calc G.card ≤ (C.traceFinset s).card := by
        refine Finset.card_le_card_of_injOn (fun A ↦ s.filter (· ∈ A)) (fun A hA ↦ ?_)
          fun A hA B hB hAB ↦ ?_
        · exact Finset.mem_coe.2 (mem_traceFinset.2 ⟨Finset.filter_subset _ _, A, hGC hA,
            fun y hy ↦ by simp [hy]⟩)
        · by_contra hne
          obtain ⟨i, hi⟩ := hx A hA B hB hne
          have h := Finset.filter_inj'.1 hAB (Finset.mem_image_of_mem x (Finset.mem_univ i))
          rcases mem_symmDiff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 (h.1 h1)
          · exact h2 (h.2 h1)
    _ ≤ ∑ k ∈ Finset.range (d + 1), s.card.choose k := card_traceFinset_le hd s
    _ ≤ ∑ k ∈ Finset.range (d + 1), n.choose k :=
        Finset.sum_le_sum fun k _ ↦ Nat.choose_le_choose k hs

/-- On a finite type, the `Finset.vcDim` of the traces of `C` on the whole type is
`C.vcDimSet`. -/
theorem vcDim_traceFinset_univ [Fintype X] [DecidableEq X] (C : Set (Set X)) :
    ((C.traceFinset Finset.univ).vcDim : ℕ∞) = C.vcDimSet :=
  (vcDim_traceFinset_le C _).antisymm <| vcDimSet_le_iff.2 fun r hr ↦
    ENat.natCast_le_natCast.2 ((shatters_traceFinset_iff r.subset_univ).2 hr).card_le_vcDim

end Set

namespace Finset

variable {X : Type*} [DecidableEq X]

/-- A finite family `𝒜` of finite sets shatters `s` exactly when every subset of `s` is the
trace on `s` of a member of the family of the underlying sets. -/
theorem shatters_iff_image_coe {𝒜 : Finset (Finset X)} {s : Finset X} :
    𝒜.Shatters s ↔
      ∀ u ⊆ s, ∃ A ∈ (fun t : Finset X ↦ (t : Set X)) '' 𝒜, ∀ x ∈ s, x ∈ A ↔ x ∈ u := by
  simp only [Shatters, Set.mem_image, mem_coe, exists_exists_and_eq_and]
  refine forall₂_congr fun u hu ↦ exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  simp only [Finset.ext_iff, Finset.mem_inter]
  grind

/-- On a finite family `𝒜` of finite sets, the VC dimension of the family of the underlying sets
is Mathlib's `Finset.vcDim 𝒜`. -/
@[simp]
theorem vcDimSet_image_coe (𝒜 : Finset (Finset X)) :
    ((fun t : Finset X ↦ (t : Set X)) '' 𝒜).vcDimSet = 𝒜.vcDim := by
  rw [natCast_vcDim, sup_eq_iSup, Set.vcDimSet_def]
  simp only [mem_shatterer, shatters_iff_image_coe]

end Finset
