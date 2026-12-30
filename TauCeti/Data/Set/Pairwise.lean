/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Pairwise.Basic
import TauCeti.Order.Antichain

/-!
# Pairwise relations on images of sets, and pairwise disjoint sequences

* `Set.pairwise_image_of_refl`: for a reflexive relation, the image of a set under any map is
  pairwise related exactly when the set is pairwise related along the map. Unlike
  `Set.InjOn.pairwise_image`, this needs no injectivity: two points with the same image are
  related along the map by reflexivity.
* `Pairwise.injective_apply_of_disjoint_range`: maps with pairwise disjoint ranges, evaluated at
  any family of points, take pairwise distinct values.
* `Set.exists_pairwise_disjoint_of_forall_exists_diff`: if every set with a property `P` contains
  a piece with a property `Q` whose removal keeps `P`, removing pieces one at a time gives a
  sequence of pairwise disjoint sets with `Q`.
* `Set.PairwiseDisjoint.bijOn`: choosing in each of a family of pairwise disjoint sets the only
  point of `A` it contains gives a bijection onto `A`, when the family covers `A`.
* `Set.PairwiseDisjoint.subset_of_forall_exists_le`: a family of pairwise disjoint nonempty sets is
  contained in every family with the property that each member of either family lies in a member of
  the other. So two such families are equal.
-/

public section

open Function

namespace Set

variable {ι α : Type*} {r : α → α → Prop} {f : ι → α}

/-- For a reflexive relation, the image of a set under any map is pairwise related exactly when
the set is pairwise related along the map. See also `Set.InjOn.pairwise_image`. -/
theorem pairwise_image_of_refl [Std.Refl r] (s : Set ι) :
    (f '' s).Pairwise r ↔ s.Pairwise (r on f) :=
  ⟨fun h _ hx _ hy _ ↦ h.forall₂ (mem_image_of_mem f hx) (mem_image_of_mem f hy),
    Pairwise.image⟩

/-- **Peeling off disjoint pieces.** Suppose every set with the property `P` contains a set with
the property `Q` whose removal keeps `P`. Then a set `u` with `P` contains a sequence of pairwise
disjoint sets with `Q`: remove one piece at a time. -/
theorem exists_pairwise_disjoint_of_forall_exists_diff {P Q : Set α → Prop} {u : Set α}
    (hu : P u) (h : ∀ v, P v → ∃ s ⊆ v, Q s ∧ P (v \ s)) :
    ∃ s : ℕ → Set α, (∀ n, s n ⊆ u) ∧ (∀ n, Q (s n)) ∧ Pairwise (Disjoint on s) := by
  choose S hSv hSQ hSP using h
  -- `U n` is what remains after removing `n` pieces, and `S (U n)` is the next piece.
  let U : ℕ → {v // P v} := fun n ↦
    Nat.rec ⟨u, hu⟩ (fun _ v ↦ ⟨v.val \ S v.val v.property, hSP v.val v.property⟩) n
  have hsucc (n : ℕ) : (U (n + 1)).val = (U n).val \ S (U n).val (U n).property := rfl
  have hU : Antitone fun n ↦ (U n).val :=
    antitone_nat_of_succ_le fun n ↦ (hsucc n).trans_subset sdiff_subset
  refine ⟨fun n ↦ S (U n).val (U n).property, fun n ↦ (hSv _ _).trans (hU (Nat.zero_le n)),
    fun n ↦ hSQ _ _, (pairwise_disjoint_on _).2 fun m n hmn ↦ disjoint_left.2 fun x hxm hxn ↦ ?_⟩
  -- `S (U n) ⊆ U n ⊆ U (m + 1) = U m \ S (U m)` for `m < n`.
  have hx : x ∈ (U (m + 1)).val := hU (Nat.succ_le_of_lt hmn) (hSv _ _ hxn)
  rw [hsucc] at hx
  exact hx.2 hxm

/-- A set `s` of pairwise disjoint elements other than `⊥`, such as the parts of a partition, is
contained in every set `t` with the property that each element of either set lies below an element
of the other. See `IsAntichain.subset_of_forall_exists_le` for antichains. -/
theorem PairwiseDisjoint.subset_of_forall_exists_le {α : Type*} [PartialOrder α] [OrderBot α]
    {s t : Set α} (hs : s.PairwiseDisjoint id) (hbot : ⊥ ∉ s) (hst : ∀ a ∈ s, ∃ b ∈ t, a ≤ b)
    (hts : ∀ b ∈ t, ∃ a ∈ s, b ≤ a) : s ⊆ t :=
  IsAntichain.subset_of_forall_exists_le (fun _ ha _ hb hne hab ↦
    ne_of_mem_of_not_mem ha hbot ((hs ha hb hne).eq_bot_of_le hab)) hst hts

/-- **Representatives of a disjoint cover.** Let the pairwise disjoint sets `U x`, `x ∈ Z`, cover
`A`, and let `φ x` be the only point of `A` in `U x`. Then `φ` is a bijection from `Z` onto
`A`. -/
theorem PairwiseDisjoint.bijOn {Z : Set ι} {U : ι → Set α} {A : Set α} {φ : ι → α}
    (hU : Z.PairwiseDisjoint U) (hφA : MapsTo φ Z A) (hφU : ∀ x ∈ Z, φ x ∈ U x)
    (huniq : ∀ x ∈ Z, ∀ a ∈ A, a ∈ U x → a = φ x) (hcov : ∀ a ∈ A, ∃ x ∈ Z, a ∈ U x) :
    BijOn φ Z A := by
  refine ⟨hφA, fun x hx x' hx' h ↦ by_contra fun hne ↦ ?_, fun a ha ↦ ?_⟩
  · exact (hU hx hx' hne).ne_of_mem (hφU x hx) (hφU x' hx') h
  · obtain ⟨x, hx, hax⟩ := hcov a ha
    exact ⟨x, hx, (huniq x hx a ha hax).symm⟩

end Set

/-- **Maps with pairwise disjoint ranges take distinct values.** If the maps `γ i` have pairwise
disjoint ranges, then for every family of points `x`, the values `γ i (x i)` are pairwise
distinct: for curves with pairwise disjoint images, one point on each curve gives a tuple of
distinct points. -/
theorem Pairwise.injective_apply_of_disjoint_range {ι X Y : Type*} {γ : ι → X → Y}
    (h : Pairwise (Disjoint on fun i ↦ Set.range (γ i))) (x : ι → X) :
    Injective fun i ↦ γ i (x i) := fun i j hij ↦ by
  by_contra hne
  exact Set.disjoint_left.1 (h hne) (Set.mem_range_self (x i)) ⟨x j, hij.symm⟩
