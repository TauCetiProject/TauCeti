/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Rank.ENat

import Mathlib.Data.Fintype.Powerset
import TauCeti.Combinatorics.Matroid.Intersection

/-!
# Rado's theorem on independent transversals

Let `M` be a matroid on `α` and `t : ι → Set α` a family of sets indexed by a finite type. A
*transversal* of `t` (a system of distinct representatives) is an injective `f : ι → α` with
`f i ∈ t i` for every `i`. Rado's theorem says that `t` has a transversal whose range is
independent in `M` if and only if `s.card ≤ M.eRk (⋃ i ∈ s, t i)` for every finite set `s` of
indices. For the free matroid this is Hall's marriage theorem
(`Finset.all_card_le_biUnion_card_iff_existsInjective'`). Neither `M` nor the sets `t i` need be
finite, but the family must be: on `ℕ`, in the dual of the matroid whose bases are the
one-element sets, the family `t n = {n}` satisfies the rank condition and has the dependent set
`ℕ` as its only transversal.

The condition is necessary since the image of `s` under such an `f` is an independent subset of
`⋃ i ∈ s, t i` with `s.card` elements. For sufficiency, first let every `t i` be finite. Apply the
matroid intersection theorem (`Matroid.exists_indep_encard_eq_eRk_add_eRk_sdiff`) on `ι × α` to
two matroids: the matroid on the finite set `G` of pairs `(i, x)` with `x ∈ t i` in which a set is
independent when the projection to `α` is injective on it with image independent in `M`, and the
matroid in which a set is independent when the projection to `ι` is injective on it. A common
independent set with `Fintype.card ι` elements is the graph of an independent transversal. For
`A ⊆ G`, let `s` be the set of indices `i` all of whose pairs `(i, x) ∈ G` lie in `A`. The first
rank of `A` is at least `M.eRk (⋃ i ∈ s, t i)`, hence at least `s.card`, and the second rank of
`G \ A` is at least the number of indices outside `s`, so the minimum in the intersection theorem
is `Fintype.card ι`. For arbitrary sets `t i`, choose for each finite `s` an independent subset of
`⋃ i ∈ s, t i` with `s.card` elements; the elements of `t i` in one of these finitely many finite
sets form finite sets `t' i ⊆ t i` that still satisfy the condition.

## Main declarations

* `Matroid.exists_injective_indep_range_iff'`: Rado's theorem on independent transversals, for a
  finite family of arbitrary sets.
* `Matroid.exists_injective_indep_range_iff`: the same theorem for a finite family of finite sets.

## References

* R. Rado, *A theorem on independence relations*, Quart. J. Math. Oxford 13 (1942), 83–89.
* D. J. A. Welsh, *Matroid Theory*, Academic Press (1976).
* J. G. Oxley, *Matroid Theory*, 2nd ed., Theorem 11.2.2.
* A. Schrijver, *A Course in Combinatorial Optimization*, Exercise 10.26.
-/

public section

open Set

namespace Matroid

variable {α ι : Type*}

/-- The sufficiency half of Rado's theorem for a finite family of finite sets, by the matroid
intersection theorem on the pairs `(i, x)` with `x ∈ t i`. -/
private theorem exists_injective_indep_range_of_forall_card_le [Finite ι] (M : Matroid α)
    (t : ι → Finset α) (h : ∀ s : Finset ι, (s.card : ℕ∞) ≤ M.eRk (⋃ i ∈ s, (t i : Set α))) :
    ∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ t i) ∧ M.Indep (range f) := by
  classical
  have := Fintype.ofFinite ι
  -- the pairs `(i, x)` with `x ∈ t i`
  set G : Set (ι × α) := {p | p.2 ∈ t p.1}
  have hG : G.Finite := (finite_univ.prod (finite_iUnion fun i ↦ (t i).finite_toSet)).subset
    fun p hp ↦ ⟨mem_univ _, mem_iUnion.2 ⟨p.1, hp⟩⟩
  have : (M.comap Prod.snd ↾ G).Finite := restrict_finite hG
  obtain ⟨I, A, hA, hI₁, hI₂, hI⟩ :=
    exists_indep_encard_eq_eRk_add_eRk_sdiff (M.comap Prod.snd ↾ G)
      ((freeOn (univ : Set ι)).comap Prod.fst)
  rw [restrict_ground_eq] at hA hI
  -- the indices all of whose pairs lie in `A`
  set s : Finset ι := Finset.univ.filter fun i ↦ ∀ x ∈ t i, (i, x) ∈ A
  have h₁ : (s.card : ℕ∞) ≤ (M.comap Prod.snd ↾ G).eRk A := by
    refine (h s).trans ?_
    rw [restrict_eRk_eq _ hA, eRk_comap]
    exact M.eRk_mono (iUnion₂_subset fun i hi x hx ↦
      ⟨(i, x), (Finset.mem_filter.1 hi).2 x hx, rfl⟩)
  have h₂ : ((Finset.univ \ s).card : ℕ∞) ≤
      ((freeOn (univ : Set ι)).comap Prod.fst).eRk (G \ A) := by
    rw [eRk_comap, eRk_freeOn (subset_univ _), ← encard_coe_eq_coe_finsetCard]
    refine encard_le_encard fun i hi ↦ ?_
    obtain ⟨x, hx, hxA⟩ : ∃ x ∈ t i, (i, x) ∉ A := by simpa [s] using hi
    exact ⟨(i, x), ⟨hx, hxA⟩, rfl⟩
  -- the common independent set `I` meets every fibre over `ι`
  obtain ⟨⟨hIM, hIsnd⟩, hIG⟩ := restrict_indep_iff.1 hI₁
  obtain ⟨-, hIfst⟩ := comap_indep_iff.1 hI₂
  have hsurj : Prod.fst '' I = univ := by
    have hu : (univ : Set ι).encard = ((Finset.univ \ s).card + s.card : ℕ) := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s),
        ← encard_coe_eq_coe_finsetCard, Finset.coe_univ]
    refine finite_univ.eq_of_subset_of_encard_le' (subset_univ _) ?_
    rw [hIfst.encard_image, hI, hu, Nat.cast_add, add_comm]
    exact add_le_add h₁ h₂
  choose g hgI hg using fun i ↦ (hsurj ▸ mem_univ i : i ∈ Prod.fst '' I)
  refine ⟨fun i ↦ (g i).2, fun i j hij ↦ ?_, fun i ↦ ?_, hIM.subset ?_⟩
  · rw [← hg i, ← hg j, hIsnd (hgI i) (hgI j) hij]
  · have hgG : (g i).2 ∈ t (g i).1 := hIG (hgI i)
    rwa [hg i] at hgG
  · rintro _ ⟨i, rfl⟩
    exact ⟨g i, hgI i, rfl⟩

/-- **Rado's theorem on independent transversals**, for a finite family `t` of arbitrary sets.
The family has a system of distinct representatives `f` whose range is independent in a matroid
`M` if and only if the union of the sets `t i` for `i` in any finite set `s` of indices has rank
at least the number of elements of `s`. -/
theorem exists_injective_indep_range_iff' [Finite ι] (M : Matroid α) (t : ι → Set α) :
    (∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ t i) ∧ M.Indep (range f)) ↔
      ∀ s : Finset ι, (s.card : ℕ∞) ≤ M.eRk (⋃ i ∈ s, t i) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨f, hf, hft, hfI⟩ s
    calc (s.card : ℕ∞) = (f '' s).encard := by
          rw [hf.encard_image, encard_coe_eq_coe_finsetCard]
      _ ≤ M.eRk (⋃ i ∈ s, t i) :=
          (hfI.subset (image_subset_range f _)).encard_le_eRk_of_subset
            (image_subset_iff.2 fun i hi ↦ mem_biUnion hi (hft i))
  -- for each finite set `s` of indices, an independent subset of `⋃ i ∈ s, t i` of size `s.card`
  have hJ (s : Finset ι) : ∃ J ⊆ ⋃ i ∈ s, t i, M.Indep J ∧ J.encard = s.card := by
    obtain ⟨I, hI⟩ := M.exists_isBasis' (⋃ i ∈ s, t i)
    obtain ⟨J, hJI, hJs⟩ := exists_subset_encard_eq ((h s).trans_eq hI.encard_eq_eRk.symm)
    exact ⟨J, hJI.trans hI.subset, hI.indep.subset hJI, hJs⟩
  choose J hJt hJM hJcard using hJ
  have := Fintype.ofFinite ι
  -- the finite sets `t' i ⊆ t i` of the elements of `t i` in some `J s` satisfy the condition
  have ht' (i : ι) : (⋃ s, J s ∩ t i).Finite :=
    finite_iUnion fun s ↦ (finite_of_encard_eq_coe (hJcard s)).inter_of_left _
  obtain ⟨f, hf, hft, hfM⟩ :=
    exists_injective_indep_range_of_forall_card_le M (fun i ↦ (ht' i).toFinset) fun s ↦ by
      rw [← hJcard s]
      refine (hJM s).encard_le_eRk_of_subset fun x hx ↦ ?_
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hJt s hx)
      exact mem_iUnion₂.2 ⟨i, hi, (ht' i).mem_toFinset.2 (mem_iUnion.2 ⟨s, hx, hxi⟩)⟩
  refine ⟨f, hf, fun i ↦ ?_, hfM⟩
  obtain ⟨s, -, hfi⟩ := mem_iUnion.1 ((ht' i).mem_toFinset.1 (hft i))
  exact hfi

/-- **Rado's theorem on independent transversals.** A finite family `t` of finite sets has a
system of distinct representatives `f` whose range is independent in a matroid `M` if and only if
the union of the sets `t i` for `i` in any finite set `s` of indices has rank at least the number
of elements of `s`. For the free matroid on `α` this is Hall's marriage theorem. For a family of
arbitrary sets, see `Matroid.exists_injective_indep_range_iff'`. -/
theorem exists_injective_indep_range_iff [Finite ι] (M : Matroid α) (t : ι → Finset α) :
    (∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ t i) ∧ M.Indep (range f)) ↔
      ∀ s : Finset ι, (s.card : ℕ∞) ≤ M.eRk (⋃ i ∈ s, (t i : Set α)) :=
  exists_injective_indep_range_iff' M fun i ↦ t i

end Matroid
