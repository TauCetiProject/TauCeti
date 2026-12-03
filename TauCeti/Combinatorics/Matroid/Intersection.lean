/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# The matroid intersection theorem

For two matroids `M₁` and `M₂` on one type, a set `I` independent in both has at most
`M₁.eRk A + M₂.eRk Aᶜ` elements, for every set `A`: the part of `I` inside `A` is independent in
`M₁` and the part outside `A` is independent in `M₂`. Edmonds' matroid intersection theorem says
that this bound is attained when `M₁` has finite ground set: some common independent set `I` and
some set `A` satisfy `I.encard = M₁.eRk A + M₂.eRk Aᶜ`. So the greatest number of elements of a
common independent set is the least value of `M₁.eRk A + M₂.eRk Aᶜ`.

No assumption is made on the ground set of `M₂`, and the complement is taken in the whole type.
The intersection theorem is the min-max theorem from which the matroid union theorem and Rado's
theorem on independent transversals are derived.

The proof restricts `M₂` to the ground set of `M₁` and inducts on the number of elements of the
common ground set. If no element is a nonloop of both matroids, the loops of the first matroid
give the value `0`. Otherwise, for a common nonloop `e`, either deleting `e` from both matroids
or contracting `e` in both keeps the lower bound on the sum of ranks (lowered by one for the
contraction); if neither did, submodularity of the two rank functions would give a contradiction.
For this the rank of a set in the contraction of a nonloop `e` is computed:
`(M ／ {e}).eRk X + 1 = M.eRk (insert e X)`.

## Main declarations

* `Matroid.IsNonloop.eRk_contractElem_add_one`: the rank in the contraction of a nonloop.
* `Matroid.Indep.encard_le_eRk_add_eRk_compl`: weak duality for matroid intersection.
* `Matroid.exists_indep_encard_eq_eRk_add_eRk_compl`: Edmonds' matroid intersection theorem.

## References

* J. Edmonds, *Submodular functions, matroids, and certain polyhedra*, in Combinatorial
  Structures and their Applications (1970), 69–87.
* A. Schrijver, *A Course in Combinatorial Optimization*, Theorem 10.9.
* M. X. Goemans, *Lecture notes on matroid intersection*, Theorem 5.1.
-/

public section

open Set

namespace Matroid

variable {α : Type*} {M M₁ M₂ : Matroid α} {I : Set α} {e : α}

/-- Contracting a nonloop `e` lowers the rank of a set containing `e` by one:
`(M ／ {e}).eRk X + 1 = M.eRk (insert e X)`. -/
theorem IsNonloop.eRk_contractElem_add_one (he : M.IsNonloop e) (X : Set α) :
    (M ／ {e}).eRk X + 1 = M.eRk (insert e X) := by
  obtain ⟨J, hJ⟩ := (M ／ {e}).exists_isBasis' X
  obtain ⟨heJ, hJi⟩ := he.contractElem_indep_iff.1 hJ.indep
  rw [← hJ.encard_eq_eRk]
  refine le_antisymm ?_ ?_
  · rw [← encard_insert_of_notMem heJ]
    exact hJi.encard_le_eRk_of_subset (insert_subset_insert hJ.subset)
  obtain ⟨K, hK, heK⟩ :=
    he.indep.subset_isBasis'_of_subset (singleton_subset_iff.2 (mem_insert e X))
  rw [singleton_subset_iff] at heK
  rw [← hK.encard_eq_eRk, ← encard_sdiff_singleton_add_one heK, hJ.encard_eq_eRk]
  gcongr
  refine Indep.encard_le_eRk_of_subset ?_ ?_
  · rw [he.contractElem_indep_iff, insert_sdiff_singleton, insert_eq_of_mem heK]
    exact ⟨fun h ↦ h.2 rfl, hK.indep⟩
  · rw [sdiff_singleton_subset_iff]
    exact hK.subset

/-- **Weak duality for matroid intersection.** A set independent in two matroids `M₁` and `M₂`
has at most `M₁.eRk A + M₂.eRk Aᶜ` elements, for every set `A`. -/
theorem Indep.encard_le_eRk_add_eRk_compl (h₁ : M₁.Indep I) (h₂ : M₂.Indep I) (A : Set α) :
    I.encard ≤ M₁.eRk A + M₂.eRk Aᶜ := by
  rw [← encard_sdiff_add_encard_inter I A, add_comm, sdiff_eq]
  exact add_le_add ((h₁.subset inter_subset_left).encard_le_eRk_of_subset inter_subset_right)
    ((h₂.subset inter_subset_left).encard_le_eRk_of_subset inter_subset_right)

/-- If the sum of ranks `N₁.eRk A + N₂.eRk (E \ A)` is positive for every `A ⊆ E`, some element
is a nonloop of both matroids. -/
private theorem exists_isNonloop_isNonloop {N₁ N₂ : Matroid α} (hE : N₁.E = N₂.E) {k : ℕ}
    (hk : ∀ A ⊆ N₁.E, ((k + 1 : ℕ) : ℕ∞) ≤ N₁.eRk A + N₂.eRk (N₁.E \ A)) :
    ∃ e, N₁.IsNonloop e ∧ N₂.IsNonloop e := by
  by_contra! h
  have h₂ : N₂.eRk (N₁.E \ N₁.loops) = 0 := by
    refine eRk_eq_zero_iff'.2 fun x hx ↦ ?_
    by_contra hx₂
    exact h x (isNonloop_of_not_isLoop hx.1.1 hx.1.2)
      (isNonloop_of_not_isLoop (hE ▸ hx.1.1) hx₂)
  have := hk N₁.loops N₁.loops_subset_ground
  rw [eRk_loops, h₂] at this
  simp at this

/-- Let `e` be a nonloop of two matroids with the same finite ground set `E`, and let
`k + 1 ≤ N₁.eRk A + N₂.eRk (E \ A)` for every `A ⊆ E`. Then this bound also holds for every
`A ⊆ E \ {e}` with `E \ {e}` in place of `E`, or the bound `k` holds for the contractions
`N₁ ／ {e}` and `N₂ ／ {e}`, whose ground set is `E \ {e}`. -/
private theorem forall_delete_or_forall_contract {N₁ N₂ : Matroid α} (hE : N₁.E = N₂.E)
    (hfin : N₁.E.Finite) (he₁ : N₁.IsNonloop e) (he₂ : N₂.IsNonloop e) {k : ℕ}
    (hk : ∀ A ⊆ N₁.E, ((k + 1 : ℕ) : ℕ∞) ≤ N₁.eRk A + N₂.eRk (N₁.E \ A)) :
    (∀ A ⊆ N₁.E \ {e}, ((k + 1 : ℕ) : ℕ∞) ≤ N₁.eRk A + N₂.eRk ((N₁.E \ {e}) \ A)) ∨
      ∀ B ⊆ N₁.E \ {e}, (k : ℕ∞) ≤ (N₁ ／ {e}).eRk B + (N₂ ／ {e}).eRk ((N₁.E \ {e}) \ B) := by
  by_contra! h
  obtain ⟨⟨A, hA, hAk⟩, ⟨B, hB, hBk⟩⟩ := h
  have heA : e ∉ A := fun h ↦ (hA h).2 rfl
  have heB : e ∉ B := fun h ↦ (hB h).2 rfl
  have heE : e ∈ N₁.E := he₁.mem_ground
  -- the two sets to which the original bound is applied
  have hU := hk (insert e (A ∪ B)) (insert_subset heE (union_subset
    (hA.trans sdiff_subset) (hB.trans sdiff_subset)))
  have hI := hk (A ∩ B) (inter_subset_left.trans (hA.trans sdiff_subset))
  have hsub₁ := N₁.eRk_inter_add_eRk_union_le A (insert e B)
  have hsub₂ := N₂.eRk_compl_union_add_eRk_compl_inter_le (insert e A) B
  rw [inter_insert_of_notMem heA, union_insert] at hsub₁
  have hA' : N₁.E \ insert e A = (N₁.E \ {e}) \ A := by rw [sdiff_sdiff, singleton_union]
  have hB' : N₁.E \ B = insert e ((N₁.E \ {e}) \ B) := by
    rw [← insert_sdiff_of_notMem _ heB, insert_sdiff_singleton, insert_eq_of_mem heE]
  rw [← hE, insert_union, insert_inter_of_notMem heB, hA', hB',
    ← he₂.eRk_contractElem_add_one] at hsub₂
  rw [← he₁.eRk_contractElem_add_one B] at hsub₁
  -- all ranks are finite, so the contradiction is arithmetic in `ℕ`
  have : N₁.Finite := ⟨hfin⟩
  have : N₂.Finite := ⟨hE ▸ hfin⟩
  lift N₁.eRk A to ℕ using (N₁.isRkFinite_set _).eRk_lt_top.ne with a
  lift N₂.eRk ((N₁.E \ {e}) \ A) to ℕ using (N₂.isRkFinite_set _).eRk_lt_top.ne with b
  lift N₁.eRk (A ∩ B) to ℕ using (N₁.isRkFinite_set _).eRk_lt_top.ne with p
  lift N₂.eRk (N₁.E \ (A ∩ B)) to ℕ using (N₂.isRkFinite_set _).eRk_lt_top.ne with q
  lift N₁.eRk (insert e (A ∪ B)) to ℕ using (N₁.isRkFinite_set _).eRk_lt_top.ne with r
  lift N₂.eRk (N₁.E \ insert e (A ∪ B)) to ℕ using (N₂.isRkFinite_set _).eRk_lt_top.ne with s
  lift (N₁ ／ {e}).eRk B to ℕ using ((N₁ ／ {e}).isRkFinite_set _).eRk_lt_top.ne with c₁
  lift (N₂ ／ {e}).eRk ((N₁.E \ {e}) \ B) to ℕ using
    ((N₂ ／ {e}).isRkFinite_set _).eRk_lt_top.ne with c₂
  norm_cast at *
  omega

/-- The intersection theorem for two matroids with the same finite ground set `E` of `n`
elements: if `k ≤ N₁.eRk A + N₂.eRk (E \ A)` for every `A ⊆ E`, some set independent in both
matroids has at least `k` elements. -/
private theorem exists_indep_le_encard (n : ℕ) :
    ∀ {N₁ N₂ : Matroid α}, N₁.E = N₂.E → N₁.E.Finite → N₁.E.ncard = n → ∀ k : ℕ,
      (∀ A ⊆ N₁.E, (k : ℕ∞) ≤ N₁.eRk A + N₂.eRk (N₁.E \ A)) →
      ∃ I, N₁.Indep I ∧ N₂.Indep I ∧ (k : ℕ∞) ≤ I.encard := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N₁ N₂ hE hfin hn k hk
  obtain _ | k := k
  · exact ⟨∅, N₁.empty_indep, N₂.empty_indep, by simp⟩
  obtain ⟨e, he₁, he₂⟩ := exists_isNonloop_isNonloop hE hk
  have hlt : (N₁.E \ {e}).ncard < n := hn ▸ ncard_sdiff_singleton_lt_of_mem he₁.mem_ground hfin
  rcases forall_delete_or_forall_contract hE hfin he₁ he₂ hk with hdel | hcon
  · -- the bound survives deleting `e` from both matroids
    obtain ⟨I, hI₁, hI₂, hIk⟩ := ih _ hlt (N₁ := N₁ ↾ (N₁.E \ {e})) (N₂ := N₂ ↾ (N₁.E \ {e}))
      rfl (hfin.subset sdiff_subset) rfl (k + 1) fun A (hA : A ⊆ N₁.E \ {e}) ↦ by
        simpa only [restrict_ground_eq, restrict_eRk_eq N₁ hA, restrict_eRk_eq N₂ sdiff_subset]
          using hdel A hA
    exact ⟨I, (restrict_indep_iff.1 hI₁).1, (restrict_indep_iff.1 hI₂).1, hIk⟩
  · -- the bound, lowered by one, survives contracting `e` in both matroids
    have hground₂ : (N₂ ／ {e}).E = N₁.E \ {e} := by rw [contract_ground, hE]
    obtain ⟨I, hI₁, hI₂, hIk⟩ := ih _ hlt (N₁ := N₁ ／ {e}) (N₂ := N₂ ／ {e})
      (by rw [hground₂, contract_ground]) (hfin.subset sdiff_subset) rfl k fun A hA ↦ by
        simpa only [contract_ground] using hcon A hA
    obtain ⟨heI, hI₁⟩ := he₁.contractElem_indep_iff.1 hI₁
    refine ⟨insert e I, hI₁, (he₂.contractElem_indep_iff.1 hI₂).2, ?_⟩
    rw [encard_insert_of_notMem heI, Nat.cast_succ]
    gcongr

/-- **Edmonds' matroid intersection theorem.** For matroids `M₁` and `M₂` on one type, where `M₁`
has finite ground set, there are a set `I` independent in both and a set `A` with
`I.encard = M₁.eRk A + M₂.eRk Aᶜ`. By `Matroid.Indep.encard_le_eRk_add_eRk_compl`, `I` is then a
largest common independent set and `A` minimizes `M₁.eRk A + M₂.eRk Aᶜ`. -/
theorem exists_indep_encard_eq_eRk_add_eRk_compl (M₁ M₂ : Matroid α) [M₁.Finite] :
    ∃ I A, M₁.Indep I ∧ M₂.Indep I ∧ I.encard = M₁.eRk A + M₂.eRk Aᶜ := by
  set E := M₁.E
  have hfin : E.Finite := M₁.ground_finite
  -- a subset of the ground set minimizing the sum of ranks, with `M₂` restricted to `E`
  obtain ⟨A, hAE, hAmin⟩ := exists_min_image {A | A ⊆ E}
    (fun A ↦ M₁.eRk A + (M₂ ↾ E).eRk (E \ A)) hfin.finite_subsets ⟨∅, empty_subset E⟩
  have : (M₂ ↾ E).Finite := ⟨hfin⟩
  lift M₁.eRk A + (M₂ ↾ E).eRk (E \ A) to ℕ using WithTop.add_ne_top.2
    ⟨(M₁.isRkFinite_set _).eRk_lt_top.ne, ((M₂ ↾ E).isRkFinite_set _).eRk_lt_top.ne⟩ with k hk
  obtain ⟨I, hI₁, hI₂, hIk⟩ :=
    exists_indep_le_encard _ (N₁ := M₁) (N₂ := M₂ ↾ E) rfl hfin rfl k fun B hB ↦ hk ▸ hAmin B hB
  have hI₂ := (restrict_indep_iff.1 hI₂).1
  -- enlarging `A` by the complement of `E` changes neither rank
  refine ⟨I, A ∪ Eᶜ, hI₁, hI₂, le_antisymm (hI₁.encard_le_eRk_add_eRk_compl hI₂ _) ?_⟩
  have h₁ : M₁.eRk (A ∪ Eᶜ) = M₁.eRk A := by
    rw [← eRk_inter_ground, union_inter_distrib_right, compl_inter_self, union_empty,
      inter_eq_self_of_subset_left hAE]
  have h₂ : (A ∪ Eᶜ)ᶜ = E \ A := by rw [compl_union, compl_compl, sdiff_eq, inter_comm]
  rwa [h₁, h₂, ← restrict_eRk_eq M₂ sdiff_subset, ← hk]

end Matroid
