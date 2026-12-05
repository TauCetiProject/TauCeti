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
For this the rank of a set in a contraction is computed:
`(M ／ C).eRk X + M.eRk C = M.eRk (X ∪ C)`.

## Main declarations

* `Matroid.eRk_contract_add_eRk`: the rank in a contraction.
* `Matroid.IsNonloop.eRk_contractElem_add_one`: the rank in the contraction of a nonloop.
* `Matroid.Indep.encard_le_eRk_add_eRk_compl`, `Matroid.Indep.encard_le_eRk_add_eRk_sdiff`:
  weak duality for matroid intersection.
* `Matroid.exists_indep_encard_eq_eRk_add_eRk_compl`: Edmonds' matroid intersection theorem.
* `Matroid.exists_indep_encard_eq_eRk_add_eRk_sdiff`,
  `Matroid.exists_indep_encard_eq_eRk_sdiff_add_eRk`: the same theorem with `A` inside the
  finite ground set `E` and `E \ A` in place of the complement.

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

/-- The rank of `X` in the contraction `M ／ C`, plus the rank of `C` in `M`, is the rank of
`X ∪ C` in `M`: `(M ／ C).eRk X + M.eRk C = M.eRk (X ∪ C)`. So when `C` has finite rank,
contracting `C` lowers the rank of every set containing `C` by the rank of `C`. -/
theorem eRk_contract_add_eRk (M : Matroid α) (C X : Set α) :
    (M ／ C).eRk X + M.eRk C = M.eRk (X ∪ C) := by
  obtain ⟨J, hJ⟩ := M.exists_isBasis' C
  obtain ⟨K, hK, hJK⟩ := hJ.indep.subset_isBasis'_of_subset (hJ.subset.trans subset_union_right)
  have hKC : (M ／ C).IsBasis' (K \ C) ((X ∪ C) \ C) :=
    hK.contract_isBasis' hJ (hK.indep.subset (union_subset sdiff_subset hJK))
  have hX : (M ／ C).eRk X = (M ／ C).eRk ((X ∪ C) \ C) := by
    rw [union_sdiff_right, ← eRk_inter_ground, ← eRk_inter_ground _ (X \ C), contract_ground]
    congr 1
    grind
  rw [hX, ← hKC.encard_eq_eRk, ← hK.encard_eq_eRk, ← encard_sdiff_add_encard_inter K C]
  congr 1
  refine le_antisymm ?_ ?_
  · rw [← hJ.encard_eq_eRk]
    exact encard_le_encard (subset_inter hJK hJ.subset)
  · exact (hK.indep.subset inter_subset_left).encard_le_eRk_of_subset inter_subset_right

/-- Contracting a nonloop `e` lowers the rank of a set containing `e` by one:
`(M ／ {e}).eRk X + 1 = M.eRk (insert e X)`. -/
theorem IsNonloop.eRk_contractElem_add_one (he : M.IsNonloop e) (X : Set α) :
    (M ／ {e}).eRk X + 1 = M.eRk (insert e X) := by
  rw [← he.eRk_eq, eRk_contract_add_eRk, union_singleton]

/-- **Weak duality for matroid intersection**, relative to a set `E`. A set `I ⊆ E` independent
in two matroids `M₁` and `M₂` has at most `M₁.eRk A + M₂.eRk (E \ A)` elements, for every set
`A`. -/
theorem Indep.encard_le_eRk_add_eRk_sdiff {E : Set α} (h₁ : M₁.Indep I) (h₂ : M₂.Indep I)
    (hIE : I ⊆ E) (A : Set α) : I.encard ≤ M₁.eRk A + M₂.eRk (E \ A) := by
  rw [← encard_sdiff_add_encard_inter I A, add_comm]
  exact add_le_add ((h₁.subset inter_subset_left).encard_le_eRk_of_subset inter_subset_right)
    ((h₂.subset sdiff_subset).encard_le_eRk_of_subset (sdiff_subset_sdiff_left hIE))

/-- **Weak duality for matroid intersection.** A set independent in two matroids `M₁` and `M₂`
has at most `M₁.eRk A + M₂.eRk Aᶜ` elements, for every set `A`. -/
theorem Indep.encard_le_eRk_add_eRk_compl (h₁ : M₁.Indep I) (h₂ : M₂.Indep I) (A : Set α) :
    I.encard ≤ M₁.eRk A + M₂.eRk Aᶜ := by
  simpa only [compl_eq_univ_sdiff] using h₁.encard_le_eRk_add_eRk_sdiff h₂ (subset_univ I) A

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
  have hA' : N₁.E \ insert e A = (N₁.E \ {e}) \ A := by grind
  have hB' : N₁.E \ B = insert e ((N₁.E \ {e}) \ B) := by
    ext x
    by_cases hx : x = e <;> simp [hx, heE, heB]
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
      (by rw [restrict_ground_eq, restrict_ground_eq])
      (by rw [restrict_ground_eq]; exact hfin.subset sdiff_subset) (by rw [restrict_ground_eq])
      (k + 1) fun A hA ↦ by
        rw [restrict_ground_eq] at hA
        simpa only [restrict_ground_eq, restrict_eRk_eq N₁ hA, restrict_eRk_eq N₂ sdiff_subset]
          using hdel A hA
    exact ⟨I, (restrict_indep_iff.1 hI₁).1, (restrict_indep_iff.1 hI₂).1, hIk⟩
  · -- the bound, lowered by one, survives contracting `e` in both matroids
    have hground₂ : (N₂ ／ {e}).E = N₁.E \ {e} := by rw [contract_ground, hE]
    obtain ⟨I, hI₁, hI₂, hIk⟩ := ih _ hlt (N₁ := N₁ ／ {e}) (N₂ := N₂ ／ {e})
      (by rw [hground₂, contract_ground]) (by rw [contract_ground]; exact hfin.subset sdiff_subset)
      (by rw [contract_ground]) k fun A hA ↦ by
        simpa only [contract_ground] using hcon A (by simpa only [contract_ground] using hA)
    obtain ⟨heI, hI₁⟩ := he₁.contractElem_indep_iff.1 hI₁
    refine ⟨insert e I, hI₁, (he₂.contractElem_indep_iff.1 hI₂).2, ?_⟩
    rw [encard_insert_of_notMem heI, Nat.cast_succ]
    gcongr

/-- **Edmonds' matroid intersection theorem**, in the form over the ground set `E` of `M₁`. For
matroids `M₁` and `M₂` on one type, where `M₁` has finite ground set `E`, there are a set `I`
independent in both and a set `A ⊆ E` with `I.encard = M₁.eRk A + M₂.eRk (E \ A)`. -/
theorem exists_indep_encard_eq_eRk_add_eRk_sdiff (M₁ M₂ : Matroid α) [M₁.Finite] :
    ∃ I A, A ⊆ M₁.E ∧ M₁.Indep I ∧ M₂.Indep I ∧ I.encard = M₁.eRk A + M₂.eRk (M₁.E \ A) := by
  set E := M₁.E
  have hfin : E.Finite := M₁.ground_finite
  -- a subset of the ground set minimizing the sum of ranks, with `M₂` restricted to `E`
  obtain ⟨A, hAE, hAmin⟩ := exists_min_image {A | A ⊆ E}
    (fun A ↦ M₁.eRk A + (M₂ ↾ E).eRk (E \ A)) hfin.finite_subsets ⟨∅, empty_subset E⟩
  have : (M₂ ↾ E).Finite := restrict_finite hfin
  lift M₁.eRk A + (M₂ ↾ E).eRk (E \ A) to ℕ using WithTop.add_ne_top.2
    ⟨(M₁.isRkFinite_set _).eRk_lt_top.ne, ((M₂ ↾ E).isRkFinite_set _).eRk_lt_top.ne⟩ with k hk
  obtain ⟨I, hI₁, hI₂, hIk⟩ :=
    exists_indep_le_encard _ (N₁ := M₁) (N₂ := M₂ ↾ E) restrict_ground_eq.symm hfin rfl k
      fun B hB ↦ hk ▸ hAmin B (mem_ofPred.2 hB)
  have hI₂ := (restrict_indep_iff.1 hI₂).1
  refine ⟨I, A, hAE, hI₁, hI₂, le_antisymm ?_ ?_⟩
  · exact hI₁.encard_le_eRk_add_eRk_sdiff hI₂ hI₁.subset_ground A
  rwa [← restrict_eRk_eq M₂ (sdiff_subset : E \ A ⊆ E), ← hk]

/-- **Edmonds' matroid intersection theorem**, in the form over the ground set `E` of `M₂`. For
matroids `M₁` and `M₂` on one type, where `M₂` has finite ground set `E`, there are a set `I`
independent in both and a set `A ⊆ E` with `I.encard = M₁.eRk (E \ A) + M₂.eRk A`. -/
theorem exists_indep_encard_eq_eRk_sdiff_add_eRk (M₁ M₂ : Matroid α) [M₂.Finite] :
    ∃ I A, A ⊆ M₂.E ∧ M₁.Indep I ∧ M₂.Indep I ∧ I.encard = M₁.eRk (M₂.E \ A) + M₂.eRk A := by
  obtain ⟨I, A, hA, hI₂, hI₁, hI⟩ := exists_indep_encard_eq_eRk_add_eRk_sdiff M₂ M₁
  exact ⟨I, A, hA, hI₁, hI₂, hI.trans (add_comm _ _)⟩

/-- **Edmonds' matroid intersection theorem.** For matroids `M₁` and `M₂` on one type, where `M₁`
has finite ground set, there are a set `I` independent in both and a set `A` with
`I.encard = M₁.eRk A + M₂.eRk Aᶜ`. By `Matroid.Indep.encard_le_eRk_add_eRk_compl`, `I` is then a
largest common independent set and `A` minimizes `M₁.eRk A + M₂.eRk Aᶜ`. -/
theorem exists_indep_encard_eq_eRk_add_eRk_compl (M₁ M₂ : Matroid α) [M₁.Finite] :
    ∃ I A, M₁.Indep I ∧ M₂.Indep I ∧ I.encard = M₁.eRk A + M₂.eRk Aᶜ := by
  obtain ⟨I, A, -, hI₁, hI₂, hI⟩ := exists_indep_encard_eq_eRk_add_eRk_sdiff M₁ M₂
  -- enlarging `A` by the complement of the ground set of `M₁` changes neither rank
  refine ⟨I, A ∪ M₁.Eᶜ, hI₁, hI₂, ?_⟩
  have h₁ : M₁.eRk (A ∪ M₁.Eᶜ) = M₁.eRk A := by
    rw [← eRk_inter_ground, ← M₁.eRk_inter_ground A]
    congr 1
    grind
  have h₂ : (A ∪ M₁.Eᶜ)ᶜ = M₁.E \ A := by grind
  rw [hI, h₁, h₂]

end Matroid
