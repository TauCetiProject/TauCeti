/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Data.Finset.Interval

/-!
# Rank functions of matroids

`TauCeti.exists_matroid_eRk_eq_iff` characterizes the functions on finite sets arising from
`Matroid.eRk`. The construction combines `IndepMatroid.ofFinset` with
`TauCeti.IsSubmodular.union_le_of_insert_le` to prove augmentation and compute rank.

`TauCeti.rank_axioms_iff_local` relates the global rank axioms to Whitney's local axioms.
`TauCeti.exists_matroid_eRk_eq_iff_local` thus tests for a rank function using only the empty
set and insertions of one or two elements.
Three examples show that the global axioms are independent. On any nonempty type,
`TauCeti.exists_matroid_eRk_eq_min_card_one` gives a matroid whose bases are exactly the
singletons, and `TauCeti.not_injective_matroid_eRk` shows that even the ranks of all sets
do not determine the matroid.

## References

* Hassler Whitney, *On the Abstract Properties of Linear Dependence* (1935), for the local
  rank axioms (R1)–(R3).
-/

public section

namespace TauCeti

/-- The global characterization of finite-set matroid rank functions: `r` is the restriction of
`Matroid.eRk` to finite sets if and only if `r` is bounded by cardinality, monotone, and
submodular. The ambient type need not be finite. For the rank inequalities, see Goemans,
*Matroid Optimization*, (R1)–(R3) and Lemma 4.3. -/
theorem exists_matroid_eRk_eq_iff {α : Type*} [DecidableEq α] {r : Finset α → ℕ} :
    (∃ M : Matroid α, ∀ S : Finset α, M.eRk (S : Set α) = r S) ↔
      (∀ S, r S ≤ S.card) ∧ Monotone r ∧ IsSubmodular r := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨fun S ↦ ?_, fun S T hST ↦ ?_, (isSubmodular_def r).mpr fun S T ↦ ?_⟩
    · have h := M.eRk_le_encard (S : Set α)
      rwa [hM, Set.encard_coe_eq_coe_finsetCard, ENat.natCast_le_natCast] at h
    · simpa only [hM, ENat.natCast_le_natCast] using M.eRk_mono (Finset.coe_subset.mpr hST)
    · simpa only [← Finset.coe_inter, ← Finset.coe_union, hM, ← ENat.natCast_add,
        ENat.natCast_le_natCast, add_comm] using M.eRk_inter_add_eRk_union_le (S : Set α) T
  · rintro ⟨hcard, hmono, hsub⟩
    have hspan (I J : Finset α) (h : ∀ e ∈ J, r (insert e I) ≤ r I) : r J ≤ r I :=
      (hmono Finset.subset_union_right).trans
        (hsub.union_le_of_insert_le fun e he ↦ h e (Finset.mem_sdiff.mp he).1)
    have hinsert {I : Finset α} {e : α} (hI : r I = I.card)
        (h : e ∉ I → r (insert e I) ≠ (insert e I).card) : r (insert e I) ≤ r I := by
      by_cases he : e ∈ I
      · rw [Finset.insert_eq_of_mem he]
      · have hl := lt_of_le_of_ne (hcard (insert e I)) (h he)
        simpa only [Finset.card_insert_of_notMem he, ← hI, Nat.lt_succ_iff] using hl
    have haug ⦃I J : Finset α⦄ (hI : r I = I.card) (hJ : r J = J.card) (hlt : I.card < J.card) :
        ∃ e ∈ J, e ∉ I ∧ r (insert e I) = (insert e I).card := by
      by_contra! h
      have hu := hspan I J fun e he ↦ hinsert hI (h e he)
      omega
    let N := IndepMatroid.ofFinset Set.univ (fun S ↦ r S = S.card)
      (Nat.le_antisymm (hcard ∅) (Nat.zero_le _))
      (fun _ _ hJ hIJ ↦ hsub.eq_card_of_subset hcard hJ hIJ) haug
      (fun _ _ ↦ Set.subset_univ _)
    have hN (I : Finset α) : N.matroid.Indep (I : Set α) ↔ r I = I.card := by
      simp only [N, IndepMatroid.matroid_indep_iff, IndepMatroid.ofFinset_indep]
    refine ⟨N.matroid, fun S ↦ ?_⟩
    obtain ⟨B, hB⟩ := N.matroid.exists_isBasis' (S : Set α)
    lift B to Finset α using S.finite_toSet.subset hB.subset
    have hI := (hN B).mp hB.indep
    have hBS : B ⊆ S := Finset.coe_subset.mp hB.subset
    have hu := hspan B S fun e he ↦ hinsert hI fun heB hi ↦
      hB.insert_not_indep ⟨he, heB⟩ (by simpa only [Finset.coe_insert] using (hN _).mpr hi)
    rw [hB.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, ← hI, (hmono hBS).antisymm hu]

section Local

variable {α : Type*} [DecidableEq α] {r : Finset α → ℕ}

/-- The global rank axioms (the cardinality bound, monotonicity and submodularity) are
equivalent to Whitney's local axioms. The empty set has rank zero, inserting an element
increases rank by zero or one, and two elements that individually leave rank unchanged also
leave it unchanged together. -/
theorem rank_axioms_iff_local :
    ((∀ S, r S ≤ S.card) ∧ Monotone r ∧ IsSubmodular r) ↔
      r ∅ = 0 ∧
      (∀ S e, r S ≤ r (insert e S) ∧ r (insert e S) ≤ r S + 1) ∧
      ∀ S e f, r (insert e S) = r S → r (insert f S) = r S →
        r (insert e (insert f S)) = r S := by
  constructor
  · rintro ⟨hcard, hmono, hsub⟩
    refine ⟨by simpa using hcard ∅, fun S e ↦ ⟨hmono (Finset.subset_insert e S), ?_⟩,
      fun S e f he hf ↦ ?_⟩
    · have h := hsub.apply S {e}
      rw [Finset.union_singleton] at h
      have h₁ : r {e} ≤ 1 := by simpa using hcard {e}
      omega
    · have h : r (S ∪ {e, f}) = r S :=
        le_antisymm (hsub.union_le_of_insert_le (by grind)) (hmono Finset.subset_union_left)
      simpa only [Finset.union_insert, Finset.union_singleton] using h
  · rintro ⟨hzero, hstep, hpair⟩
    have hmono : Monotone r :=
      Finset.monotone_iff_forall_le_insert.mpr fun S e _ ↦ (hstep S e).1
    refine ⟨fun S ↦ ?_, hmono, ?_⟩
    · induction S using Finset.induction_on with
      | empty => simp [hzero]
      | insert e S he ih =>
        rw [Finset.card_insert_of_notMem he]
        exact (hstep S e).2.trans (Nat.succ_le_succ ih)
    · apply isSubmodular_iff_insert_insert_add_le.mpr
      intro S e f _ _ _
      -- If both gains vanish, use the pair axiom. Otherwise one gain is already one.
      have he := hstep S e
      have hf := hstep S f
      have hef := (hstep (insert f S) e).2
      have hfe := (hstep (insert e S) f).2
      rw [Finset.insert_comm] at hfe
      have := hpair S e f
      omega

/-- A function on finite sets is the restriction of a matroid rank function exactly when it
satisfies the local rank axioms. The ambient type need not be finite. -/
theorem exists_matroid_eRk_eq_iff_local :
    (∃ M : Matroid α, ∀ S : Finset α, M.eRk (S : Set α) = r S) ↔
      r ∅ = 0 ∧
      (∀ S e, r S ≤ r (insert e S) ∧ r (insert e S) ≤ r S + 1) ∧
      ∀ S e f, r (insert e S) = r S → r (insert f S) = r S →
        r (insert e (insert f S)) = r S :=
  exists_matroid_eRk_eq_iff.trans rank_axioms_iff_local

end Local

/-! ## Examples -/

/-- On a nonempty type there is a matroid with finite-set ranks `min S.card 1` whose bases
are exactly the singletons. -/
theorem exists_matroid_eRk_eq_min_card_one (α : Type*) [Nonempty α] :
    ∃ M : Matroid α, (∀ S : Finset α, M.eRk (S : Set α) = ↑(min S.card 1)) ∧
      ∀ B, M.IsBase B ↔ ∃ e, B = {e} := by
  classical
  obtain ⟨M, hM⟩ := (exists_matroid_eRk_eq_iff_local (r := fun S : Finset α ↦ min S.card 1)).mpr
    ⟨by simp, fun S e ↦ by simp, fun S e f he _ ↦ by simpa using he⟩
  have hbase (e : α) : M.IsBase {e} := by
    have hi : M.Indep {e} := by
      rw [Matroid.indep_singleton, ← Matroid.eRk_singleton_eq_one_iff]
      simpa using hM {e}
    refine hi.isBase_of_forall_insert fun f hf h ↦ ?_
    have hfe : f ≠ e := by simpa using hf.2
    simpa [h.eRk_eq_encard, Set.encard_pair hfe] using hM {f, e}
  refine ⟨M, hM, fun B ↦ ⟨fun hB ↦ ?_, ?_⟩⟩
  · obtain ⟨e⟩ := ‹Nonempty α›
    rw [← Set.encard_eq_one, hB.encard_eq_encard_of_isBase (hbase e), Set.encard_singleton]
  · rintro ⟨e, rfl⟩
    exact hbase e

/-- Giving rank one only to the pair violates submodularity even though the function is
monotone and bounded by cardinality. -/
example :
    let r : Finset Bool → ℕ := fun S ↦ if 2 ≤ S.card then 1 else 0
    (∀ S, r S ≤ S.card) ∧ Monotone r ∧ ¬ IsSubmodular r ∧
      ¬ ∃ M : Matroid Bool, ∀ S : Finset Bool, M.eRk (S : Set Bool) = r S := by
  intro r
  have h : ¬ IsSubmodular r := fun hsub ↦ by simpa [r] using hsub.apply {true} {false}
  rw [exists_matroid_eRk_eq_iff]
  exact ⟨by decide, Finset.monotone_iff_forall_le_insert.mpr (by decide), h, fun h' ↦ h h'.2.2⟩

/-- Doubling the rank-one function preserves monotonicity and submodularity but violates
the cardinality bound on every singleton. -/
example {α : Type*} [DecidableEq α] (e : α) :
    let r : Finset α → ℕ := fun S ↦ 2 * min S.card 1
    Monotone r ∧ IsSubmodular r ∧ r {e} = 2 ∧ ({e} : Finset α).card < r {e} := by
  intro r
  have : Nonempty α := ⟨e⟩
  obtain ⟨M, hM, -⟩ := exists_matroid_eRk_eq_min_card_one α
  obtain ⟨-, hmono, hsub⟩ := exists_matroid_eRk_eq_iff.mp ⟨M, hM⟩
  exact ⟨hmono.const_mul' 2, by simpa only [r, two_mul] using hsub.add hsub, by simp [r]⟩

/-- Giving rank one only to singletons on a two-element type violates monotonicity. -/
example :
    let r : Finset Bool → ℕ := fun S ↦ if S.card = 1 then 1 else 0
    (∀ S, r S ≤ S.card) ∧ IsSubmodular r ∧ ¬ Monotone r := by
  intro r
  refine ⟨?_, (isSubmodular_def r).mpr ?_, fun h ↦ ?_⟩
  · decide
  · decide
  · simpa [r] using h (Finset.subset_insert true {false})

/-- On a nonempty type the ranks of all sets do not determine the matroid. The empty
matroid and the all-loop matroid on the whole type both have constant rank zero. -/
theorem not_injective_matroid_eRk (α : Type*) [Nonempty α] :
    ¬ Function.Injective (Matroid.eRk (α := α)) := by
  refine Function.not_injective_iff.mpr ⟨Matroid.emptyOn α, Matroid.loopyOn Set.univ, ?_, ?_⟩
  · funext X
    rw [← Matroid.loopyOn_empty, Matroid.eRk_loopyOn, Matroid.eRk_loopyOn]
  · intro h
    simpa using Matroid.ground_eq_empty_iff.mpr h.symm

end TauCeti
