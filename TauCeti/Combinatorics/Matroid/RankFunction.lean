/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import TauCeti.Order.Lattice.Submodular

/-!
# Rank functions of matroids

`TauCeti.exists_matroid_eRk_eq_iff` characterizes the functions on finite sets arising from
`Matroid.eRk`. The construction combines `IndepMatroid.ofFinset` with
`TauCeti.IsSubmodular.union_le_of_insert_le` to prove augmentation and compute rank.
-/

public section

namespace TauCeti

/-- If a cardinality-bounded submodular function agrees with cardinality on a finite set,
then it agrees with cardinality on every subset. -/
theorem eq_card_of_subset_eq_card {α : Type*} [DecidableEq α] {r : Finset α → ℕ}
    (hcard : ∀ S, r S ≤ S.card) (hsub : IsSubmodular r) {I J : Finset α}
    (hJ : r J = J.card) (hIJ : I ⊆ J) : r I = I.card := by
  have h := hsub.apply (J \ I) I
  rw [Finset.sdiff_union_of_subset hIJ, Finset.sdiff_inter_self, hJ] at h
  have hc := Finset.card_sdiff_add_card_eq_card hIJ
  have hd := hcard (J \ I)
  exact (hcard I).antisymm (by omega)

/-- Whitney's characterization of finite-set matroid rank functions: `r` is the restriction of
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
      (fun _ _ hJ hIJ ↦ eq_card_of_subset_eq_card hcard hsub hJ hIJ) haug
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

end TauCeti
