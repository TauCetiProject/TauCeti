/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import TauCeti.Order.Chain

/-!
# Ranks of flats and natural-number truncations of the rank function

This file bounds the natural number `(M.eRk X).toNat`, which serves as the rank of `X` in
rank-generating invariants of finite matroids such as the Tutte polynomial, and characterises the
independent and the spanning sets through it.

It also gives rank interpolation inside a flat and strict increase of rank above a
finite-rank flat. In a matroid of finite rank, the natural-number rank is injective
on each chain of flats, so every such chain is finite.

## Main declarations

* `Matroid.toNat_eRk_le_card`: the rank of a finite set is at most its cardinality.
* `Matroid.toNat_eRk_le_toNat_eRank`: in a matroid of finite rank, the rank of a set is at most
  the rank of the matroid.
* `Matroid.toNat_eRk_le_toNat_eRk_add_card_sdiff`: adding the elements of a finite set `B` outside
  a finite set `A` raises the rank by at most their number, `r(B) ≤ r(A) + |B \ A|`.
* `Matroid.toNat_eRk_dual_add_toNat_eRank`: the rank in the dual of a finite subset `X` of the
  ground set satisfies `r✶(X) + r(E) = r(E \ X) + |X|`, in natural numbers.
* `Matroid.indep_iff_toNat_eRk_eq_card`: a finite set is independent exactly when its rank is its
  cardinality.
* `Matroid.spanning_iff_toNat_eRk_eq_toNat_eRank`: in a matroid of finite rank, a subset of the
  ground set is spanning exactly when its rank is the rank of the matroid.
-/

public section

namespace Matroid

variable {α : Type*} (M : Matroid α)

/-- The rank of a finite set is at most its cardinality. -/
lemma toNat_eRk_le_card (A : Finset α) : (M.eRk A).toNat ≤ A.card := by
  have h := M.eRk_le_encard A
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  simpa using ENat.toNat_le_toNat h (ENat.natCast_ne_top _)

/-- In a matroid of finite rank, the rank of a set is at most the rank of the matroid. -/
lemma toNat_eRk_le_toNat_eRank [M.RankFinite] (X : Set α) : (M.eRk X).toNat ≤ M.eRank.toNat :=
  ENat.toNat_le_toNat (M.eRk_le_eRank X) (M.eRank_ne_top_iff.2 inferInstance)

/-- The rank of a finite set `B` is at most the rank of a finite set `A` plus the number of
elements of `B` outside `A`, that is, `r(B) ≤ r(A) + |B \ A|`. -/
lemma toNat_eRk_le_toNat_eRk_add_card_sdiff [DecidableEq α] (A B : Finset α) :
    (M.eRk B).toNat ≤ (M.eRk A).toNat + (B \ A).card := by
  have h : M.eRk B ≤ M.eRk A + (B \ A).card := by
    calc M.eRk B ≤ M.eRk (A ∪ (B \ A : Finset α)) := M.eRk_mono (by simp)
      _ ≤ _ := by
        rw [← Set.encard_coe_eq_coe_finsetCard]
        exact M.eRk_union_le_eRk_add_encard _ _
  have hA : M.eRk A ≠ ⊤ := ((M.eRk_le_encard A).trans_lt A.finite_toSet.encard_lt_top).ne
  rw [← ENat.toNat_natCast (B \ A).card, ← ENat.toNat_add hA (ENat.natCast_ne_top _)]
  exact ENat.toNat_le_toNat h (by simp [hA])

/-- In a matroid of finite rank, the rank in the dual `M✶` of a finite subset `X` of the ground
set satisfies `r✶(X) + r(E) = r(E \ X) + |X|`, in natural numbers. -/
lemma toNat_eRk_dual_add_toNat_eRank [M.RankFinite] {X : Set α} (hX : X.Finite)
    (hXE : X ⊆ M.E := by aesop_mat) :
    (M✶.eRk X).toNat + M.eRank.toNat = (M.eRk (M.E \ X)).toNat + X.ncard := by
  have hr : M.eRank ≠ ⊤ := M.eRank_ne_top_iff.2 inferInstance
  have hd : M✶.eRk X ≠ ⊤ := ((M✶.eRk_le_encard X).trans_lt hX.encard_lt_top).ne
  rw [Set.ncard_def, ← ENat.toNat_add hd hr, ← ENat.toNat_add (M.isRkFinite_set _).eRk_lt_top.ne
    hX.encard_lt_top.ne, M.eRk_dual_add_eRank X]

/-- A finite set is independent exactly when its natural-number rank is its cardinality. -/
lemma indep_iff_toNat_eRk_eq_card (A : Finset α) : M.Indep A ↔ (M.eRk A).toNat = A.card := by
  have hA : M.eRk A ≠ ⊤ := ((M.eRk_le_encard A).trans_lt A.finite_toSet.encard_lt_top).ne
  rw [indep_iff_eRk_eq_encard_of_finite A.finite_toSet, Set.encard_coe_eq_coe_finsetCard,
    ← ENat.natCast_toNat hA, Nat.cast_inj, ENat.toNat_natCast]

/-- In a matroid of finite rank, a subset of the ground set is spanning exactly when its
natural-number rank is the rank of the matroid. -/
lemma spanning_iff_toNat_eRk_eq_toNat_eRank [M.RankFinite] {X : Set α}
    (hX : X ⊆ M.E := by aesop_mat) : M.Spanning X ↔ (M.eRk X).toNat = M.eRank.toNat := by
  have hr : M.eRank ≠ ⊤ := M.eRank_ne_top_iff.2 inferInstance
  rw [spanning_iff_eRk_le hX, (M.eRk_le_eRank X).ge_iff_eq]
  refine ⟨congrArg ENat.toNat, fun h ↦ ?_⟩
  rw [← ENat.natCast_toNat (M.isRkFinite_set X).eRk_lt_top.ne, h, ENat.natCast_toNat hr]

variable {M} {X F : Set α}

/-- Every intermediate rank occurs among the flats between a subset and a
flat containing it. This includes infinite rank. -/
theorem IsFlat.exists_isFlat_eRk_eq (hF : M.IsFlat F) (hXF : X ⊆ F) {n : ℕ∞}
    (hX : M.eRk X ≤ n) (hn : n ≤ M.eRk F) :
    ∃ G, M.IsFlat G ∧ X ⊆ G ∧ G ⊆ F ∧ M.eRk G = n := by
  obtain ⟨I, J, hI, hJ, hIJ⟩ := M.exists_isBasis_subset_isBasis hXF hF.subset_ground
  obtain ⟨K, hIK, hKJ, hK⟩ := Set.exists_superset_subset_encard_eq hIJ
    (hI.encard_eq_eRk.trans_le hX) (hn.trans_eq hJ.eRk_eq_encard)
  exact ⟨_, M.isFlat_closure K, hI.subset_closure.trans (M.closure_mono hIK),
    (M.closure_mono (hKJ.trans hJ.subset)).trans_eq hF.closure,
    by rw [eRk_closure_eq, (hJ.indep.subset hKJ).eRk_eq_encard, hK]⟩

/-- Strictly enlarging a finite-rank flat inside the ground set increases rank. -/
theorem IsFlat.eRk_lt_of_ssubset (hF : M.IsFlat F) (hfin : M.IsRkFinite F)
    (hFX : F ⊂ X) (hX : X ⊆ M.E := by aesop_mat) : M.eRk F < M.eRk X := by
  by_contra! h
  have he := hfin.closure_eq_closure_of_subset_of_eRk_ge_eRk hFX.subset h
  exact hFX.not_subset ((M.subset_closure X hX).trans_eq (he.symm.trans hF.closure))

end Matroid

variable {α : Type*} {M : Matroid α} [M.RankFinite] {C : Set (Set α)}

/-- In finite rank, distinct flats in a chain have distinct natural-number ranks. -/
theorem IsChain.injOn_toNat_eRk (hC : IsChain (· ⊆ ·) C) (hflat : ∀ F ∈ C, M.IsFlat F) :
    Set.InjOn (fun F ↦ (M.eRk F).toNat) C := by
  refine hC.injOn_of_strictMonoOn ?_
  intro F hF G hG hFG
  have hr (X) := ENat.natCast_toNat (M.isRkFinite_set X).eRk_lt_top.ne
  rw [← Nat.cast_lt (α := ℕ∞), hr, hr]
  exact (hflat F hF).eRk_lt_of_ssubset (M.isRkFinite_set _) hFG (hflat G hG).subset_ground

/-- Every chain of flats of a finite-rank matroid is finite. -/
theorem IsChain.finite_of_isFlat (hC : IsChain (· ⊆ ·) C) (hflat : ∀ F ∈ C, M.IsFlat F) :
    C.Finite :=
  Set.Finite.of_injOn (fun F _ ↦ M.toNat_eRk_le_toNat_eRank F) (hC.injOn_toNat_eRk hflat)
    (Set.finite_Iic_nat M.eRank.toNat)
