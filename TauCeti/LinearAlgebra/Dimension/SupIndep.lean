/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# The rank of the supremum of an independent family

The rank of the supremum of an independent family of finite free submodules is the sum of their
ranks, written with `finsum`, for a family indexed by an arbitrary type
(`iSupIndep.finrank_iSup`).

`TauCeti.finrank_iSup_eq_finsum_finrank_of_iSupIndep` is the case in which only finitely many
members are nonzero. If infinitely many are nonzero, then the supremum has infinite rank and the sum
has infinite support, so both sides are zero.
-/

public section

open Module (finrank)

/-- **The rank of the supremum of an independent family of finite free submodules is the sum of
their ranks.** The index type is arbitrary, and infinitely many members may be nonzero: both sides
are then zero. -/
theorem iSupIndep.finrank_iSup {R M ι : Type*} [Ring R] [StrongRankCondition R] [AddCommGroup M]
    [Module R M] {V : ι → Submodule R M} [∀ i, Module.Free R (V i)] [∀ i, Module.Finite R (V i)]
    (h : iSupIndep V) : finrank R ↥(⨆ i, V i) = ∑ᶠ i, finrank R (V i) := by
  by_cases hV : {i | V i ≠ ⊥}.Finite
  · exact TauCeti.finrank_iSup_eq_finsum_finrank_of_iSupIndep h hV
  have hne : {i | V i ≠ ⊥} ⊆ Function.support fun i ↦ finrank R (V i) := fun i hi ↦ by
    have := Submodule.nontrivial_iff_ne_bot.mpr hi
    exact ((Module.finrank_pos_iff_of_free R (V i)).mpr this).ne'
  rw [finsum_of_infinite_support (Set.Infinite.mono hne hV)]
  -- The supremum of any `n` nonzero members has rank at least `n`.
  refine Cardinal.toNat_apply_of_aleph0_le (Cardinal.aleph0_le.mpr fun n ↦ ?_)
  obtain ⟨s, hs, rfl⟩ := Set.Infinite.exists_subset_card_eq hV n
  have : Module.Finite R ↥(⨆ i ∈ s, V i) :=
    Module.Finite.iff_fg.mpr <| Submodule.fg_biSup s V fun _ _ ↦
      Module.Finite.iff_fg.mp inferInstance
  calc (s.card : Cardinal) ≤ (∑ i ∈ s, finrank R (V i) : ℕ) := by
        rw [Finset.card_eq_sum_ones]
        exact_mod_cast Finset.sum_le_sum fun i hi ↦ Nat.one_le_iff_ne_zero.mpr (hne (hs hi))
    _ = Module.rank R ↥(⨆ i ∈ s, V i) := by
        rw [← TauCeti.finrank_biSup_eq_sum_finrank_of_iSupIndep h, Module.finrank_eq_rank]
    _ ≤ Module.rank R ↥(⨆ i, V i) := Submodule.rank_mono (iSup₂_le fun i _ ↦ le_iSup V i)
