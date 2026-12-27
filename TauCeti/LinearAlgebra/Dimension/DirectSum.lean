/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ranks and direct sums

A module that is the internal direct sum of a finite family of finite free submodules has the sum
of their ranks, `TauCeti.finrank_eq_sum_finrank_of_isInternal`. Finiteness is asked of the
summands rather than of the ambient module: the former is the form available at a call site that
only knows its summands. Over a division ring every summand is free, so this is the familiar
dimension count for vector spaces.

`TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep` is the same count for an independent family
whose supremum need not be the whole module, and
`TauCeti.finrank_biSup_eq_sum_finrank_of_iSupIndep` for the members of such a family indexed by a
finite set. `TauCeti.finrank_iSup_eq_finsum_finrank_of_iSupIndep` is the count for an independent
family indexed by an arbitrary type, written with `finsum`. If infinitely many members are nonzero,
then the supremum has infinite rank and the sum has infinite support, so both sides are zero.

Conversely, over a division ring, subspaces that span a finite-dimensional space and whose
dimensions add up to at most its dimension form an internal direct sum,
`TauCeti.isInternal_of_iSup_eq_top_of_sum_finrank_le`. Likewise, independent subspaces of a
finite-dimensional space span it exactly when their dimensions add up to its dimension,
`TauCeti.iSup_eq_top_iff_sum_finrank_eq_of_iSupIndep`.

`TauCeti.finsum_finrank_eq_finrank_of_isInternal` is the same count for a decomposition indexed by
an arbitrary type, written with `finsum`. A graded
decomposition is usually indexed by `ℤ` even when only finitely many degrees occur, so this is the
form such a decomposition meets.

Mathlib has `Module.finrank_directSum` for the *external* direct sum `⨁ i, M i` and
`DirectSum.IsInternal` for an internal decomposition, but not the rank count that combining
them gives; the bridge is the canonical map `DirectSum.coeLinearMap V`, an isomorphism onto `M`
for an internal decomposition and injective with range `⨆ i, V i` for an independent family.

For the *external* direct sum, `DirectSum.rank_lmap` says that the rank of the direct sum
`DirectSum.lmap f` of a family of linear maps is the sum of their ranks, when every `f i` has a free
range (automatic over a division ring). It is the rank count behind a direct sum of persistence
modules, whose structure maps are such direct sums.
-/

public section

namespace TauCeti

open Module (finrank)

variable {R M ι : Type*}

section Semiring

variable [Semiring R] [StrongRankCondition R] [AddCommMonoid M] [Module R M]
  {V : ι → Submodule R M} [∀ i, Module.Free R (V i)] [∀ i, Module.Finite R (V i)]

/-- **The ranks of the summands of an internal direct sum add up.** -/
theorem finrank_eq_sum_finrank_of_isInternal [Fintype ι] [DecidableEq ι]
    (h : DirectSum.IsInternal V) : finrank R M = ∑ i, finrank R (V i) := by
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) h).finrank_eq,
    Module.finrank_directSum]

end Semiring

section Ring

variable [Ring R] [StrongRankCondition R] [AddCommGroup M] [Module R M]
  {V : ι → Submodule R M} [∀ i, Module.Free R (V i)] [∀ i, Module.Finite R (V i)]

/-- **The rank of the supremum of an independent finite family of submodules is the sum of their
ranks.** Unlike `TauCeti.finrank_eq_sum_finrank_of_isInternal`, the ambient module here is the
supremum of the given family rather than an independently supplied module. -/
theorem finrank_iSup_eq_sum_finrank_of_iSupIndep [Fintype ι] (h : iSupIndep V) :
    finrank R ↥(⨆ i, V i) = ∑ i, finrank R (V i) := by
  classical
  -- `DirectSum.coeLinearMap V` is by definition `DFinsupp.lsum` of the inclusions, whose
  -- injectivity is `iSupIndep.dfinsupp_lsum_injective`; Mathlib's
  -- `DirectSum.IsInternal.submodule_iSupIndep` uses the same identification.
  rw [← DirectSum.range_coeLinearMap,
    LinearMap.finrank_range_of_inj (f := DirectSum.coeLinearMap V) h.dfinsupp_lsum_injective,
    Module.finrank_directSum]

/-- **The rank of the supremum of a finite part of an independent family of submodules is the sum
of their ranks.** -/
theorem finrank_biSup_eq_sum_finrank_of_iSupIndep (h : iSupIndep V) (s : Finset ι) :
    finrank R ↥(⨆ i ∈ s, V i) = ∑ i ∈ s, finrank R (V i) := by
  rw [iSup_subtype', ← Finset.sum_coe_sort s]
  exact finrank_iSup_eq_sum_finrank_of_iSupIndep (V := fun i : s ↦ V i)
    (h.comp Subtype.val_injective)

/-- **The rank of the supremum of an independent family of submodules is the sum of their
ranks**, for a family indexed by an arbitrary type. If infinitely many members are nonzero, then
both sides are zero. -/
theorem finrank_iSup_eq_finsum_finrank_of_iSupIndep (h : iSupIndep V) :
    finrank R ↥(⨆ i, V i) = ∑ᶠ i, finrank R (V i) := by
  have hsupport : (Function.support fun i ↦ finrank R (V i)) = {i | V i ≠ ⊥} := by
    ext i
    simp [Module.finrank_eq_zero_iff_of_free, Submodule.subsingleton_iff_eq_bot]
  by_cases hV : (Function.support fun i ↦ finrank R (V i)).Finite
  · have hsup : ⨆ i ∈ hV.toFinset, V i = ⨆ i, V i := by
      simp only [Set.Finite.mem_toFinset, hsupport, Set.mem_ofPred_eq]
      exact iSup_subtype'.trans (iSup_ne_bot_subtype V)
    rw [finsum_eq_sum_of_support_subset _ hV.coe_toFinset.ge,
      ← finrank_biSup_eq_sum_finrank_of_iSupIndep h, hsup]
  rw [finsum_of_infinite_support hV]
  -- The supremum of any `n` nonzero members has rank at least `n`, so the total rank is infinite.
  refine Cardinal.toNat_apply_of_aleph0_le (Cardinal.aleph0_le.mpr fun n ↦ ?_)
  obtain ⟨s, hs, rfl⟩ := Set.Infinite.exists_subset_card_eq hV n
  have : Module.Finite R ↥(⨆ i ∈ s, V i) :=
    Module.Finite.iff_fg.mpr <| Submodule.fg_biSup s V fun _ _ ↦
      Module.Finite.iff_fg.mp inferInstance
  calc (s.card : Cardinal) ≤ (∑ i ∈ s, finrank R (V i) : ℕ) := by
        rw [Finset.card_eq_sum_ones]
        exact_mod_cast Finset.sum_le_sum fun i hi ↦ Nat.one_le_iff_ne_zero.mpr (hs hi)
    _ = Module.rank R ↥(⨆ i ∈ s, V i) := by
        rw [← finrank_biSup_eq_sum_finrank_of_iSupIndep h, Module.finrank_eq_rank]
    _ ≤ Module.rank R ↥(⨆ i, V i) := Submodule.rank_mono (iSup₂_le fun i _ ↦ le_iSup V i)

/-- **The ranks of the summands of an internal direct sum add up**, for a decomposition indexed by
an arbitrary type. If infinitely many summands are nonzero, then both sides are zero. -/
theorem finsum_finrank_eq_finrank_of_isInternal [DecidableEq ι] (h : DirectSum.IsInternal V) :
    ∑ᶠ i, finrank R (V i) = finrank R M := by
  rw [← finrank_iSup_eq_finsum_finrank_of_iSupIndep h.submodule_iSupIndep,
    h.submodule_iSup_eq_top, finrank_top]

end Ring

section DivisionRing

variable {K : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  {V : ι → Submodule K M}

/-- **Subspaces that span a finite-dimensional vector space and whose dimensions add up to at
most its dimension form an internal direct sum.** This is the converse of
`TauCeti.finrank_eq_sum_finrank_of_isInternal`. -/
theorem isInternal_of_iSup_eq_top_of_sum_finrank_le [Fintype ι] [DecidableEq ι]
    (htop : ⨆ i, V i = ⊤) (hrank : ∑ i, finrank K (V i) ≤ finrank K M) :
    DirectSum.IsInternal V := by
  -- The canonical map `⨁ i, V i → M` is surjective because the `V i` span, and a surjection
  -- from a space of at most the dimension of its target is a bijection.
  have hsurj : Function.Surjective (DirectSum.coeLinearMap V) := by
    rw [← LinearMap.range_eq_top, DirectSum.range_coeLinearMap, htop]
  have hdim : finrank K (DirectSum ι fun i ↦ V i) = finrank K M := by
    have h := LinearMap.finrank_le_finrank_of_surjective hsurj
    rw [Module.finrank_directSum] at h ⊢
    exact le_antisymm hrank h
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

/-- **Independent subspaces of a finite-dimensional vector space span it if and only if their
dimensions add up to its dimension.** -/
theorem iSup_eq_top_iff_sum_finrank_eq_of_iSupIndep [Fintype ι] (h : iSupIndep V) :
    ⨆ i, V i = ⊤ ↔ ∑ i, finrank K (V i) = finrank K M := by
  rw [← finrank_iSup_eq_sum_finrank_of_iSupIndep h]
  exact ⟨fun htop ↦ by rw [htop, finrank_top], Submodule.eq_top_of_finrank_eq⟩

end DivisionRing

end TauCeti

namespace DirectSum

variable {R ι : Type*} {M N : ι → Type*} [Semiring R] [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]

/-- **The rank of a direct sum of linear maps is the sum of their ranks**, when every map has a
free range, as over a division ring. -/
theorem rank_lmap [StrongRankCondition R] (f : ∀ i, M i →ₗ[R] N i)
    [∀ i, Module.Free R (LinearMap.range (f i))] :
    (lmap f).rank = Cardinal.sum fun i ↦ (f i).rank := by
  -- `lmap f` factors as the surjection onto `⨁ i, range (f i)` followed by an injection
  have hcomp : lmap f =
      lmap (fun i ↦ (LinearMap.range (f i)).subtype) ∘ₗ lmap (fun i ↦ (f i).rangeRestrict) := by
    simp_rw [← lmap_comp, LinearMap.subtype_comp_rangeRestrict]
  rw [LinearMap.rank, hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 <|
      (lmap_surjective _).2 fun i ↦ (f i).surjective_rangeRestrict),
    rank_range_of_injective _ ((lmap_injective _).2 fun i ↦ Submodule.injective_subtype _),
    rank_directSum]

end DirectSum
