/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Completing an independent family from a spanning set

An independent family in a finite-dimensional vector space extends to a basis using a
prescribed set of additional vectors, provided the two sets of vectors together span the
space. The basis keeps the original indexing on its left summand; the right summand has
size equal to the codimension.
-/

public section

open Module Set Submodule

namespace LinearIndependent

/-- Complete an independent family `v` to a basis using only new vectors from `s`,
provided `s` and the range of `v` span the space together. -/
theorem exists_sum_basis_of_span_union_eq_top {K V ι : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {v : ι → V} (hv : LinearIndependent K v)
    {s : Set V} (hs : span K (range v ∪ s) = ⊤) :
    ∃ b : Basis (ι ⊕ Fin (finrank K V - Nat.card ι)) K V,
      (∀ i, b (.inl i) = v i) ∧ ∀ j, b (.inr j) ∈ s := by
  classical
  have hsub : range v ⊆ range v ∪ s := subset_union_left
  let b₀ := Basis.extendLe hv.linearIndepOn_id hsub hs.ge
  let u := hv.linearIndepOn_id.extend hsub
  let e : ι ⊕ (u \ range v : Set V) ≃ u :=
    ((Equiv.ofInjective v hv.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.Set.sumDiffSubset (hv.linearIndepOn_id.subset_extend hsub))
  have : Finite u := Module.Finite.finite_basis b₀
  have : Finite ι := Finite.of_injective (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  have : Finite (u \ range v : Set V) :=
    Finite.of_injective (e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
  have hcard := (finrank_eq_nat_card_basis b₀).trans (Nat.card_congr e.symm)
  rw [Nat.card_sum] at hcard
  let : Fintype (u \ range v : Set V) := Fintype.ofFinite _
  let e' : Fin (finrank K V - Nat.card ι) ≃ (u \ range v : Set V) :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; omega)).symm
  refine ⟨b₀.reindex (((Equiv.refl _).sumCongr e').trans e).symm, ?_, ?_⟩
  · intro i
    simp [b₀, e, Basis.reindex_apply, Equiv.Set.sumDiffSubset_apply_inl]
  · intro j
    have hj := (e' j).property
    have hmem := (hv.linearIndepOn_id.extend_subset hsub hj.1).resolve_left hj.2
    simpa [b₀, e, Basis.reindex_apply, Equiv.Set.sumDiffSubset_apply_inr] using hmem

end LinearIndependent
