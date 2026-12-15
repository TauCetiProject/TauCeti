/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Completing linearly independent families

`Module.Basis.sumExtend hs` completes a linearly independent family `v` to a basis indexed by
`ι ⊕ sumExtendIndex hs`. This file records that the basis restricts to `v` on the left summand, so
that users need not unfold the construction. An independent family can also be completed using
only new vectors from a prescribed set that spans together with the original vectors.
-/

public section

namespace Module.Basis

variable {ι K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {v : ι → V}

/-- The extended basis `Module.Basis.sumExtend hs` agrees with `v` on the left summand. -/
@[simp]
theorem sumExtend_apply_inl (hs : LinearIndependent K v) (i : ι) :
    sumExtend hs (.inl i) = v i := by
  simp only [sumExtend, reindex_apply, coe_extend]
  -- `Module.Basis.sumExtend` decides membership in the range of `v` classically.
  exact congrArg Subtype.val
    (@Equiv.Set.sumDiffSubset_apply_inl _ _ _
      (hs.linearIndepOn_id.subset_extend (Set.subset_univ _)) (Classical.decPred _) _)

end Module.Basis

namespace LinearIndependent

open Module

/-- If a set spans together with an independent family, complete the family to a basis using
only new vectors from that set. -/
theorem exists_basis_sum_fin_of_span_union_eq_top {K V ι : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Fintype ι]
    {v : ι → V} (hv : LinearIndependent K v) {S : Set V}
    (hS : Submodule.span K (Set.range v ∪ S) = ⊤) :
    ∃ b : Basis (ι ⊕ Fin (finrank K V - Fintype.card ι)) K V,
      (∀ i, b (Sum.inl i) = v i) ∧ ∀ j, b (Sum.inr j) ∈ S := by
  classical
  let s := Set.range v
  have hst : s ⊆ s ∪ S := Set.subset_union_left
  have ht : ⊤ ≤ Submodule.span K (s ∪ S) := hS.ge
  let b := Basis.extendLe hv.linearIndepOn_id hst ht
  let u := hv.linearIndepOn_id.extend hst
  have hsu : s ⊆ u := hv.linearIndepOn_id.subset_extend hst
  have hu : u ⊆ s ∪ S := hv.linearIndepOn_id.extend_subset hst
  let e : ι ⊕ (u \ s : Set V) ≃ u :=
    (Equiv.sumCongr (Equiv.ofInjective v hv.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumDiffSubset hsu)
  let : Finite u := b.linearIndependent.finite
  let := Fintype.ofFinite (u \ s : Set V)
  let b' := b.reindex e.symm
  have hcard : Fintype.card (u \ s : Set V) = finrank K V - Fintype.card ι := by
    have h := finrank_eq_card_basis b'
    rw [Fintype.card_sum] at h
    omega
  let f := Fintype.equivFinOfCardEq hcard
  refine ⟨b'.reindex (Equiv.sumCongr (Equiv.refl ι) f), ?_, ?_⟩
  · intro i
    simp [b', e, b]
  · intro j
    have hj := (f.symm j).property
    simpa [b', b, e] using (hu hj.1).resolve_left hj.2

end LinearIndependent
