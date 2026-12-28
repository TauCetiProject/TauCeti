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
that users need not unfold the construction.

In a finite-dimensional vector space (or a finite-dimensional submodule of an arbitrary vector
space) over a division ring, any linearly independent family `v : ι → V` can also be completed to
a basis indexed by `ι ⊕ Fin (finrank - Nat.card ι)` using only new vectors from a prescribed set
`S` that spans the ambient space (or submodule) together with `v`
(`LinearIndependent.exists_basis_sum_fin_of_span_union_eq_top` and
`LinearIndependent.exists_basis_sum_fin_of_span_union_eq`).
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

variable {K V ι : Type*} [DivisionRing K] [AddCommMonoid V] [Module K V]

/-- If a set spans a finite-dimensional vector space together with an independent family, complete
the family to a basis using only new vectors from that set. -/
theorem exists_basis_sum_fin_of_span_union_eq_top [Module.Finite K V]
    {v : ι → V} (hv : LinearIndependent K v) {S : Set V}
    (hS : Submodule.span K (Set.range v ∪ S) = ⊤) :
    ∃ b : Basis (ι ⊕ Fin (finrank K V - Nat.card ι)) K V,
      (∀ i, b (Sum.inl i) = v i) ∧ ∀ j, b (Sum.inr j) ∈ S := by
  classical
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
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
  let : Finite ι := hv.finite
  let : Finite u := b.linearIndependent.finite
  let := Fintype.ofFinite (u \ s : Set V)
  let b' := b.reindex e.symm
  have hcard : Fintype.card (u \ s : Set V) = finrank K V - Nat.card ι := by
    have h := finrank_eq_nat_card_basis b'
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := (u \ s : Set V))] at h
    omega
  let f := Fintype.equivFinOfCardEq hcard
  refine ⟨b'.reindex (Equiv.sumCongr (Equiv.refl ι) f), ?_, ?_⟩
  · intro i
    simp [b', e, b]
  · intro j
    have hj := (f.symm j).property
    simpa [b', b, e] using (hu hj.1).resolve_left hj.2

/-- Submodule version of `LinearIndependent.exists_basis_sum_fin_of_span_union_eq_top`: if a set
`S` spans a finite-dimensional submodule `W` together with a linearly independent family `v`, then
`v` extends to a basis of `W` using only new vectors from `S`. -/
theorem exists_basis_sum_fin_of_span_union_eq {W : Submodule K V} [Module.Finite K W]
    {v : ι → V} (hv : LinearIndependent K v) {S : Set V}
    (hS : Submodule.span K (Set.range v ∪ S) = W) :
    ∃ b : Basis (ι ⊕ Fin (finrank K W - Nat.card ι)) K W,
      (∀ i, (b (Sum.inl i) : V) = v i) ∧ ∀ j, (b (Sum.inr j) : V) ∈ S := by
  have hvW : ∀ i, v i ∈ W := fun i ↦ hS ▸ Submodule.subset_span (Set.mem_union_left S ⟨i, rfl⟩)
  let v' : ι → W := fun i ↦ ⟨v i, hvW i⟩
  have hv' : LinearIndependent K v' := hv.of_comp W.subtype
  have hS' : Submodule.span K (Set.range v' ∪ W.subtype ⁻¹' S) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    have hSW : S ⊆ Set.range W.subtype :=
      fun x hx ↦ ⟨⟨x, hS ▸ Submodule.subset_span (Set.mem_union_right _ hx)⟩, rfl⟩
    rw [Submodule.map_span, Set.image_union, ← Set.range_comp,
      Set.image_preimage_eq_iff.mpr hSW, Submodule.map_top, Submodule.range_subtype]
    simpa only [Function.comp_def, Submodule.subtype_apply, v'] using hS
  obtain ⟨b, hbl, hbr⟩ := hv'.exists_basis_sum_fin_of_span_union_eq_top hS'
  exact ⟨b, fun i ↦ congrArg Subtype.val (hbl i), hbr⟩

end LinearIndependent
