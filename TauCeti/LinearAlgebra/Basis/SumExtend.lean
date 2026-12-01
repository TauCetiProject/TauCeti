/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Order.Sum.Order
import Mathlib.SetTheory.Cardinal.Order

/-!
# The original vectors of `Module.Basis.sumExtend`

`Module.Basis.sumExtend hs` completes a linearly independent family `v` to a basis indexed by
`ι ⊕ sumExtendIndex hs`. This file records that the basis restricts to `v` on the left summand, so
that users need not unfold the construction. An ordered independent family disjoint from a
submodule can also be extended to an ordered basis of a complement of that submodule.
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

namespace Submodule

/-- A linearly independent family whose span is disjoint from `B` extends to an ordered basis of a
complement of `B`, with the original index set embedded in the basis index set in order. -/
theorem exists_ordered_basis_isCompl {K : Type*} {V : Type v} {ι : Type u}
    [DivisionRing K] [AddCommGroup V] [Module K V] [LinearOrder ι] {B : Submodule K V}
    {w : ι → V} {s : Set ι} (hw : LinearIndepOn K w s)
    (hB : Disjoint (Submodule.span K (w '' s)) B) :
    ∃ (σ : Type (max u v)) (_ : LinearOrder σ) (A : Submodule K V) (_ : IsCompl A B)
      (b : Module.Basis σ K A) (inl : s ↪o σ), ∀ i : s, (b (inl i) : V) = w i := by
  classical
  let W := Submodule.span K (w '' s)
  obtain ⟨A, hA⟩ := Submodule.exists_isCompl (W ⊔ B)
  have hcompl : IsCompl (W ⊔ A) B := by
    simpa only [sup_comm] using hB.isCompl_sup_left_of_isCompl_sup_right hA.symm
  let w' (i : s) : ↥(W ⊔ A) :=
    ⟨w i, (le_sup_left : W ≤ W ⊔ A) (subset_span (Set.mem_image_of_mem _ i.property))⟩
  have hw' : LinearIndependent K w' := LinearIndependent.of_comp (W ⊔ A).subtype hw
  let κ := Module.Basis.sumExtendIndex hw'
  let _ : LinearOrder κ := IsWellOrder.linearOrder WellOrderingRel
  let b := (Module.Basis.sumExtend hw').reindex (toLex : s ⊕ κ ≃ s ⊕ₗ κ)
  let inl : s ↪o s ⊕ₗ κ :=
    (RelEmbedding.sumLexInl (· ≤ ·) (· ≤ ·)).trans Sum.Lex.toLexRelIsoLE.toRelEmbedding
  refine ⟨_, inferInstance, _, hcompl, b, inl, fun i ↦ ?_⟩
  have hi : inl i = toLex (Sum.inl i) := rfl
  rw [hi]
  dsimp only [b]
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.sumExtend_apply_inl]

end Submodule
