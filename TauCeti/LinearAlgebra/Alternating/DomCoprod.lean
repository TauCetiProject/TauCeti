/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.GroupTheory.Perm.Finite

/-!
# The exterior product of alternating maps on complementary vectors

Mathlib's `AlternatingMap.domCoprod` is the exterior product of alternating maps, a sum over
shuffles. If the first factor vanishes as soon as one of its arguments is one of the vectors `v j`,
then on the vectors `u i` followed by the `v j` only the trivial shuffle contributes. This applies
to forms pulled back from the two factors of a product.

The continuous counterpart, for the paired wedge and with the vanishing condition on the second
factor, is `ContinuousAlternatingMap.pairedWedge_apply_append_of_forall`.

## Main results

* `AlternatingMap.domCoprod_apply_sumElim`: the value `a u ⊗ b v`.
-/

public section

open Equiv TensorProduct

namespace AlternatingMap

variable {R M N₁ N₂ ιa ιb : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] [Fintype ιa] [Fintype ιb]
  [DecidableEq ιa] [DecidableEq ιb]

/-- **The exterior product on complementary vectors.** If the alternating map `a` vanishes as soon
as one of its arguments is one of the vectors `v j`, the exterior product of `a` and `b` takes the
value `a u ⊗ b v` on the vectors `u i` followed by the vectors `v j`. -/
theorem domCoprod_apply_sumElim (a : M [⋀^ιa]→ₗ[R] N₁) (b : M [⋀^ιb]→ₗ[R] N₂) (u : ιa → M)
    (v : ιb → M) (h : ∀ (w : ιa → M) (i : ιa) (j : ιb), w i = v j → a w = 0) :
    a.domCoprod b (Sum.elim u v) = a u ⊗ₜ b v := by
  rw [domCoprod_apply, _root_.sum_apply]
  refine (Fintype.sum_eq_single (Quotient.mk'' 1) fun σ hσ ↦ ?_).trans
    (by simp [domCoprod.summand_mk''])
  induction σ using Quotient.inductionOn with | h σ
  -- A shuffle other than the trivial one puts some `v j` among the arguments of `a`.
  obtain ⟨i, j, hij⟩ : ∃ i j, σ (.inl i) = .inr j := by
    by_contra! hne
    refine hσ (Quotient.sound' (QuotientGroup.leftRel_apply.2 ?_)).symm
    rw [inv_one, one_mul]
    refine Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ?_
    rintro _ ⟨i, rfl⟩
    rcases hi : σ (.inl i) with i' | j
    · exact ⟨i', rfl⟩
    · exact absurd hi (hne i j)
  have h0 : a (fun i ↦ Sum.elim u v (σ (.inl i))) = 0 := h _ i j (by simp [hij])
  simp [domCoprod.summand_mk'', h0]

end AlternatingMap
