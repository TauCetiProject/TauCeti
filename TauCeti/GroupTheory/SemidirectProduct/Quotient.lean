/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.Action
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Affine actions on cosets

When the action of `M` on `G` descends to `G ⧸ K`, so does the affine action of the
semidirect product. Use `open scoped SemidirectProduct.AffineAction` to enable it.
-/

public section

namespace SemidirectProduct

open scoped AffineAction

variable {G M : Type*} [Group G] [Group M] [MulDistribMulAction M G]
  {K : Subgroup G} [MulAction.QuotientAction M K]

namespace AffineAction

/-- Left translation preserves the coset relation after applying the action of `M`. -/
scoped instance instQuotientAction :
    MulAction.QuotientAction (G ⋊[MulDistribMulAction.toMulAut M G] M) K where
  inv_mul_mem x _ _ h :=
    MulAction.QuotientAction.inv_mul_mem x.left
      (MulAction.QuotientAction.inv_mul_mem x.right h)

end AffineAction

/-- The affine action sends a representative to its translate after applying `M`. -/
-- Compute before simp unfolds the subgroup or rewrites the generic quotient action.
@[simp↓]
theorem smul_mk (x : G ⋊[MulDistribMulAction.toMulAut M G] M) (g : G) :
    x • (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk (x.left * (x.right • g)) :=
  MulAction.Quotient.smul_mk K x g

/-- The affine action on cosets factors as the action of `M` followed by translation. -/
theorem smul_quotient (x : G ⋊[MulDistribMulAction.toMulAut M G] M) (q : G ⧸ K) :
    x • q = x.left • x.right • q := by
  induction q using QuotientGroup.induction_on with | H g =>
    rw [smul_mk, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- A coset is fixed exactly when the displacement of its representative lies in `K`. -/
theorem smul_mk_eq_self_iff (x : G ⋊[MulDistribMulAction.toMulAut M G] M) (g : G) :
    x • (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk g ↔
      g⁻¹ * (x.left * (x.right • g)) ∈ K := by
  rw [smul_mk, eq_comm, QuotientGroup.eq]

end SemidirectProduct
