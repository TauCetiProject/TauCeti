/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Bases of a product of additive subgroups

Let `A` and `B` be additive subgroups of `V` and `W`, with bases over `ℤ`. The two bases side by
side are a basis of the subgroup `A.prod B` of `V × W`. This is the basis of a direct sum of two
lattices.

## Main definitions

* `Module.Basis.addSubgroupProd`: the basis of `A.prod B` which two bases of `A` and `B` give.

## Main results

* `Subgroup.coe_prodEquiv_symm_apply` and `AddSubgroup.coe_prodEquiv_symm_apply`: the inverse of
  the equivalence `A.prod B ≃ A × B` on underlying elements.
* `Module.Basis.coe_addSubgroupProd_inl`, `Module.Basis.coe_addSubgroupProd_inr`: its vectors, in
  `V × W`.
-/

public section

/-- The inverse of `Subgroup.prodEquiv` sends a pair to the pair of the underlying elements. -/
@[to_additive (attr := simp) /-- The inverse of `AddSubgroup.prodEquiv` sends a pair to the pair of
the underlying elements. -/]
theorem Subgroup.coe_prodEquiv_symm_apply {G N : Type*} [Group G] [Group N] {H : Subgroup G}
    {K : Subgroup N} (p : H × K) :
    (((H.prodEquiv K).symm p : H.prod K) : G × N) = (↑p.1, ↑p.2) :=
  rfl

namespace Module.Basis

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] {A : AddSubgroup V} {B : AddSubgroup W}
  {η θ : Type*} (b : Basis η ℤ A) (b' : Basis θ ℤ B)

/-- The two bases of `A` and `B` side by side, as a basis of `A.prod B`. -/
noncomputable def addSubgroupProd : Basis (η ⊕ θ) ℤ (A.prod B) :=
  (b.prod b').map (A.prodEquiv B).symm.toIntLinearEquiv

/-- The first vectors of the basis of `A.prod B` are those of the basis of `A`. -/
@[simp]
theorem coe_addSubgroupProd_inl (i : η) :
    (b.addSubgroupProd b' (.inl i) : V × W) = (↑(b i), 0) := by
  simp [addSubgroupProd]

/-- The last vectors of the basis of `A.prod B` are those of the basis of `B`. -/
@[simp]
theorem coe_addSubgroupProd_inr (j : θ) :
    (b.addSubgroupProd b' (.inr j) : V × W) = (0, ↑(b' j)) := by
  simp [addSubgroupProd]

end Module.Basis
