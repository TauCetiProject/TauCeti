/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Prod
import TauCeti.Algebra.Group.Subgroup.Prod.Equiv

/-!
# Bases of a product of additive subgroups

Let `A` and `B` be additive subgroups of `V` and `W`, with bases over `ℤ`. The two bases side by
side are a basis of the subgroup `A.prod B` of `V × W`. This is the basis of a direct sum of two
lattices.

## Main definitions

* `Module.Basis.addSubgroupProd`: the basis of `A.prod B` which two bases of `A` and `B` give.

## Main results

* `Module.Basis.coe_addSubgroupProd_inl`, `Module.Basis.coe_addSubgroupProd_inr`: its vectors, in
  `V × W`.
-/

public section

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
