/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Algebra.Group.Subgroup.MulOpposite

/-!
# Right multiplication by a subgroup

`Subgroup.rightMulAction` restricts right multiplication to a subgroup. Activate it locally
to form balanced products or act on the fibres of the quotient map. The action is exposed
so that its scalar multiplication reduces to group multiplication in both constructions.
-/

public section

namespace Subgroup

open MulOpposite

variable {G : Type*} [Group G] (K : Subgroup G)

/-- The right action `g · k = g k` of a subgroup `K` on the ambient group, written as an action of
`Kᵐᵒᵖ`. It is not a global instance. -/
@[expose, instance_reducible]
def rightMulAction : MulAction Kᵐᵒᵖ G :=
  MulAction.compHom G K.subtype.op

attribute [local instance] rightMulAction

/-- The right action of `k : K` on `G` is right multiplication by `k`. -/
@[simp]
theorem rightMulAction_op_smul (k : K) (g : G) : op k • g = g * k :=
  (rfl)

end Subgroup
