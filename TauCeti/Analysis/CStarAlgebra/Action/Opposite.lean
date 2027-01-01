/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Opposite
public import TauCeti.Analysis.CStarAlgebra.Action.Basic

/-!
# The opposite of an action on a C⋆-algebra

A point-norm continuous action of `G` on a C⋆-algebra `B` induces one on the opposite algebra
`Bᵐᵒᵖ`, the coefficient algebra of right Hilbert `B`-modules, by `g (op b) = op (g b)`.

## Main declarations

* `TauCeti.CStarAction.op`: the action of `G` on `Bᵐᵒᵖ`, with `op_trivial`.
-/

public section

open MulOpposite

namespace TauCeti.CStarAction

variable {G B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra B]

/-- The action `op b ↦ op (β g b)` on `Bᵐᵒᵖ` induced by an action `β` on `B`. -/
def op (β : CStarAction G B) : CStarAction G Bᵐᵒᵖ where
  toMonoidHom :=
    { toFun g := (β g).op
      map_one' := StarAlgEquiv.ext fun b => by simp
      map_mul' g h := StarAlgEquiv.ext fun b => by simp [mul_apply] }
  continuous_orbit b :=
    (continuous_op.comp (β.continuous_orbit b.unop)).congr fun g => ((β g).op_apply_apply b).symm

@[simp]
theorem op_apply (β : CStarAction G B) (g : G) (b : Bᵐᵒᵖ) :
    β.op g b = MulOpposite.op (β g b.unop) :=
  (β g).op_apply_apply b

@[simp]
theorem op_trivial : (trivial (G := G) (A := B)).op = trivial :=
  ext fun g b => by simp

end TauCeti.CStarAction
