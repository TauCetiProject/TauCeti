/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra.Reversal

/-!
# Reversing the loops acting on a classical local system

The chains on the based loops at `x` act on the fibre `L(x)` of a classical local system through
the monodromy (`TauCeti.classicalAction`). If every loop acts as its inverse does, as for the
permutation local system of a double cover, then reversing the loops does not change the action of
a chain (`TauCeti.classicalAction_unop_loopChainReversal`).

## Main results

* `TauCeti.classicalAction_unop_loopChainReversal`: a chain and its reversal act alike on the fibre
  of a local system whose monodromies are involutions.
-/

public section

open MulOpposite

namespace TauCeti

universe u w

variable {R : Type u} [CommRing R] {X : TopCat.{u}} {x : X}

/-- **Reversing the loops does not change the action on a local system with involutive
monodromy.** If every loop at `x` acts on the fibre `L(x)` as its inverse does, a chain on the
Moore loops and its reversal act on `L(x)` by the same endomorphism. -/
theorem classicalAction_unop_loopChainReversal (L : LocalCoefficientSystem.{u, u, w} R X)
    (hL : ∀ g : FundamentalGroup X x, LocalCoefficientSystem.monodromyRepresentation L x g⁻¹ =
      LocalCoefficientSystem.monodromyRepresentation L x g)
    (a : loopChainAlgebra X x R) :
    classicalAction L (op (GradedOpposite.unop
        (cubicalChainInternalGrading (MooreLoopSpace X x) R) (loopChainReversal X x R a))) =
      classicalAction L (op a) := by
  rw [classicalAction_op_apply, classicalAction_op_apply,
    loopChainToGroupAlgebra_unop_loopChainReversal]
  congr 1
  induction loopChainToGroupAlgebra X x R a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b c hb hc => rw [map_add, map_add, map_add, hb, hc]
  | single g r => simp [MonoidAlgebra.lift_single, hL]

end TauCeti
