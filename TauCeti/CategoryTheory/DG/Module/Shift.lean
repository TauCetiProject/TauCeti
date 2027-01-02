/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Module.Action
public import TauCeti.CategoryTheory.DG.Functor.Shift

/-!
# Shifts of right DG modules

Shifting a right DG module shifts its action on closed degree-zero arrows.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

universe v u w

variable (R : Type v) [CommRing R] {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  {B : Type w} [DGCategory R B]

namespace DGModule

/-- On closed arrows of degree zero the shifted action is the ordinary shifted chain map. -/
@[simp]
theorem actionChainMap_shift (M : DGFunctor R Bᵒᵖ (CochainComplex A ℤ)) (n : ℤ)
    {X Y : B} (f : dgCycles R X Y) :
    actionChainMap R (DGFunctor.shift R M n) f = (actionChainMap R M f)⟦n⟧' := by
  rw [actionChainMap_def, actionChainMap_def]
  exact DGFunctor.cycleChainMap_shift R M n (opDGCycle f)

end DGModule

end TauCeti
