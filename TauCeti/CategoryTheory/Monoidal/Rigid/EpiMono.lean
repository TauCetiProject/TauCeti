/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor

/-!
# Adjoint mates of monomorphisms

In a rigid monoidal category right duality is an equivalence onto the opposite category
(`TauCeti.rightDualFunctorIsEquivalence`), so it turns monomorphisms into epimorphisms.

## Main results

* `TauCeti.epi_rightAdjointMate`: the right adjoint mate of a monomorphism is an epimorphism.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.10
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

/-- In a rigid category, the right adjoint mate of a monomorphism is an epimorphism, because right
duality is an equivalence onto the opposite category. -/
theorem epi_rightAdjointMate {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    {X Y : C} (f : X ⟶ Y) [Mono f] : Epi (fᘁ) := by
  let F := rightDualFunctor C ⋙ (MonoidalOpposite.unmopEquiv Cᵒᵖ).functor
  -- `rightDualFunctor C` sends `f` to `(fᘁ).op.mop`, and `unmopEquiv` removes the `mop`. Both hold
  -- by unfolding the two functors. `simp` stops at the second one, because the types of
  -- `(fᘁ).op.mop` are only definitionally the objects `(rightDualFunctor C).obj _`.
  have h : F.map f = (fᘁ).op := rfl
  have : Mono (fᘁ).op := h ▸ inferInstanceAs (Mono (F.map f))
  exact unop_epi_of_mono (fᘁ).op

end TauCeti
