/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Comma.Presheaf.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Base change of presheaves is a left adjoint

For a morphism `f : A ⟶ B` of presheaves of types, the functor sending a presheaf `P` over `B` to
the total presheaf of its base change `P ×_B A` has a right adjoint
(`CategoryTheory.Over.isLeftAdjoint_pullback_comp_forget`): presheaves over `B` are the presheaves
of types on the category of elements of `B`, hence form a cartesian closed category, in which
`P ×_B A` is the product of `P` with `A`.

## References

* S. Mac Lane, I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, Section IV.7.
-/

public section

universe w v u

namespace CategoryTheory.Over

open Limits MonoidalCategory

variable {C : Type u} [Category.{v} C]

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

/-- The category of presheaves of types over a fixed presheaf is cartesian closed. -/
@[instance_reducible]
private noncomputable def monoidalClosedPresheaf (A : Cᵒᵖ ⥤ Type (max w v u)) :
    MonoidalClosed (Over A) :=
  let e : (Cᵒᵖ ⥤ Type (max w v u)) ≌ ((AsSmall.{w} C)ᵒᵖ ⥤ Type (max w v u)) :=
    AsSmall.equiv.op.congrLeft
  cartesianClosedOfEquiv ((Over.postEquiv A e).trans (overEquivPresheafCostructuredArrow _)).symm

/-- For a morphism `f : A ⟶ B` of presheaves of types, the functor from presheaves over `B` to
presheaves sending `P` to the pullback `P ×_B A` is a left adjoint. -/
theorem isLeftAdjoint_pullback_comp_forget {A B : Cᵒᵖ ⥤ Type (max w v u)} (f : A ⟶ B) :
    (Over.pullback f ⋙ Over.forget A).IsLeftAdjoint := by
  let : MonoidalClosed (Over B) := monoidalClosedPresheaf.{w} B
  -- The base change `P ×_B A` is the product of `P` and `A` in the category of presheaves over `B`.
  let e : Over.pullback f ⋙ Over.forget A ≅ tensorLeft (Over.mk f) ⋙ Over.forget B :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) ≪≫
      Functor.isoWhiskerRight (BraidedCategory.tensorLeftIsoTensorRight (Over.mk f)).symm
        (Over.forget B)
  exact (((ihom.adjunction (Over.mk f)).comp (Over.forgetAdjStar B)).ofNatIsoLeft
    e.symm).isLeftAdjoint

end CategoryTheory.Over
