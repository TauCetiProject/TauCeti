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
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Comma.Presheaf.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Base change of presheaves is a left adjoint

For a morphism `f : A ⟶ B` of presheaves of types, the functor sending a presheaf `P` over `B` to
the total presheaf of its base change `P ×_B A` has a right adjoint
(`CategoryTheory.Over.isLeftAdjoint_pullback_comp_forget`): presheaves over `B` are the presheaves
of types on the category of elements of `B`, hence form a cartesian closed category
(`CategoryTheory.Over.monoidalClosedOfPresheaf`), in which `P ×_B A` is the product of `P` with `A`.
More generally, base change along `f : A ⟶ B` in any category whose slice over `B` is cartesian
closed is a left adjoint
(`CategoryTheory.Over.isLeftAdjoint_pullback_comp_forget_of_monoidalClosed`).

## References

* S. Mac Lane, I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, Section IV.7.
-/

public section

universe w v u

namespace CategoryTheory.Over

open Limits MonoidalCategory

variable {C : Type u} [Category.{v} C]

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

/-- For a morphism `f : A ⟶ B` in a category with pullbacks and binary products whose slice over
`B` is cartesian closed, the functor sending an object `P` over `B` to the pullback `P ×_B A` is a
left adjoint: it is the product with `f` in the slice over `B` followed by the forgetful functor,
and both have right adjoints. -/
theorem isLeftAdjoint_pullback_comp_forget_of_monoidalClosed [HasPullbacks C] [HasBinaryProducts C]
    {A B : C} (f : A ⟶ B) [MonoidalClosed (Over B)] :
    (Over.pullback f ⋙ Over.forget A).IsLeftAdjoint := by
  -- The base change `P ×_B A` is the product of `P` and `A` in the category of objects over `B`:
  -- both are the chosen pullback of `P ⟶ B` and `f`, so the components are identities.
  let e₀ : Over.pullback f ⋙ Over.forget A ≅ tensorRight (Over.mk f) ⋙ Over.forget B :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun g ↦ by
      apply pullback.hom_ext
      · simp only [Functor.comp_map, forget_map, Iso.refl_hom, Category.comp_id, Category.id_comp,
          mk_hom, pullback_map_left, pullback.lift_fst]
        exact (whiskerRight_left_fst (R := Over.mk f) g).symm
      · simp only [Functor.comp_map, forget_map, Iso.refl_hom, Category.comp_id, Category.id_comp,
          mk_hom, pullback_map_left, pullback.lift_snd]
        exact (whiskerRight_left_snd (R := Over.mk f) g).symm)
  let e : Over.pullback f ⋙ Over.forget A ≅ tensorLeft (Over.mk f) ⋙ Over.forget B :=
    e₀ ≪≫ Functor.isoWhiskerRight (BraidedCategory.tensorLeftIsoTensorRight (Over.mk f)).symm
      (Over.forget B)
  exact (((ihom.adjunction (Over.mk f)).comp (Over.forgetAdjStar B)).ofNatIsoLeft
    e.symm).isLeftAdjoint

/-- The category of presheaves of types over a fixed presheaf is cartesian closed: it is equivalent
to the category of presheaves of types on the category of elements. This is a definition rather
than an instance, since it is stated for the cartesian monoidal structure
`CategoryTheory.Over.cartesianMonoidalCategory`, which is not a global instance. -/
@[instance_reducible]
noncomputable def monoidalClosedOfPresheaf (A : Cᵒᵖ ⥤ Type (max w v u)) :
    MonoidalClosed (Over A) :=
  let e : (Cᵒᵖ ⥤ Type (max w v u)) ≌ ((AsSmall.{w} C)ᵒᵖ ⥤ Type (max w v u)) :=
    AsSmall.equiv.op.congrLeft
  cartesianClosedOfEquiv ((Over.postEquiv A e).trans (overEquivPresheafCostructuredArrow _)).symm

/-- For a morphism `f : A ⟶ B` of presheaves of types, the functor from presheaves over `B` to
presheaves sending `P` to the pullback `P ×_B A` is a left adjoint. -/
theorem isLeftAdjoint_pullback_comp_forget {A B : Cᵒᵖ ⥤ Type (max w v u)} (f : A ⟶ B) :
    (Over.pullback f ⋙ Over.forget A).IsLeftAdjoint :=
  let : MonoidalClosed (Over B) := monoidalClosedOfPresheaf.{w} B
  isLeftAdjoint_pullback_comp_forget_of_monoidalClosed f

end CategoryTheory.Over
