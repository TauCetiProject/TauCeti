/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.CechDescent
public import TauCeti.CategoryTheory.Limits.Shapes.WidePushout.Basic
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.ShortExact
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Flat base change for the relative cohomology of represented points

For a map `y : A ⟶ D` in a category `C`, the points of `D` map to the points of `A` by
precomposition. `CategoryTheory.relativeFreeOfHom y` is the free abelian functor on the points of
`A` modulo the image of the points of `D`, whose `Ext` groups are the relative cohomology of `y`.
Compatible witness tuples of maps factoring through `y`, that is, of the graph of
`Subfunctor.toRange (coyoneda.map y.op)`, are corepresented by finite wide pushouts
of copies of `y`, so when these pushouts exist the relative functor has flat base change.

* `CategoryTheory.relativeFreeOfHom`: the relative free abelian functor of `y`.
* `CategoryTheory.witnessedFactorThroughCorepresentableBy`: the corepresentation by a wide pushout,
  with `CategoryTheory.witnessedFactorThroughCorepresentableBy_homEquiv_val_fst` and `_val_snd`.
* `CategoryTheory.hasFlatBaseChange_relativeFreeOfHom`: flat base change for the relative functor.

## Provenance

Adapted from `New.Variety.exists_repr_cech` and `New.Variety.one_tmul_eq_zero_of_tensorPush` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u v t

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {A D : C}

/-- The free abelian functor of points of `A` modulo those factoring through `A ⟶ D`. -/
noncomputable abbrev relativeFreeOfHom (y : A ⟶ D) : C ⥤ AddCommGrpCat.{v} :=
  cokernel (Functor.whiskerRight (Subfunctor.range (coyoneda.map y.op)).ι AddCommGrpCat.free)

/-- The compatible nonempty witness tuples of maps factoring through `y` are corepresented by
the wide pushout of copies of `y`. -/
noncomputable def witnessedFactorThroughCorepresentableBy (y : A ⟶ D) (m : ℕ)
    [HasWidePushout A (fun _ : Fin (m + 1) ↦ D) (fun _ ↦ y)] :
    Functor.CorepresentableBy
      (Witnessed.functor (Subfunctor.graph (Subfunctor.toRange (coyoneda.map y.op))) (m + 1))
      (widePushout A (fun _ : Fin (m + 1) ↦ D) (fun _ ↦ y)) where
  homEquiv {B} :=
    let f (_ : Fin (m + 1)) : A ⟶ D := y
    { toFun := fun h ↦ by
        let leg (i : Fin (m + 1)) : D ⟶ B := WidePushout.ι f i ≫ h
        let head : A ⟶ B := WidePushout.head f ≫ h
        have he (i : Fin (m + 1)) : y ≫ leg i = head :=
          WidePushout.arrow_ι_assoc f i h
        refine ⟨(⟨head, ⟨leg 0, he 0⟩⟩, leg), fun i ↦ (Subfunctor.mem_graph_obj _ _).2 ?_⟩
        exact Subtype.ext (he i)
      invFun := fun s ↦ WidePushout.desc s.val.fst.val s.val.snd fun i ↦ by
        exact congrArg Subtype.val ((Subfunctor.mem_graph_obj _ _).1 (s.property i))
      left_inv := fun h ↦ WidePushout.hom_ext _ _ _ (fun _ ↦ WidePushout.ι_desc ..)
        (WidePushout.head_desc ..)
      right_inv := fun s ↦ Subtype.ext (Prod.ext
        (Subtype.ext (WidePushout.head_desc ..))
        (funext fun _ ↦ WidePushout.ι_desc ..)) }
  homEquiv_comp f g := Subtype.ext (Prod.ext
    (Subtype.ext (Category.assoc _ _ _).symm) (funext fun _ ↦ (Category.assoc _ _ _).symm))

/-- The witnessed tuple of a map `h` out of the wide pushout has base point
`WidePushout.head _ ≫ h`. -/
@[simp]
theorem witnessedFactorThroughCorepresentableBy_homEquiv_val_fst (y : A ⟶ D) (m : ℕ)
    [HasWidePushout A (fun _ : Fin (m + 1) ↦ D) (fun _ ↦ y)] {B : C}
    (h : widePushout A (fun _ : Fin (m + 1) ↦ D) (fun _ ↦ y) ⟶ B) :
    ((witnessedFactorThroughCorepresentableBy y m).homEquiv h).val.fst.val =
      WidePushout.head _ ≫ h :=
  (rfl)

/-- The `i`-th witness of a map `h` out of the wide pushout is `WidePushout.ι _ i ≫ h`. -/
@[simp]
theorem witnessedFactorThroughCorepresentableBy_homEquiv_val_snd (y : A ⟶ D) (m : ℕ)
    [HasWidePushout A (fun _ : Fin (m + 1) ↦ D) (fun _ ↦ y)] {B : C}
    (h : widePushout A (fun _ : Fin (m + 1) ↦ D) (fun _ ↦ y) ⟶ B) (i : Fin (m + 1)) :
    ((witnessedFactorThroughCorepresentableBy y m).homEquiv h).val.snd i =
      WidePushout.ι _ i ≫ h :=
  (rfl)

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{v})]

/-- The relative free abelian functor for a represented map has flat base change when the
nonempty finite wide pushouts of the representing map exist. -/
theorem hasFlatBaseChange_relativeFreeOfHom (y : A ⟶ D)
    [∀ m : ℕ, HasWidePushout A (fun _ : Fin (m + 1) ↦ D) (fun _ ↦ y)] :
    HasFlatBaseChange.{t} (relativeFreeOfHom y) := by
  let U := Subfunctor.range (coyoneda.map y.op)
  refine HasFlatBaseChange.X₃_of_shortExact U.shortExact_free ?_ hasFlatBaseChange_free
  apply hasFlatBaseChange_free_of_witnessed
    (Subfunctor.graph (Subfunctor.toRange (coyoneda.map y.op)))
  · rintro B ⟨g, f, rfl⟩
    exact ⟨f, (Subfunctor.mem_graph_obj _ _).2 rfl⟩
  · intro m
    have := (witnessedFactorThroughCorepresentableBy y m).isCorepresentable
    exact hasFlatBaseChange_free

end CategoryTheory
