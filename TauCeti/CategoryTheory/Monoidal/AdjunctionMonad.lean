/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# The monad of a monoidal adjunction with projection formula

Let `F : C ⥤ D` be left adjoint to a lax monoidal functor `G : D ⥤ C` between monoidal categories.
Then `G (𝟙_ D)` is a monoid object of `C`, and it acts on each object `G Y`. The projection formula
says that the natural morphism `G (𝟙_ D) ⊗ X ⟶ G (F X)` is an isomorphism. If it holds, then the
monad `F ⋙ G` is the tensor product with the monoid object `G (𝟙_ D)`. If `G` is monadic as well,
then `D` is the category of modules over `G (𝟙_ D)` in `C`.

Fargues and Scholze use this argument for the affine morphism from the stack of cocycles to the
classifying stack of the dual group. There `G (𝟙_ D)` is the algebra of functions on the cocycles.

## Main definitions

* `CategoryTheory.MonObj.tensorMonad`: the monad `X ↦ M ⊗ X` of a monoid object `M`.
* `CategoryTheory.Mod.tensorMonadAlgebraEquivalence`: its algebras are the modules over `M`.
* `CategoryTheory.Functor.tensorUnitModObj`: the action of `G (𝟙_ D)` on `G Y`.
* `CategoryTheory.Adjunction.tensorMonadHom`: the morphism of monads from the tensor product with
  `G (𝟙_ D)` to `F ⋙ G`.
* `CategoryTheory.Adjunction.modEquivalence`: the equivalence of `D` with the modules over
  `G (𝟙_ D)`.

## Main results

* `CategoryTheory.Adjunction.smul_modEquivalence_functor_obj`: the equivalence sends `Y` to `G Y`
  with the action of `G (𝟙_ D)` from the lax structure.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory Functor

open scoped Obj MonoidalLeftAction

namespace CategoryTheory

section TensorMonad

variable {C : Type*} [Category* C] [MonoidalCategory C] (M : C) [MonObj M]

/-- The monad `X ↦ M ⊗ X` of a monoid object `M`. -/
@[expose]
def MonObj.tensorMonad : Monad C where
  toFunctor := tensorLeft M
  η :=
    { app X := (λ_ X).inv ≫ MonObj.one ▷ X
      naturality X Y f := by
        change f ≫ (λ_ Y).inv ≫ MonObj.one ▷ Y = ((λ_ X).inv ≫ MonObj.one ▷ X) ≫ M ◁ f
        rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc] }
  μ :=
    { app X := (α_ M M X).inv ≫ MonObj.mul ▷ X
      naturality X Y f := by
        change M ◁ M ◁ f ≫ (α_ M M Y).inv ≫ MonObj.mul ▷ Y =
          ((α_ M M X).inv ≫ MonObj.mul ▷ X) ≫ M ◁ f
        rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc] }
  assoc X := by
    change M ◁ ((α_ M M X).inv ≫ MonObj.mul ▷ X) ≫ (α_ M M X).inv ≫ MonObj.mul ▷ X =
      ((α_ M M (M ⊗ X)).inv ≫ MonObj.mul ▷ (M ⊗ X)) ≫ (α_ M M X).inv ≫ MonObj.mul ▷ X
    have h := congrArg (· ▷ X) (MonObj.mul_assoc M)
    simp only [comp_whiskerRight, whisker_assoc] at h
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← cancel_epi (M ◁ (α_ M M X).hom), ← cancel_epi (α_ M (M ⊗ M) X).hom,
      ← cancel_epi ((α_ M M M).hom ▷ X)]
    simpa using h.symm
  left_unit X := by
    change ((λ_ (M ⊗ X)).inv ≫ MonObj.one ▷ (M ⊗ X)) ≫ (α_ M M X).inv ≫ MonObj.mul ▷ X = 𝟙 _
    have h := congrArg (· ▷ X) (MonObj.one_mul M)
    simp only [comp_whiskerRight] at h
    simp [h]
  right_unit X := by
    change M ◁ ((λ_ X).inv ≫ MonObj.one ▷ X) ≫ (α_ M M X).inv ≫ MonObj.mul ▷ X = 𝟙 _
    have h := congrArg (· ▷ X) (MonObj.mul_one M)
    simp only [comp_whiskerRight] at h
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
      h]
    monoidal

variable {M}

private theorem unit_law_iff {X : C} (a : M ⊗ X ⟶ X) :
    ((λ_ X).inv ≫ MonObj.one ▷ X) ≫ a = 𝟙 X ↔ MonObj.one ▷ X ≫ a = (λ_ X).hom := by
  rw [Category.assoc, Iso.inv_comp_eq, Category.comp_id]

private theorem assoc_law_iff {X : C} (a : M ⊗ X ⟶ X) :
    ((α_ M M X).inv ≫ MonObj.mul ▷ X) ≫ a = M ◁ a ≫ a ↔
      MonObj.mul ▷ X ≫ a = (α_ M M X).hom ≫ M ◁ a ≫ a := by
  rw [Category.assoc, Iso.inv_comp_eq]

/-- The module over `M` that an algebra over the monad `X ↦ M ⊗ X` gives. -/
@[expose, implicit_reducible]
def MonObj.tensorMonadAlgebraModObj (A : (MonObj.tensorMonad M).Algebra) : ModObj M A.A where
  smul := A.a
  one_smul := by exact (unit_law_iff (X := A.A) A.a).mp A.unit
  mul_smul := by exact (assoc_law_iff (X := A.A) A.a).mp A.assoc

/-- The algebra over the monad `X ↦ M ⊗ X` that a module over `M` gives. -/
@[expose]
def Mod.toTensorMonadAlgebra (N : Mod C M) : (MonObj.tensorMonad M).Algebra where
  A := N.X
  a := ModObj.smul (M := M) (X := N.X)
  unit := by exact (unit_law_iff (X := N.X) _).mpr (ModObj.one_smul (M := M) N.X)
  assoc := by exact (assoc_law_iff (X := N.X) _).mpr (ModObj.mul_smul (M := M) N.X)

variable (M)

/-- The functor from the algebras over the monad `X ↦ M ⊗ X` to the modules over `M`. -/
@[expose]
def Mod.ofTensorMonadAlgebra : (MonObj.tensorMonad M).Algebra ⥤ Mod C M where
  obj A := { X := A.A, mod := MonObj.tensorMonadAlgebraModObj A }
  map {A B} f :=
    letI := MonObj.tensorMonadAlgebraModObj A
    letI := MonObj.tensorMonadAlgebraModObj B
    { hom := f.f, isModHom := ⟨f.h.symm⟩ }

/-- The functor from the modules over `M` to the algebras over the monad `X ↦ M ⊗ X`. -/
@[expose]
def Mod.toTensorMonadAlgebraFunctor : Mod C M ⥤ (MonObj.tensorMonad M).Algebra where
  obj N := N.toTensorMonadAlgebra
  map {N N'} f :=
    { f := f.hom
      h := (IsModHom.smul_hom (A := M) (f := f.hom)).symm }

/-- The algebras over the monad `X ↦ M ⊗ X` are the modules over `M`. -/
@[expose, simps]
def Mod.tensorMonadAlgebraEquivalence : (MonObj.tensorMonad M).Algebra ≌ Mod C M where
  functor := Mod.ofTensorMonadAlgebra M
  inverse := Mod.toTensorMonadAlgebraFunctor M
  unitIso := Iso.refl (𝟭 _)
  counitIso := Iso.refl (𝟭 _)
  functor_unitIso_comp A := by exact Mod.hom_ext _ _ (Category.comp_id (𝟙 A.A))

end TensorMonad

section Adjunction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

namespace Functor

variable (G : D ⥤ C) [G.LaxMonoidal]

/-- The morphism `G (𝟙_ D) ⊗ G Y ⟶ G Y` of a lax monoidal functor `G`: the lax structure, followed
by the left unitor. -/
@[expose]
def tensorUnitAction (Y : D) : G.obj (𝟙_ D) ⊗ G.obj Y ⟶ G.obj Y :=
  LaxMonoidal.μ G (𝟙_ D) Y ≫ G.map (λ_ Y).hom

/-- The action of `G (𝟙_ D)` on `G Y` is natural in `Y`. -/
@[reassoc]
theorem tensorUnitAction_naturality {Y Z : D} (f : Y ⟶ Z) :
    G.obj (𝟙_ D) ◁ G.map f ≫ G.tensorUnitAction Z = G.tensorUnitAction Y ≫ G.map f := by
  rw [tensorUnitAction, tensorUnitAction, LaxMonoidal.μ_natural_right_assoc, Category.assoc,
    ← G.map_comp, ← G.map_comp, leftUnitor_naturality]

/-- The unit of the monoid object `G (𝟙_ D)` acts trivially on `G Y`. -/
theorem one_tensorUnitAction (Y : D) :
    (MonObj.one : 𝟙_ C ⟶ G.obj (𝟙_ D)) ▷ G.obj Y ≫ G.tensorUnitAction Y = (λ_ (G.obj Y)).hom := by
  change (LaxMonoidal.ε G ≫ G.map (𝟙 (𝟙_ D))) ▷ G.obj Y ≫
    LaxMonoidal.μ G (𝟙_ D) Y ≫ G.map (λ_ Y).hom = (λ_ (G.obj Y)).hom
  rw [G.map_id, Category.comp_id, LaxMonoidal.left_unitality]

/-- The action of `G (𝟙_ D)` on `G Y` is associative. -/
theorem mul_tensorUnitAction (Y : D) :
    (MonObj.mul : G.obj (𝟙_ D) ⊗ G.obj (𝟙_ D) ⟶ G.obj (𝟙_ D)) ▷ G.obj Y ≫ G.tensorUnitAction Y =
      (α_ _ _ _).hom ≫ G.obj (𝟙_ D) ◁ G.tensorUnitAction Y ≫ G.tensorUnitAction Y := by
  change (LaxMonoidal.μ G (𝟙_ D) (𝟙_ D) ≫ G.map (λ_ (𝟙_ D)).hom) ▷ G.obj Y ≫
    LaxMonoidal.μ G (𝟙_ D) Y ≫ G.map (λ_ Y).hom =
    (α_ _ _ _).hom ≫ G.obj (𝟙_ D) ◁ (LaxMonoidal.μ G (𝟙_ D) Y ≫ G.map (λ_ Y).hom) ≫
      LaxMonoidal.μ G (𝟙_ D) Y ≫ G.map (λ_ Y).hom
  have h : (λ_ (𝟙_ D)).hom ▷ Y ≫ (λ_ Y).hom =
      (α_ (𝟙_ D) (𝟙_ D) Y).hom ≫ 𝟙_ D ◁ (λ_ Y).hom ≫ (λ_ Y).hom := by monoidal
  rw [comp_whiskerRight, Category.assoc, LaxMonoidal.μ_natural_left_assoc, ← G.map_comp, h,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, LaxMonoidal.μ_natural_right_assoc,
    G.map_comp, G.map_comp, LaxMonoidal.associativity_assoc]

/-- The object `G Y` is a module over the monoid object `G (𝟙_ D)`, for a lax monoidal functor
`G`. -/
@[expose, implicit_reducible]
def tensorUnitModObj (Y : D) : ModObj (G.obj (𝟙_ D)) (G.obj Y) where
  smul := G.tensorUnitAction Y
  one_smul := G.one_tensorUnitAction Y
  mul_smul := G.mul_tensorUnitAction Y

end Functor

namespace Adjunction

variable {F : C ⥤ D} {G : D ⥤ C} [G.LaxMonoidal] (adj : F ⊣ G)

private theorem whiskerLeft_unit_comp_tensorUnitAction (Y : D) :
    (G.obj (𝟙_ D) ◁ adj.unit.app (G.obj Y) ≫ G.tensorUnitAction (F.obj (G.obj Y))) ≫
      G.map (adj.counit.app Y) = G.tensorUnitAction Y := by
  have h : adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y) = 𝟙 (G.obj Y) :=
    adj.right_triangle_components Y
  have h' : G.obj (𝟙_ D) ◁ G.map (adj.counit.app Y) ≫ G.tensorUnitAction Y =
      G.tensorUnitAction (F.obj (G.obj Y)) ≫ G.map (adj.counit.app Y) :=
    G.tensorUnitAction_naturality (adj.counit.app Y)
  rw [Category.assoc, ← h', ← MonoidalCategory.whiskerLeft_comp_assoc, h]
  exact (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)

/-- The morphism of monads from the tensor product with `G (𝟙_ D)` to the monad of the adjunction
`F ⊣ G`. On `X` it is the unit of the adjunction, followed by the action of `G (𝟙_ D)` on
`G (F X)`. The projection formula says that it is an isomorphism. -/
@[expose]
def tensorMonadHom : MonObj.tensorMonad (G.obj (𝟙_ D)) ⟶ adj.toMonad where
  app X := G.obj (𝟙_ D) ◁ adj.unit.app X ≫ G.tensorUnitAction (F.obj X)
  naturality X Y f := by
    change G.obj (𝟙_ D) ◁ f ≫ G.obj (𝟙_ D) ◁ adj.unit.app Y ≫ G.tensorUnitAction (F.obj Y) =
      (G.obj (𝟙_ D) ◁ adj.unit.app X ≫ G.tensorUnitAction (F.obj X)) ≫ G.map (F.map f)
    have h : f ≫ adj.unit.app Y = adj.unit.app X ≫ G.map (F.map f) := (adj.unit_naturality f).symm
    rw [Category.assoc, ← G.tensorUnitAction_naturality, ← MonoidalCategory.whiskerLeft_comp_assoc,
      h, MonoidalCategory.whiskerLeft_comp_assoc]
  app_η X := by
    change ((λ_ X).inv ≫ MonObj.one ▷ X) ≫ G.obj (𝟙_ D) ◁ adj.unit.app X ≫
      G.tensorUnitAction (F.obj X) = adj.unit.app X
    rw [Category.assoc, ← whisker_exchange_assoc]
    refine (congrArg (fun t ↦ (λ_ X).inv ≫ 𝟙_ C ◁ adj.unit.app X ≫ t)
      (G.one_tensorUnitAction (F.obj X))).trans ?_
    rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
  app_μ X := by
    change ((α_ _ _ X).inv ≫ MonObj.mul ▷ X) ≫ G.obj (𝟙_ D) ◁ adj.unit.app X ≫
        G.tensorUnitAction (F.obj X) =
      (G.obj (𝟙_ D) ◁ (G.obj (𝟙_ D) ◁ adj.unit.app X ≫ G.tensorUnitAction (F.obj X)) ≫
        G.obj (𝟙_ D) ◁ adj.unit.app (G.obj (F.obj X)) ≫
          G.tensorUnitAction (F.obj (G.obj (F.obj X)))) ≫ G.map (adj.counit.app (F.obj X))
    rw [Category.assoc, Category.assoc, whiskerLeft_unit_comp_tensorUnitAction,
      ← whisker_exchange_assoc]
    refine (congrArg (fun t ↦ (α_ _ _ X).inv ≫ (G.obj (𝟙_ D) ⊗ G.obj (𝟙_ D)) ◁ adj.unit.app X ≫ t)
      (G.mul_tensorUnitAction (F.obj X))).trans ?_
    simp

/-- **Modules over the image of the tensor unit.** Let `F ⊣ G` be an adjunction between monoidal
categories with `G` lax monoidal. If the projection formula holds and `G` is monadic, then the
target `D` is the category of modules over the monoid object `G (𝟙_ D)`. -/
@[expose]
noncomputable def modEquivalence [(Monad.comparison adj).IsEquivalence]
    [∀ X, IsIso (adj.tensorMonadHom.app X)] : D ≌ Mod C (G.obj (𝟙_ D)) :=
  haveI : IsIso adj.tensorMonadHom.toNatTrans := NatIso.isIso_of_isIso_app _
  (Monad.comparison adj).asEquivalence.trans
    ((Monad.algebraEquivOfIsoMonads
      (MonadIso.mk (asIso adj.tensorMonadHom.toNatTrans) adj.tensorMonadHom.app_η
        adj.tensorMonadHom.app_μ).symm).trans (Mod.tensorMonadAlgebraEquivalence _))

/-- The equivalence sends `Y` to the object `G Y`. -/
noncomputable def modEquivalenceFunctorCompForget [(Monad.comparison adj).IsEquivalence]
    [∀ X, IsIso (adj.tensorMonadHom.app X)] : adj.modEquivalence.functor ⋙ Mod.forget _ ≅ G :=
  Iso.refl _

/-- The equivalence sends `Y` to `G Y` with the action of `G (𝟙_ D)` from the lax structure. -/
theorem smul_modEquivalence_functor_obj [(Monad.comparison adj).IsEquivalence]
    [∀ X, IsIso (adj.tensorMonadHom.app X)] (Y : D) :
    ModObj.smul (M := G.obj (𝟙_ D)) (X := (adj.modEquivalence.functor.obj Y).X) =
      G.tensorUnitAction Y := by
  exact adj.whiskerLeft_unit_comp_tensorUnitAction Y

end Adjunction

end Adjunction

end CategoryTheory
