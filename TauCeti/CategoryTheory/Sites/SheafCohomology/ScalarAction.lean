/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.Sites.Linear
public import TauCeti.CategoryTheory.Preadditive.ModCat.Linear

/-!
# Scalar action on sheaf cohomology

For a sheaf of modules over a commutative ring, `CategoryTheory.Sheaf.cohomologyModule`
gives a module structure on `Sheaf.H'` of the underlying abelian sheaf. We assume
sheafification and `HasExt` for abelian sheaves. Under these hypotheses,
`CategoryTheory.Sheaf.cohomology_smul` identifies scalar multiplication with the map
induced by the corresponding scalar endomorphism of the coefficient sheaf.
The forgetful functor must preserve sheaves.
Under these hypotheses, `CategoryTheory.Sheaf.cohomologyMapLinear` gives the induced
linear map. When Ext and sections share a universe,
`CategoryTheory.Sheaf.cohomologyZeroSectionsLinearEquiv` identifies degree zero with
sections.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, §3.3.

The scalar action follows `AlgebraicGeometry.Scheme.Modules.cohomologyModule` for schemes,
using Mathlib's `Sheaf.cohomologyPresheafFunctor` evaluated at the given object.
We use `AdditiveFunctor.valueModule` and
`TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv` for the action and the degree-zero
comparison.
-/

public section

open CategoryTheory Opposite

universe u v w w'

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Type w} [CommRing R] [HasSheafify J AddCommGrpCat.{v}]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]

open AdditiveFunctor

section
variable [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]

/-- Evaluate cohomology of the underlying abelian sheaf at an object of the site. -/
@[expose]
noncomputable def evaluatedCohomology (n : ℕ) (X : C) :
    Sheaf J (ModuleCat.{v} R) ⥤+ AddCommGrpCat.{w'} := by
  letI : (cohomologyPresheafFunctor J n ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{w'}).obj (op X)).Additive :=
    Functor.additive_of_iso (cohomologyPresheafEvaluationIsoExtFunctorObj J n X).symm
  exact AdditiveFunctor.of (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ⋙
    cohomologyPresheafFunctor J n ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w'}).obj (op X))

/-- The coefficient sheaf induces a scalar action on its underlying abelian sheaf cohomology. -/
noncomputable instance cohomologyModule (F : Sheaf J (ModuleCat.{v} R)) (n : ℕ) (X : C) :
    Module R (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} n X) :=
  valueModule R (evaluatedCohomology (J := J) (R := R) n X) F

/-- Scalar multiplication is the map induced by the scalar endomorphism. -/
@[simp]
lemma cohomology_smul (F : Sheaf J (ModuleCat.{v} R)) (n : ℕ) (X : C) (r : R)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} n X) :
    r • x = ((cohomologyPresheafFunctor J n).map
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map
        (r • 𝟙 F))).app (op X) x :=
  valueModule_smul R (evaluatedCohomology (J := J) (R := R) n X) F r x

variable {F G K : Sheaf J (ModuleCat.{v} R)}

/-- The linear map induced by a morphism of coefficient sheaves. -/
@[expose]
noncomputable def cohomologyMapLinear (f : F ⟶ G) (n : ℕ) (X : C) :
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} n X →ₗ[R]
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj G).H'.{w'} n X :=
  { ((evaluatedCohomology (J := J) (R := R) n X).obj.map f).hom with
    map_smul' := map_valueModule_smul R (evaluatedCohomology (J := J) (R := R) n X) f }

/-- The linear map evaluates the induced map of cohomology presheaves. -/
@[simp]
lemma cohomologyMapLinear_apply (f : F ⟶ G) (n : ℕ) (X : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} n X) :
    cohomologyMapLinear f n X x = ((cohomologyPresheafFunctor J n).map
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map f)).app (op X) x :=
  -- The exposed linear map uses the component at op X.
  rfl

@[simp]
lemma cohomologyMapLinear_id (F : Sheaf J (ModuleCat.{v} R)) (n : ℕ) (X : C) :
    cohomologyMapLinear (𝟙 F) n X = LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom
    ((evaluatedCohomology (J := J) (R := R) n X).obj.map_id F) x

@[simp]
lemma cohomologyMapLinear_comp (f : F ⟶ G) (g : G ⟶ K) (n : ℕ) (X : C) :
    cohomologyMapLinear (f ≫ g) n X =
      (cohomologyMapLinear g n X).comp (cohomologyMapLinear f n X) := by
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom
    ((evaluatedCohomology (J := J) (R := R) n X).obj.map_comp f g) x

@[simp]
lemma cohomologyMapLinear_zero (F G : Sheaf J (ModuleCat.{v} R)) (n : ℕ) (X : C) :
    cohomologyMapLinear (0 : F ⟶ G) n X = 0 := by
  apply LinearMap.ext
  intro x
  -- The exposed linear map evaluates the additive functor on the given morphism.
  let H := (evaluatedCohomology (J := J) (R := R) n X).obj
  change H.map (0 : F ⟶ G) x = 0
  exact (ConcreteCategory.congr_hom (H.map_zero F G) x).trans rfl

@[simp]
lemma cohomologyMapLinear_add (f g : F ⟶ G) (n : ℕ) (X : C) :
    cohomologyMapLinear (f + g) n X =
      cohomologyMapLinear f n X + cohomologyMapLinear g n X := by
  apply LinearMap.ext
  intro x
  -- The exposed linear map evaluates the additive functor on the given morphism.
  let H := (evaluatedCohomology (J := J) (R := R) n X).obj
  change H.map (f + g) x = H.map f x + H.map g x
  exact (ConcreteCategory.congr_hom (H.map_add (f := f) (g := g)) x).trans
    (AddCommGrpCat.hom_add_apply _ _ x)

end

/-- Degree-zero cohomology is linearly equivalent to sections when Ext and sections
have the same universe. -/
@[expose]
noncomputable def cohomologyZeroSectionsLinearEquiv
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] (F : Sheaf J (ModuleCat.{v} R)) (X : C) :
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H' 0 X ≃ₗ[R]
      F.obj.obj (op X) :=
  { TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F) X with
    map_smul' := fun r x ↦ by
      rw [cohomology_smul]
      refine (TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv_naturality_right
        ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map (r • 𝟙 F)) X x).trans ?_
      -- Forgetting the module structure keeps the section map on elements.
      change (r • 𝟙 F).hom.app (op X) _ = _
      simp only [Hom.smul_hom, NatTrans.app_smul, ModuleCat.hom_smul, LinearMap.smul_apply]
      rfl }

@[simp]
lemma cohomologyZeroSectionsLinearEquiv_apply [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    (F : Sheaf J (ModuleCat.{v} R)) (X : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H' 0 X) :
    cohomologyZeroSectionsLinearEquiv F X x = TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F) X x :=
  -- The exposed linear equivalence extends the additive equivalence with the same forward map.
  rfl

end CategoryTheory.Sheaf
