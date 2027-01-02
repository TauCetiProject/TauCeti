/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
public import TauCeti.CategoryTheory.Sites.Preadditive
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
linear map, and `CategoryTheory.Sheaf.cohomologyRestrictLinear` the linear restriction map along a
morphism of the site. The Ext universe can differ from the universe of sections.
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
  {R : Type w} [HasSheafify J AddCommGrpCat.{v}]

open AdditiveFunctor

section
variable [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]

section
variable [Ring R]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]

/-- Evaluate cohomology of the underlying abelian sheaf at an object of the site. -/
@[expose]
noncomputable def evaluatedCohomology (n : ℕ) (X : C) :
    Sheaf J (ModuleCat.{v} R) ⥤+ AddCommGrpCat.{w'} := by
  letI : (cohomologyPresheafFunctor J n ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{w'}).obj (op X)).Additive :=
    Functor.additive_of_iso (cohomologyPresheafEvaluationIsoExtFunctorObj J n X).symm
  exact AdditiveFunctor.of (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ⋙
    cohomologyPresheafFunctor J n ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w'}).obj (op X))

end

variable [CommRing R]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]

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
noncomputable def cohomologyMapLinear (f : F ⟶ G) (n : ℕ) (X : C) :
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} n X →ₗ[R]
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj G).H'.{w'} n X :=
  ((liftToModuleCat R (evaluatedCohomology (J := J) (R := R) n X)).map f).hom

/-- The linear map evaluates the induced map of cohomology presheaves. -/
@[simp]
lemma cohomologyMapLinear_apply (f : F ⟶ G) (n : ℕ) (X : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} n X) :
    cohomologyMapLinear f n X x = ((cohomologyPresheafFunctor J n).map
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map f)).app (op X) x :=
  liftToModuleCat_map_apply R (evaluatedCohomology (J := J) (R := R) n X) f x

/-- The identity sheaf morphism induces the identity map. -/
@[simp]
lemma cohomologyMapLinear_id (F : Sheaf J (ModuleCat.{v} R)) (n : ℕ) (X : C) :
    cohomologyMapLinear (𝟙 F) n X = LinearMap.id := by
  let L := liftToModuleCat R (evaluatedCohomology (J := J) (R := R) n X)
  exact (congrArg ModuleCat.Hom.hom (L.map_id F)).trans
    ModuleCat.hom_id

/-- Composition of sheaf morphisms induces composition of linear maps. -/
@[simp]
lemma cohomologyMapLinear_comp (f : F ⟶ G) (g : G ⟶ K) (n : ℕ) (X : C) :
    cohomologyMapLinear (f ≫ g) n X =
      (cohomologyMapLinear g n X).comp (cohomologyMapLinear f n X) := by
  let L := liftToModuleCat R (evaluatedCohomology (J := J) (R := R) n X)
  exact (congrArg ModuleCat.Hom.hom (L.map_comp f g)).trans
    (ModuleCat.hom_comp (L.map f) (L.map g))

/-- The zero sheaf morphism induces the zero map. -/
@[simp]
lemma cohomologyMapLinear_zero (F G : Sheaf J (ModuleCat.{v} R)) (n : ℕ) (X : C) :
    cohomologyMapLinear (0 : F ⟶ G) n X = 0 := by
  let L := liftToModuleCat R (evaluatedCohomology (J := J) (R := R) n X)
  exact (congrArg ModuleCat.Hom.hom (L.map_zero F G)).trans
    ModuleCat.hom_zero

/-- Addition of sheaf morphisms induces addition of linear maps. -/
@[simp]
lemma cohomologyMapLinear_add (f g : F ⟶ G) (n : ℕ) (X : C) :
    cohomologyMapLinear (f + g) n X =
      cohomologyMapLinear f n X + cohomologyMapLinear g n X := by
  let L := liftToModuleCat R (evaluatedCohomology (J := J) (R := R) n X)
  exact (congrArg ModuleCat.Hom.hom (L.map_add (f := f) (g := g))).trans
    (ModuleCat.hom_add (L.map f) (L.map g))

/-- The restriction map `Hⁿ(Y, F) → Hⁿ(X, F)` along a morphism `i : X ⟶ Y` of the site, as a linear
map. -/
noncomputable def cohomologyRestrictLinear (F : Sheaf J (ModuleCat.{v} R)) (n : ℕ) {X Y : C}
    (i : X ⟶ Y) :
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} n Y →ₗ[R]
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} n X :=
  IsLinearMap.mk' ((((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj
      F).cohomologyPresheaf n).map i.op).hom
    { map_add := map_add _
      map_smul r x := by
        rw [cohomology_smul, cohomology_smul]
        -- this is naturality of the scalar endomorphism, evaluated on `x` one map at a time
        exact congr($(((cohomologyPresheafFunctor J n).map
          ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map
            (r • 𝟙 F))).naturality i.op) x).symm }

/-- The linear restriction map is the restriction map of the cohomology presheaf. -/
@[simp]
lemma cohomologyRestrictLinear_apply (F : Sheaf J (ModuleCat.{v} R)) (n : ℕ) {X Y : C} (i : X ⟶ Y)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} n Y) :
    cohomologyRestrictLinear F n i x = (((sheafCompose J
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).cohomologyPresheaf n).map i.op x :=
  (rfl)

/-- Restriction along the identity is the identity. -/
@[simp]
lemma cohomologyRestrictLinear_id (F : Sheaf J (ModuleCat.{v} R)) (n : ℕ) (X : C) :
    cohomologyRestrictLinear.{u, v, w, w'} F n (𝟙 X) = LinearMap.id := by
  ext x
  rw [cohomologyRestrictLinear_apply, op_id, CategoryTheory.Functor.map_id]
  exact ConcreteCategory.id_apply x

/-- Restriction along a composite is the composite of the restrictions. -/
lemma cohomologyRestrictLinear_comp (F : Sheaf J (ModuleCat.{v} R)) (n : ℕ) {X Y Z : C} (i : X ⟶ Y)
    (j : Y ⟶ Z) :
    cohomologyRestrictLinear.{u, v, w, w'} F n (i ≫ j) =
      (cohomologyRestrictLinear F n i).comp (cohomologyRestrictLinear F n j) := by
  ext x
  rw [LinearMap.comp_apply, cohomologyRestrictLinear_apply, op_comp,
    CategoryTheory.Functor.map_comp, cohomologyRestrictLinear_apply, cohomologyRestrictLinear_apply]
  exact ConcreteCategory.comp_apply _ _ x

/-- The maps induced by a morphism of coefficient sheaves commute with restriction. -/
lemma cohomologyMapLinear_comp_cohomologyRestrictLinear (f : F ⟶ G) (n : ℕ) {X Y : C} (i : X ⟶ Y) :
    (cohomologyMapLinear.{u, v, w, w'} f n X).comp (cohomologyRestrictLinear F n i) =
      (cohomologyRestrictLinear G n i).comp (cohomologyMapLinear f n Y) := by
  ext x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cohomologyMapLinear_apply,
    cohomologyRestrictLinear_apply, cohomologyRestrictLinear_apply, cohomologyMapLinear_apply]
  -- this is naturality of the map of cohomology presheaves, evaluated on `x` one map at a time
  exact congr($(((cohomologyPresheafFunctor J n).map
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map f)).naturality i.op) x)

/-- Degree-zero cohomology is linearly equivalent to sections. -/
noncomputable def cohomologyZeroSectionsLinearEquiv
    (F : Sheaf J (ModuleCat.{v} R)) (X : C) :
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} 0 X ≃ₗ[R]
      F.obj.obj (op X) :=
  { TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F) X with
    map_smul' := fun r x ↦ by
      rw [cohomology_smul]
      refine (TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv_naturality_right
        ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map (r • 𝟙 F)) X x).trans ?_
      -- Forgetting the module structure keeps the section map on elements.
      change ((r • 𝟙 F).hom.app (op X)).hom _ = _
      simp only [Hom.smul_hom, NatTrans.app_smul, ModuleCat.hom_smul, LinearMap.smul_apply,
        ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, ModuleCat.hom_id,
        LinearMap.id_apply]
      -- The ring identity acts as the identity and the linear map uses the same forward function.
      rfl }

/-- The linear comparison has the same forward map as the additive comparison. -/
@[simp]
lemma cohomologyZeroSectionsLinearEquiv_apply
    (F : Sheaf J (ModuleCat.{v} R)) (X : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} 0 X) :
    cohomologyZeroSectionsLinearEquiv F X x = TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F) X x :=
  (rfl)

/-- The linear comparison sends a section back to the same class as the additive comparison. -/
@[simp]
lemma cohomologyZeroSectionsLinearEquiv_symm_apply
    (F : Sheaf J (ModuleCat.{v} R)) (X : C) (s : F.obj.obj (op X)) :
    (cohomologyZeroSectionsLinearEquiv F X).symm s =
      (TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv
        ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F) X).symm s :=
  (rfl)

/-- The linear comparison of degree-zero cohomology with sections is natural in the coefficient
sheaf. -/
lemma cohomologyZeroSectionsLinearEquiv_cohomologyMapLinear (f : F ⟶ G) (X : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} 0 X) :
    cohomologyZeroSectionsLinearEquiv G X (cohomologyMapLinear f 0 X x) =
      f.hom.app (op X) (cohomologyZeroSectionsLinearEquiv F X x) := by
  rw [cohomologyMapLinear_apply, cohomologyZeroSectionsLinearEquiv_apply,
    cohomologyZeroSectionsLinearEquiv_apply]
  -- forgetting the module structures does not change `f` on sections, by definition
  exact TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv_naturality_right _ X x

/-- The inverse of the linear comparison of degree-zero cohomology with sections is natural in the
coefficient sheaf. -/
lemma cohomologyMapLinear_cohomologyZeroSectionsLinearEquiv_symm (f : F ⟶ G) (X : C)
    (s : F.obj.obj (op X)) :
    cohomologyMapLinear f 0 X ((cohomologyZeroSectionsLinearEquiv.{u, v, w, w'} F X).symm s) =
      (cohomologyZeroSectionsLinearEquiv G X).symm (f.hom.app (op X) s) := by
  rw [LinearEquiv.eq_symm_apply, cohomologyZeroSectionsLinearEquiv_cohomologyMapLinear,
    LinearEquiv.apply_symm_apply]

/-- The linear comparison of degree-zero cohomology with sections is compatible with restriction. -/
lemma cohomologyZeroSectionsLinearEquiv_cohomologyRestrictLinear (F : Sheaf J (ModuleCat.{v} R))
    {X Y : C} (i : X ⟶ Y)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} 0 Y) :
    cohomologyZeroSectionsLinearEquiv F X (cohomologyRestrictLinear F 0 i x) =
      F.obj.map i.op (cohomologyZeroSectionsLinearEquiv F Y x) := by
  rw [cohomologyRestrictLinear_apply, cohomologyZeroSectionsLinearEquiv_apply,
    cohomologyZeroSectionsLinearEquiv_apply]
  -- forgetting the module structures does not change the restriction maps, by definition
  exact TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv_naturality_left _ i x

/-- The inverse of the linear comparison of degree-zero cohomology with sections is compatible with
restriction. -/
lemma cohomologyRestrictLinear_cohomologyZeroSectionsLinearEquiv_symm
    (F : Sheaf J (ModuleCat.{v} R)) {X Y : C} (i : X ⟶ Y) (s : F.obj.obj (op Y)) :
    cohomologyRestrictLinear F 0 i ((cohomologyZeroSectionsLinearEquiv.{u, v, w, w'} F Y).symm s) =
      (cohomologyZeroSectionsLinearEquiv F X).symm (F.obj.map i.op s) := by
  rw [LinearEquiv.eq_symm_apply, cohomologyZeroSectionsLinearEquiv_cohomologyRestrictLinear,
    LinearEquiv.apply_symm_apply]

end

end CategoryTheory.Sheaf
