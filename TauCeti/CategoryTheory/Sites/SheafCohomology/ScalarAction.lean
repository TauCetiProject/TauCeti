/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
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
linear map. The Ext universe can differ from the universe of sections.
`CategoryTheory.Sheaf.cohomologyZeroSectionsLinearEquiv` identifies degree zero with
sections.

For an `R`-algebra `S` and a sheaf of `S`-modules, the comparison
`CategoryTheory.Sheaf.cohomologyRestrictScalarsLinearEquiv` identifies cohomology after
restriction to `R` with restriction of scalars of the original cohomology. It is natural in
the coefficient sheaf and compatible with the degree-zero identification with sections.
This comparison is useful for the coefficient maps in Hodge filtrations.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, §3.3.
* Formal Conjectures authors, [Filtration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/8e2c6e031559b77a70734c30de60f6df95fc7eba/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean), for the restriction comparison in the Hodge filtration.

The scalar action follows `AlgebraicGeometry.Scheme.Modules.cohomologyModule` for schemes,
using Mathlib's `Sheaf.cohomologyPresheafFunctor` evaluated at the given object.
We use `AdditiveFunctor.valueModule` and
`TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv` for the action and the degree-zero
comparison.

-/

public section

open CategoryTheory Opposite

universe u v w w' u₁ u₂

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

end

end CategoryTheory.Sheaf

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
  {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] [Algebra R S]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} S) AddCommGrpCat.{v})]

/-- Scalar multiplication on restricted cohomology agrees with multiplication by the image. -/
private lemma cohomologyRestrictScalars_smul (F : Sheaf J (ModuleCat.{v} S))
    (n : ℕ) (X : C) (r : R)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} S) AddCommGrpCat.{v})).obj F).H'.{w'} n X) :
    (letI : Module R
        (((sheafCompose J (forget₂ (ModuleCat.{v} S) AddCommGrpCat.{v})).obj F).H'.{w'} n X) :=
        cohomologyModule
          ((sheafCompose J (ModuleCat.restrictScalars.{v} (algebraMap R S))).obj F) n X
     r • x) = (algebraMap R S r) • x := by
  -- The forgetful images of the scalar endomorphisms agree sectionwise. The two
  -- `cohomology_smul` applications use the restricted and original module structures.
  exact (cohomology_smul
    ((sheafCompose J (ModuleCat.restrictScalars.{v} (algebraMap R S))).obj F) n X r x).trans
      (cohomology_smul F n X (algebraMap R S r) x).symm

/-- Restricting the coefficient sheaf identifies evaluated cohomology with the restriction
of scalars of its original cohomology. -/
noncomputable def cohomologyRestrictScalarsLinearEquiv (F : Sheaf J (ModuleCat.{v} S))
    (n : ℕ) (X : C) :
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj
      ((sheafCompose J (ModuleCat.restrictScalars.{v} (algebraMap R S))).obj F)).H'.{w'} n X ≃ₗ[R]
      RestrictScalars R S
        (((sheafCompose J (forget₂ (ModuleCat.{v} S) AddCommGrpCat.{v})).obj F).H'.{w'} n X) where
  -- The forgetful images of the two sheaves have identical underlying sections and maps.
  -- `RestrictScalars` keeps the additive group of the original cohomology.
  toFun x := (RestrictScalars.addEquiv R S _).symm x
  invFun x := RestrictScalars.addEquiv R S _ x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    apply (RestrictScalars.addEquiv R S _).injective
    rw [RestrictScalars.addEquiv_map_smul]
    exact cohomologyRestrictScalars_smul F n X r x

/-- The comparison keeps the underlying cohomology class. -/
lemma cohomologyRestrictScalarsLinearEquiv_apply (F : Sheaf J (ModuleCat.{v} S))
    (n : ℕ) (X : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj
      ((sheafCompose J (ModuleCat.restrictScalars.{v} (algebraMap R S))).obj F)).H'.{w'} n X) :
    cohomologyRestrictScalarsLinearEquiv (R := R) F n X x =
      (RestrictScalars.addEquiv R S _).symm x := by
  rfl

/-- The inverse comparison preserves the underlying cohomology class. -/
lemma cohomologyRestrictScalarsLinearEquiv_symm_apply (F : Sheaf J (ModuleCat.{v} S))
    (n : ℕ) (X : C)
    (x : RestrictScalars R S
      (((sheafCompose J (forget₂ (ModuleCat.{v} S) AddCommGrpCat.{v})).obj F).H'.{w'} n X)) :
    (cohomologyRestrictScalarsLinearEquiv (R := R) F n X).symm x =
      RestrictScalars.addEquiv R S _ x := by
  rfl

/-- The comparison is natural in the coefficient sheaf. -/
lemma cohomologyRestrictScalarsLinearEquiv_naturality
    {F G : Sheaf J (ModuleCat.{v} S)} (f : F ⟶ G) (n : ℕ) (X : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj
      ((sheafCompose J (ModuleCat.restrictScalars.{v} (algebraMap R S))).obj F)).H'.{w'} n X) :
    RestrictScalars.addEquiv R S _ (cohomologyRestrictScalarsLinearEquiv (R := R) G n X
        (cohomologyMapLinear
          ((sheafCompose J (ModuleCat.restrictScalars.{v} (algebraMap R S))).map f) n X x)) =
      cohomologyMapLinear f n X
        (RestrictScalars.addEquiv R S _
          (cohomologyRestrictScalarsLinearEquiv (R := R) F n X x)) := by
  -- Both forgetful images of `f` are the same map of additive sheaves. The comparison
  -- on the underlying additive groups is the identity.
  exact (cohomologyMapLinear_apply
    ((sheafCompose J (ModuleCat.restrictScalars.{v} (algebraMap R S))).map f) n X x).trans
      (cohomologyMapLinear_apply f n X x).symm

/-- In degree zero the comparison commutes with the identifications with sections. -/
lemma cohomologyZeroSectionsLinearEquiv_cohomologyRestrictScalarsLinearEquiv
    (F : Sheaf J (ModuleCat.{v} S))
    (X : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj
      ((sheafCompose J (ModuleCat.restrictScalars.{v} (algebraMap R S))).obj F)).H'.{w'} 0 X) :
    cohomologyZeroSectionsLinearEquiv F X
        (RestrictScalars.addEquiv R S _ (cohomologyRestrictScalarsLinearEquiv (R := R) F 0 X x)) =
      cohomologyZeroSectionsLinearEquiv
        ((sheafCompose J (ModuleCat.restrictScalars.{v} (algebraMap R S))).obj F) X x := by
  -- Restriction changes the scalar structure of sections, and preserves their
  -- underlying additive groups and the degree-zero comparison.
  exact (cohomologyZeroSectionsLinearEquiv_apply F X
    (RestrictScalars.addEquiv R S _ (cohomologyRestrictScalarsLinearEquiv (R := R) F 0 X x))).trans
      (cohomologyZeroSectionsLinearEquiv_apply
        ((sheafCompose J (ModuleCat.restrictScalars.{v} (algebraMap R S))).obj F) X x).symm

end CategoryTheory.Sheaf
