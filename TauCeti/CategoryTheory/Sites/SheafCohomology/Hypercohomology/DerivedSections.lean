/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda
public import TauCeti.CategoryTheory.Shift.Limits
import TauCeti.CategoryTheory.Preadditive.Yoneda

/-!
# Derived sections on a ringed site

`CategoryTheory.Sheaf.derivedSectionsFunctor` is represented by the free module sheaf on
a site object in degree zero. Its shifts preserve small limits.
`CategoryTheory.Sheaf.derivedSectionsZeroAddEquiv` identifies morphisms between the
corresponding objects in degree zero with sections, compatibly with restriction.
`CategoryTheory.Sheaf.derivedSectionsShiftAddEquiv` identifies derived sections of degree `q`
with morphisms to the object shifted by `q`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite DerivedCategory

universe w v u

open SheafOfModules

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{v}) [HasSheafify J AddCommGrpCat.{v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasDerivedCategory.{w} (SheafOfModules.{v} R)] (U : C)

local notation "S" => DerivedCategory.singleFunctor (SheafOfModules R) 0
local notation "P" X:arg => Functor.obj (freeYonedaFunctor R) X

/-- Degree-zero derived morphisms from the free sheaf on `U` to a sheaf `M` in degree
zero are the sections of `M` over `U`, as an additive group. -/
def derivedSectionsZeroAddEquiv (M : SheafOfModules.{v} R) :
    ((S).obj (P U) ⟶ (S).obj M) ≃+ M.val.obj (op U) := by
  let e : M.val.obj (op U) ≃+ ((S).obj (P U) ⟶ (S).obj M) :=
    { toEquiv := (freeYonedaEquiv R U M).symm.trans
        (Functor.FullyFaithful.ofFullyFaithful S).homEquiv
      map_add' := fun x y ↦ by
        have : (SheafOfModules.evaluation.{v} R (op U)).Additive :=
          inferInstanceAs (SheafOfModules.forget.{v} R ⋙
            PresheafOfModules.evaluation R.obj (op U)).Additive
        have h := Functor.CorepresentableBy.homEquiv_symm_add
          (G := SheafOfModules.evaluation R (op U) ⋙ forget₂ _ AddCommGrpCat)
          (freeYonedaCorepresentableBy R U) (X := M) x y
        rw [freeYonedaCorepresentableBy_homEquiv R U M] at h
        exact (congrArg (S).map h).trans (S).map_add }
  exact e.symm

/-- Evaluate a derived morphism by taking its preimage in the category of sheaves. -/
@[simp]
lemma derivedSectionsZeroAddEquiv_apply (M : SheafOfModules.{v} R) (f : (S).obj (P U) ⟶ (S).obj M) :
    derivedSectionsZeroAddEquiv R U M f = freeYonedaEquiv R U M ((S).preimage f) :=
  (rfl)

/-- A section gives the image of its representing morphism in the derived category. -/
@[simp]
lemma derivedSectionsZeroAddEquiv_symm_apply (M : SheafOfModules.{v} R) (x : M.val.obj (op U)) :
    (derivedSectionsZeroAddEquiv R U M).symm x = (S).map ((freeYonedaEquiv R U M).symm x) :=
  (rfl)

/-- Precomposition along a map of site objects acts by restriction of sections. -/
lemma derivedSectionsZeroAddEquiv_naturality {V : C} (i : U ⟶ V) (M : SheafOfModules.{v} R)
    (f : (S).obj (P V) ⟶ (S).obj M) :
    derivedSectionsZeroAddEquiv R U M ((S).map ((freeYonedaFunctor R).map i) ≫ f) =
      M.val.map i.op (derivedSectionsZeroAddEquiv R V M f) := by
  rw [derivedSectionsZeroAddEquiv_apply, Functor.preimage_comp, Functor.preimage_map,
    freeYonedaEquiv_naturality, derivedSectionsZeroAddEquiv_apply]

/-- The degree-zero derived sections functor over `U`, represented by the free module
sheaf on `U` placed in degree zero. -/
def derivedSectionsFunctor : DerivedCategory (SheafOfModules.{v} R) ⥤ AddCommGrpCat.{w} :=
  preadditiveCoyoneda.obj (op ((S).obj (P U)))

local notation "H" => derivedSectionsFunctor R U

/-- Identify the functor on objects and maps with the additive coyoneda functor.
This expansion is explicit because it is expensive in mapped tower expressions. -/
lemma derivedSectionsFunctor_def :
    derivedSectionsFunctor R U = preadditiveCoyoneda.obj (op ((S).obj (P U))) :=
  (rfl)

/-- Derived sections take distinguished triangles to exact sequences. -/
instance derivedSectionsFunctor_isHomological : (H).IsHomological :=
  inferInstanceAs (preadditiveCoyoneda.obj (op ((S).obj (P U)))).IsHomological

/-- The degree `q` group of derived sections evaluates the functor on the shifted object. -/
instance derivedSectionsFunctorShiftSequence : (H).ShiftSequence ℤ :=
  Functor.ShiftSequence.tautological _ _

/-- Derived sections of `K` of degree `q` over `U` are the morphisms to `K⟦q⟧` from the free
sheaf on `U` in degree zero, as an additive group. -/
def derivedSectionsShiftAddEquiv (q : ℤ) (K : DerivedCategory (SheafOfModules.{v} R)) :
    ((H).shift q).obj K ≃+ ((S).obj (P U) ⟶ K⟦q⟧) :=
  AddEquiv.refl _

/-- A morphism `φ` acts on derived sections of degree `q` by postcomposition with `φ⟦q⟧'`. -/
@[simp]
lemma derivedSectionsShiftAddEquiv_map (q : ℤ) {K L : DerivedCategory (SheafOfModules.{v} R)}
    (φ : K ⟶ L) (x : ((H).shift q).obj K) :
    derivedSectionsShiftAddEquiv R U q L (((H).shift q).map φ x) =
      derivedSectionsShiftAddEquiv R U q K x ≫ φ⟦q⟧' :=
  (rfl)

/-- In every degree the section functor acts by postcomposition on shifted morphisms.
As for `derivedSectionsFunctor_def`, expand only on request. -/
lemma derivedSectionsFunctor_shift (q : ℤ) :
    (H).shift q = (preadditiveCoyoneda.obj (op ((S).obj (P U)))).shift q :=
  (rfl)

/-- Every integer shift of the derived sections functor preserves small limits. -/
instance derivedSectionsFunctor_preservesLimits_shift (q : ℤ) :
    PreservesLimits ((H).shift q) := by
  rw [derivedSectionsFunctor_shift]
  exact Functor.preservesLimits_shift (preadditiveCoyoneda.obj (op ((S).obj (P U)))) q

end CategoryTheory.Sheaf
