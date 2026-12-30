/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda
public import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
public import TauCeti.CategoryTheory.Triangulated.Milnor

/-!
# Milnor sequences for derived sections on a ringed site

On a small ringed site, write `Hᵐ(U, K)` for the additive group of morphisms from the
free module sheaf on `U` in degree zero to `K⟦m⟧` in the derived category.
This is degree `m` of `SheafOfModules.derivedSectionsFunctor`.

## Main results

* `SheafOfModules.derivedSectionsZeroAddEquiv` identifies degree-zero morphisms between
  the two sheaves in degree zero with sections, naturally in both variables.
* Given a tower with product and a distinguished triangle `L ⟶ ∏ Kₙ ⟶ ∏ Kₙ ⟶ L⟦1⟧`
  whose middle arrow is the tower difference, apply
  `CategoryTheory.Functor.milnorShortExactSequence_shortExact` to the derived sections functor.
  The two product comparisons are invertible because both shifts preserve countable products.
  `CategoryTheory.Functor.milnorπ_towerLimCone_π_app` identifies the stage maps.
* `SheafOfModules.injective_map_projection_of_isZero_towerLimOne` gives injectivity on
  degree `m` sections at stage `N` if lim¹ vanishes in degree `m - 1` and every transition
  from a stage `n ≥ N` to `N` is injective in degree `m`.

## References

* The Stacks Project, *Cohomology on Sites*, Lemmas 21.23.2 and 21.23.6, Tags 0D6K and 0D6L.
* `CategoryTheory.Functor.milnorShortExactSequence_shortExact` for homological functors.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Pretriangulated DerivedCategory

universe u

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) (U : C)

local notation "S" => DerivedCategory.singleFunctor (SheafOfModules R) 0
local notation "P" X:arg => Functor.obj (freeYonedaFunctor R) X

/-- Degree-zero derived morphisms from the free sheaf on `U` to a sheaf `M` in degree
zero are the sections of `M` over `U`, as an additive group. -/
def derivedSectionsZeroAddEquiv (M : SheafOfModules.{u} R) :
    ((S).obj (P U) ⟶ (S).obj M) ≃+ M.val.obj (op U) where
  toEquiv := (Functor.FullyFaithful.ofFullyFaithful S).homEquiv.symm.trans (freeYonedaEquiv R U M)
  map_add' f g := by
    have h : (S).preimage (f + g) = (S).preimage f + (S).preimage g := by
      apply (S).map_injective
      simp only [Functor.map_add, Functor.map_preimage]
    have eval (a : P U ⟶ M) : freeYonedaEquiv R U M a =
        a.val.app (op U) (freeYonedaEquiv R U (P U) (𝟙 _)) := by
      simpa only [Category.id_comp] using freeYonedaEquiv_comp R (𝟙 (P U)) a
    -- The inverse of the fully faithful hom equivalence is the functor's preimage.
    change freeYonedaEquiv R U M ((S).preimage (f + g)) = _
    rw [h, eval, add_val, PresheafOfModules.add_app]
    -- Addition of ModuleCat morphisms evaluates pointwise by definition.
    exact congrArg₂ (· + ·) (eval ((S).preimage f)).symm (eval ((S).preimage g)).symm

/-- Evaluate a derived morphism by taking its preimage in the category of sheaves. -/
@[simp]
lemma derivedSectionsZeroAddEquiv_apply (M : SheafOfModules.{u} R) (f : (S).obj (P U) ⟶ (S).obj M) :
    derivedSectionsZeroAddEquiv R U M f = freeYonedaEquiv R U M ((S).preimage f) :=
  (rfl)

/-- A section gives the image of its representing morphism in the derived category. -/
@[simp]
lemma derivedSectionsZeroAddEquiv_symm_apply (M : SheafOfModules.{u} R) (x : M.val.obj (op U)) :
    (derivedSectionsZeroAddEquiv R U M).symm x = (S).map ((freeYonedaEquiv R U M).symm x) :=
  (rfl)

/-- Postcomposition acts on the corresponding section by the coefficient map. -/
lemma derivedSectionsZeroAddEquiv_comp {M N : SheafOfModules.{u} R}
    (f : (S).obj (P U) ⟶ (S).obj M) (g : M ⟶ N) :
    derivedSectionsZeroAddEquiv R U N (f ≫ (S).map g) =
      g.val.app (op U) (derivedSectionsZeroAddEquiv R U M f) := by
  simp only [derivedSectionsZeroAddEquiv_apply, Functor.preimage_comp, Functor.preimage_map,
    freeYonedaEquiv_comp]

/-- Precomposition along a map of site objects acts by restriction of sections. -/
lemma derivedSectionsZeroAddEquiv_naturality {V : C} (i : U ⟶ V) (M : SheafOfModules.{u} R)
    (f : (S).obj (P V) ⟶ (S).obj M) :
    derivedSectionsZeroAddEquiv R U M ((S).map ((freeYonedaFunctor R).map i) ≫ f) =
      M.val.map i.op (derivedSectionsZeroAddEquiv R V M f) := by
  rw [derivedSectionsZeroAddEquiv_apply, Functor.preimage_comp, Functor.preimage_map,
    freeYonedaEquiv_naturality, derivedSectionsZeroAddEquiv_apply]

attribute [local instance] Limits.hasProduct_comp

/-- Shrink from the hom universe before composing with the shift equivalence. -/
local instance preservesProducts_shiftedCoyoneda {D : Type*} [Category* D] [Preadditive D]
    [HasShift D ℤ] (X : Dᵒᵖ) (q : ℤ) :
    PreservesLimitsOfShape (Discrete ℕ) ((preadditiveCoyoneda.obj X).shift q) := by
  have := preservesSmallestLimits_of_preservesLimits (preadditiveCoyoneda.obj X)
  have : PreservesLimitsOfShape (Discrete ℕ) (shiftFunctor D q ⋙ preadditiveCoyoneda.obj X) :=
    comp_preservesLimitsOfShape (shiftFunctor D q) (preadditiveCoyoneda.obj X)
  exact preservesLimitsOfShape_of_natIso ((preadditiveCoyoneda.obj X).isoShift q)

/-- Resolve kernels before unfolding the mapped tower difference. -/
local instance hasKernel_groupMap {X Y : AddCommGrpCat.{u}} (f : X ⟶ Y) : HasKernel f :=
  HasKernels.has_limit f

/-- Resolve cokernels before unfolding the mapped tower difference. -/
local instance hasCokernel_groupMap {X Y : AddCommGrpCat.{u}} (f : X ⟶ Y) : HasCokernel f :=
  HasCokernels.has_colimit f

/-- The degree-zero derived sections functor over `U`, represented by the free module
sheaf on `U` placed in degree zero. -/
def derivedSectionsFunctor : DerivedCategory (SheafOfModules.{u} R) ⥤ AddCommGrpCat.{u} :=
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

/-- In every degree the section functor acts by postcomposition on shifted morphisms.
As for `derivedSectionsFunctor_def`, expand only on request. -/
lemma derivedSectionsFunctor_shift (q : ℤ) :
    (H).shift q = (preadditiveCoyoneda.obj (op ((S).obj (P U)))).shift q :=
  (rfl)

/-- Every shift of derived sections preserves countable products. -/
instance derivedSectionsFunctor_preservesProducts_shift (q : ℤ) :
    PreservesLimitsOfShape (Discrete ℕ) ((H).shift q) := by
  rw [derivedSectionsFunctor_shift]
  exact preservesProducts_shiftedCoyoneda (op ((S).obj (P U))) q

/-- Use the products of abelian groups directly for the values of shifted sections. -/
local instance hasProduct_shiftedSections (F : ℕᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u} R))
    (q : ℤ) : HasProduct (fun n : ℕ ↦ ((H).shift q).obj (F.obj (op n))) :=
  HasLimitsOfShape.has_limit _

variable (K : ℕᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u} R))
  [HasProduct fun n : ℕ ↦ K.obj (op n)] {L : DerivedCategory (SheafOfModules.{u} R)}
  (i : L ⟶ ∏ᶜ fun n : ℕ ↦ K.obj (op n))
  (p : (∏ᶜ fun n : ℕ ↦ K.obj (op n)) ⟶ L⟦(1 : ℤ)⟧)
  (hT : Triangle.mk i K.towerDifference p ∈ distTriang _) (m : ℤ)

include hT in
/-- For a distinguished product-difference triangle, the map on degree `m` derived sections
to stage `N` is injective if lim¹ vanishes in degree `m - 1` and all transitions from
stages `n ≥ N` to `N` are injective in degree `m`. -/
theorem injective_map_projection_of_isZero_towerLimOne (N : ℕ)
    (hz : IsZero (K ⋙ (H).shift (m - 1)).towerLimOne)
    (hm : ∀ n : ℕ, ∀ h : N ≤ n, Function.Injective ((K ⋙ (H).shift m).map (homOfLE h).op)) :
    Function.Injective (((H).shift m).map (i ≫ Pi.π _ N)) := by
  apply (AddCommGrpCat.mono_iff_injective _).mp
  exact K.mono_map_π_of_isZero_towerLimOne H i p hT m N hz fun n h ↦
    (AddCommGrpCat.mono_iff_injective _).mpr (hm n h)

end SheafOfModules
