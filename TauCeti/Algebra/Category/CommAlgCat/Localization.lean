/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits

/-!
# Localization of bundled commutative algebras

For a submonoid `M` of a commutative ring `R`, invert the product of each finite subset of
`M`. Inclusion of finite subsets gives a filtered diagram of principal localizations, whose
colimit is any localization of `R` at `M`. This presentation lets properties stable under
filtered colimits pass from principal localizations to arbitrary localizations. Since the
forgetful functor to commutative rings preserves filtered colimits, the same presentation holds for
the underlying rings (`Submonoid.localizationAwayRingCoconeIsColimit`).

The construction uses the universal property of localization, through Mathlib's
`IsLocalization.liftAlgHom` and `IsLocalization.algHom_subsingleton`.

In addition, every commutative `R`-algebra `A` localizes at `Algebra.algebraMapSubmonoid A M` to a
commutative `Localization M`-algebra `Localization (Algebra.algebraMapSubmonoid A M)` via
Mathlib's `localizationAlgebra`. On `R`-algebra homomorphisms `f : A →ₐ[R] B`,
`IsLocalization.map` induces a `Localization M`-algebra homomorphism acting as `f` on canonical
numerators, assembling into `CommAlgCat.localizationFunctor M : CommAlgCat R ⥤ CommAlgCat
(Localization M)` and agreeing as an `R`-linear map with the localized module map of `f`
(`CommAlgCat.localizationFunctor_map_toLinearMap`). On objects, `CommAlgCat.localizationFunctor M`
is identified with `Localization (Algebra.algebraMapSubmonoid A M)`
(`CommAlgCat.localizationFunctorEquiv`), and as a functor it is naturally isomorphic to
`CommAlgCat.extendScalars R (Localization M)` (`CommAlgCat.localizationFunctorIsoExtendScalars`).
-/

public section

open CategoryTheory Limits

universe u v

namespace Submonoid

open CommAlgCat

variable {R : Type u} [CommRing R] (M : Submonoid R)

/-- Morphisms from a localization are unique as morphisms of algebras over the base ring. -/
theorem isLocalization_hom_ext {A B : CommAlgCat.{u} R} [IsLocalization M A]
    (f g : A ⟶ B) : f = g :=
  hom_ext ((IsLocalization.algHom_subsingleton (S := A) (P := B) M).elim _ _)

/-- The diagram which inverts the product of a finite set of denominators. -/
noncomputable def localizationAwayDiagram : Finset M ⥤ CommAlgCat.{u} R where
  obj s := .of R (Localization.Away (∏ x ∈ s, (x : R)))
  map {s t} h := ofHom <| IsLocalization.Away.liftAlgHom (∏ x ∈ s, (x : R))
    (f := Algebra.ofId R (Localization.Away (∏ x ∈ t, (x : R))))
    (IsLocalization.Away.isUnit_of_dvd _
      (Finset.prod_dvd_prod_of_subset s t (fun x : M ↦ (x : R)) (leOfHom h)))
  map_id s := (Submonoid.powers (∏ x ∈ s, (x : R))).isLocalization_hom_ext _ _
  map_comp {s _ _} _ _ := (Submonoid.powers (∏ x ∈ s, (x : R))).isLocalization_hom_ext _ _

/-- Each stage of the principal-localization diagram is the expected localization algebra. -/
@[simp]
theorem localizationAwayDiagram_obj (s : Finset M) :
    (localizationAwayDiagram M).obj s = .of R (Localization.Away (∏ x ∈ s, (x : R))) := (rfl)

/-- A transition map lifts the base map to the larger principal localization. -/
@[simp]
theorem localizationAwayDiagram_map {s t : Finset M} (h : s ⟶ t) :
    eqToHom (localizationAwayDiagram_obj M s).symm ≫
        (localizationAwayDiagram M).map h ≫ eqToHom (localizationAwayDiagram_obj M t) = ofHom
      (IsLocalization.Away.liftAlgHom (∏ x ∈ s, (x : R))
        (f := Algebra.ofId R (Localization.Away (∏ x ∈ t, (x : R))))
        (IsLocalization.Away.isUnit_of_dvd _
          (Finset.prod_dvd_prod_of_subset s t (fun x : M ↦ (x : R)) (leOfHom h)))) := by
  unfold localizationAwayDiagram
  simp

variable (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S]

/-- The canonical cocone from principal localizations to a localization at all denominators. -/
noncomputable def localizationAwayCocone : Cocone (localizationAwayDiagram M) where
  pt := .of R S
  ι :=
    { app := fun s ↦ ofHom <| IsLocalization.Away.liftAlgHom (∏ x ∈ s, (x : R))
        (f := Algebra.ofId R S)
        (by
          rw [Algebra.ofId_apply, map_prod]
          exact IsUnit.prod_iff.mpr fun x _ ↦ IsLocalization.map_units S x)
      naturality := fun s t h ↦
        (Submonoid.powers (∏ x ∈ s, (x : R))).isLocalization_hom_ext
          (A := .of R (Localization.Away (∏ x ∈ s, (x : R)))) _ _ }

/-- The localization cocone has the specified localization algebra as its apex. -/
@[simp]
theorem localizationAwayCocone_pt : (localizationAwayCocone M S).pt = .of R S := (rfl)

/-- A leg of the localization cocone is the canonical lift to the full localization. -/
@[simp]
theorem localizationAwayCocone_ι_app (s : Finset M) :
    eqToHom (localizationAwayDiagram_obj M s).symm ≫
        (localizationAwayCocone M S).ι.app s ≫ eqToHom (localizationAwayCocone_pt M S) = ofHom
      (IsLocalization.Away.liftAlgHom (∏ x ∈ s, (x : R)) (f := Algebra.ofId R S)
        (by
          rw [Algebra.ofId_apply, map_prod]
          exact IsUnit.prod_iff.mpr fun x _ ↦ IsLocalization.map_units S x)) := by
  unfold localizationAwayCocone localizationAwayDiagram
  simp

/-- Every localization is the filtered colimit of principal localizations indexed by finite
sets of denominators. No finite generation, domain or Noetherian hypothesis is required. -/
noncomputable def localizationAwayCoconeIsColimit : IsColimit (localizationAwayCocone M S) := by
  classical
  refine
    { desc := fun c ↦ ofHom <| IsLocalization.liftAlgHom (M := M)
        (f := Algebra.ofId R c.pt) (fun x ↦ ?_)
      fac := fun c s ↦ ?_
      uniq := fun c m _ ↦ ?_ }
  · have hx : IsUnit (algebraMap R (Localization.Away (∏ y ∈ ({x} : Finset M), (y : R))) x) := by
      simpa using IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (∏ y ∈ ({x} : Finset M), (y : R)))
        (∏ y ∈ ({x} : Finset M), (y : R))
    let f : Localization.Away (∏ y ∈ ({x} : Finset M), (y : R)) →ₐ[R] c.pt :=
      (c.ι.app {x}).hom
    simpa only [Algebra.ofId_apply, AlgHom.commutes] using hx.map f
  · exact (Submonoid.powers (∏ x ∈ s, (x : R))).isLocalization_hom_ext
      (A := .of R (Localization.Away (∏ x ∈ s, (x : R)))) _ _
  · exact M.isLocalization_hom_ext (A := .of R S) _ _

/-- The principal localizations `R[1/∏ s]` as commutative rings, with the canonical maps to the
localization `S` of `R` at `M`, which is the apex. -/
noncomputable abbrev localizationAwayRingCocone :
    Cocone (localizationAwayDiagram M ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) :=
  (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).mapCocone
    ((localizationAwayCocone M S).extend (eqToHom (localizationAwayCocone_pt M S)))

/-- The apex of `Submonoid.localizationAwayRingCocone` is the localization `S`. -/
theorem localizationAwayRingCocone_pt : (localizationAwayRingCocone M S).pt = CommRingCat.of S :=
  rfl

/-- A leg of `Submonoid.localizationAwayRingCocone` is the underlying ring map of the
corresponding leg of the `R`-algebra cocone `Submonoid.localizationAwayCocone`. -/
theorem localizationAwayRingCocone_ι_app_hom (s : Finset M) :
    ((localizationAwayRingCocone M S).ι.app s).hom =
      ((localizationAwayCocone M S).ι.app s ≫
        eqToHom (localizationAwayCocone_pt M S)).hom.toRingHom :=
  rfl

/-- The legs of `Submonoid.localizationAwayRingCocone` are `R`-algebra maps. -/
theorem localizationAwayRingCocone_ι_app_comp_algebraMap (s : Finset M) :
    ((localizationAwayRingCocone M S).ι.app s).hom.comp
        (algebraMap R ((localizationAwayDiagram M).obj s)) = algebraMap R S :=
  RingHom.ext fun x ↦
    (((localizationAwayCocone M S).extend (eqToHom (localizationAwayCocone_pt M S))).ι.app
      s).hom.commutes x

/-- As a commutative ring, every localization is the filtered colimit of the principal
localizations indexed by finite sets of denominators. -/
noncomputable def localizationAwayRingCoconeIsColimit :
    IsColimit (localizationAwayRingCocone M S) := by
  let U := forget₂ (CommAlgCat.{u} R) CommRingCat.{u}
  -- Forgetting the algebra structure preserves this filtered colimit: the forgetful functor
  -- to types preserves it, and the forgetful functor from rings to types reflects it.
  have : PreservesColimitsOfShape (Finset M) (U ⋙ forget CommRingCat) :=
    preservesColimitsOfShape_of_natIso (eqToIso HasForget₂.forget_comp).symm
  have : ReflectsColimit (localizationAwayDiagram M ⋙ U) (forget CommRingCat) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  have : PreservesColimit (localizationAwayDiagram M) U :=
    preservesColimit_of_reflects_of_preserves U (forget CommRingCat)
  exact isColimitOfPreserves U (IsColimit.extendIso _ (localizationAwayCoconeIsColimit M S))

end Submonoid

namespace CommAlgCat

variable {R : Type u} [CommRing R]

/-- The bundled `Localization M`-algebra `Localization (Algebra.algebraMapSubmonoid A M)`
associated with a commutative `R`-algebra `A`. -/
noncomputable abbrev localizationObj (M : Submonoid R) (A : CommAlgCat.{v} R) :
    CommAlgCat.{v} (Localization M) :=
  CommAlgCat.of (Localization M) (Localization (Algebra.algebraMapSubmonoid A M))

private theorem algebraMapSubmonoid_le_comap (M : Submonoid R) {A B : CommAlgCat.{v} R}
    (f : A ⟶ B) :
    Algebra.algebraMapSubmonoid A M ≤
      (Algebra.algebraMapSubmonoid B M).comap f.hom.toRingHom := by
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨m, hm, by simp⟩

/-- Two morphisms out of `localizationObj M A` in `CommAlgCat (Localization M)` agree once they
agree on canonical numerators from `A`. -/
theorem localizationObj_hom_ext {M : Submonoid R} {A : CommAlgCat.{v} R}
    {B : CommAlgCat.{v} (Localization M)} {f g : localizationObj M A ⟶ B}
    (h : ∀ a : A, f.hom (algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) a) =
      g.hom (algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) a)) :
    f = g := by
  apply hom_ext
  apply AlgHom.toRingHom_injective
  exact IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid A M) (RingHom.ext h)

/-- The `Localization M`-algebra homomorphism induced by `f : A ⟶ B` in `CommAlgCat R`. -/
noncomputable def localizationMap (M : Submonoid R) {A B : CommAlgCat.{v} R} (f : A ⟶ B) :
    localizationObj M A ⟶ localizationObj M B :=
  CommAlgCat.ofHom
    { toRingHom := IsLocalization.map (S := Localization (Algebra.algebraMapSubmonoid A M))
        (Localization (Algebra.algebraMapSubmonoid B M)) f.hom.toRingHom
        (algebraMapSubmonoid_le_comap M f)
      commutes' := by
        have h : (IsLocalization.map (S := Localization (Algebra.algebraMapSubmonoid A M))
            (Localization (Algebra.algebraMapSubmonoid B M)) f.hom.toRingHom
            (algebraMapSubmonoid_le_comap M f)).comp
              (algebraMap (Localization M) (Localization (Algebra.algebraMapSubmonoid A M))) =
            algebraMap (Localization M) (Localization (Algebra.algebraMapSubmonoid B M)) := by
          apply IsLocalization.ringHom_ext M
          ext x
          simp only [RingHom.comp_apply,
            ← IsScalarTower.algebraMap_apply R (Localization M)
                (Localization (Algebra.algebraMapSubmonoid A M)),
            ← IsScalarTower.algebraMap_apply R (Localization M)
                (Localization (Algebra.algebraMapSubmonoid B M)),
            IsScalarTower.algebraMap_apply R A (Localization (Algebra.algebraMapSubmonoid A M)),
            IsScalarTower.algebraMap_apply R B (Localization (Algebra.algebraMapSubmonoid B M))]
          rw [IsLocalization.map_eq]
          exact congrArg (algebraMap B (Localization (Algebra.algebraMapSubmonoid B M)))
            (f.hom.commutes x)
        exact fun z ↦ congr($h z) }

/-- `localizationMap M f` acts via `f` on canonical numerators `algebraMap A _ a`. -/
@[simp]
theorem localizationMap_hom_algebraMap (M : Submonoid R) {A B : CommAlgCat.{v} R}
    (f : A ⟶ B) (a : A) :
    (localizationMap M f).hom (algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) a) =
      algebraMap B (Localization (Algebra.algebraMapSubmonoid B M)) (f.hom a) :=
  IsLocalization.map_eq (algebraMapSubmonoid_le_comap M f) a

private theorem localizationMap_hom_mk' (M : Submonoid R) {A B : CommAlgCat.{v} R}
    (f : A ⟶ B) (a : A) (m : M) :
    (localizationMap M f).hom
        (IsLocalization.mk' (Localization (Algebra.algebraMapSubmonoid A M)) a
          ⟨algebraMap R A m, Algebra.mem_algebraMapSubmonoid_of_mem m⟩) =
      IsLocalization.mk' (Localization (Algebra.algebraMapSubmonoid B M)) (f.hom a)
        ⟨algebraMap R B m, Algebra.mem_algebraMapSubmonoid_of_mem m⟩ := by
  refine (IsLocalization.map_mk' (S := Localization (Algebra.algebraMapSubmonoid A M))
    (algebraMapSubmonoid_le_comap M f) a
    ⟨algebraMap R A m, Algebra.mem_algebraMapSubmonoid_of_mem m⟩).trans ?_
  congr 1
  ext
  exact f.hom.commutes m

/-- The functor `CommAlgCat R ⥤ CommAlgCat (Localization M)` sending a commutative `R`-algebra `A`
to `Localization (Algebra.algebraMapSubmonoid A M)`. -/
noncomputable def localizationFunctor (M : Submonoid R) :
    CommAlgCat.{v} R ⥤ CommAlgCat.{v} (Localization M) where
  obj := localizationObj M
  map := localizationMap M
  map_id A := localizationObj_hom_ext fun a ↦ by
    rw [localizationMap_hom_algebraMap]
    rfl
  map_comp f g := localizationObj_hom_ext fun a ↦ by
    -- Morphism composition in `CommAlgCat` evaluates as composition of underlying `AlgHom`s.
    change (localizationMap M (f ≫ g)).hom _ =
      (localizationMap M g).hom ((localizationMap M f).hom _)
    rw [localizationMap_hom_algebraMap, localizationMap_hom_algebraMap,
      localizationMap_hom_algebraMap]
    rfl

/-- Object value of `localizationFunctor M` on `A`. -/
@[simp]
theorem localizationFunctor_obj (M : Submonoid R) (A : CommAlgCat.{v} R) :
    (localizationFunctor M).obj A = localizationObj M A :=
  (rfl)

/-- `R`-algebra structure on `(localizationFunctor M).obj A`. -/
noncomputable instance (M : Submonoid R) (A : CommAlgCat.{v} R) :
    Algebra R ((localizationFunctor M).obj A) :=
  inferInstanceAs (Algebra R (Localization (Algebra.algebraMapSubmonoid A M)))

/-- `A`-algebra structure on `(localizationFunctor M).obj A`. -/
noncomputable instance (M : Submonoid R) (A : CommAlgCat.{v} R) :
    Algebra A ((localizationFunctor M).obj A) :=
  inferInstanceAs (Algebra A (Localization (Algebra.algebraMapSubmonoid A M)))

/-- Compatibility of the `R`- and `A`-algebra structures on `(localizationFunctor M).obj A`. -/
instance (M : Submonoid R) (A : CommAlgCat.{v} R) :
    IsScalarTower R A ((localizationFunctor M).obj A) :=
  inferInstanceAs (IsScalarTower R A (Localization (Algebra.algebraMapSubmonoid A M)))

/-- Compatibility of the `R`- and `Localization M`-algebra structures on
`(localizationFunctor M).obj A`. -/
instance (M : Submonoid R) (A : CommAlgCat.{v} R) :
    IsScalarTower R (Localization M) ((localizationFunctor M).obj A) :=
  inferInstanceAs
    (IsScalarTower R (Localization M) (Localization (Algebra.algebraMapSubmonoid A M)))

/-- `(localizationFunctor M).obj A` is a localization of `A` at
`Algebra.algebraMapSubmonoid A M`. -/
instance (M : Submonoid R) (A : CommAlgCat.{v} R) :
    IsLocalization (Algebra.algebraMapSubmonoid A M) ((localizationFunctor M).obj A) :=
  inferInstanceAs
    (IsLocalization (Algebra.algebraMapSubmonoid A M)
      (Localization (Algebra.algebraMapSubmonoid A M)))

/-- On canonical numerators `algebraMap A _ a`, `(localizationFunctor M).map f` acts through `f`. -/
@[simp]
theorem localizationFunctor_map_hom_algebraMap (M : Submonoid R) {A B : CommAlgCat.{v} R}
    (f : A ⟶ B) (a : A) :
    ((localizationFunctor M).map f).hom
        (algebraMap A ((localizationFunctor M).obj A) a) =
      algebraMap B ((localizationFunctor M).obj B) (f.hom a) :=
  localizationMap_hom_algebraMap M f a

/-- On fractions `a / m`, `(localizationFunctor M).map f` applies `f` to the numerator. -/
@[simp]
theorem localizationFunctor_map_hom_mk' (M : Submonoid R) {A B : CommAlgCat.{v} R}
    (f : A ⟶ B) (a : A) (m : M) :
    ((localizationFunctor M).map f).hom
        (IsLocalization.mk' ((localizationFunctor M).obj A) a
          ⟨algebraMap R A m, Algebra.mem_algebraMapSubmonoid_of_mem m⟩) =
      IsLocalization.mk' ((localizationFunctor M).obj B) (f.hom a)
        ⟨algebraMap R B m, Algebra.mem_algebraMapSubmonoid_of_mem m⟩ :=
  localizationMap_hom_mk' M f a m

/-- Viewed as an `R`-linear map, `(localizationFunctor M).map f` agrees with the localized module
map of `f.hom.toLinearMap` at `M`. -/
theorem localizationFunctor_map_toLinearMap (M : Submonoid R) {A B : CommAlgCat.{v} R}
    (f : A ⟶ B) :
    ((localizationFunctor M).map f).hom.toLinearMap.restrictScalars R =
      IsLocalizedModule.map M
        (IsScalarTower.toAlgHom R A ((localizationFunctor M).obj A)).toLinearMap
        (IsScalarTower.toAlgHom R B ((localizationFunctor M).obj B)).toLinearMap
        f.hom.toLinearMap := by
  refine IsLocalizedModule.ext M
    (IsScalarTower.toAlgHom R A ((localizationFunctor M).obj A)).toLinearMap
    (IsLocalizedModule.map_units
      (IsScalarTower.toAlgHom R B ((localizationFunctor M).obj B)).toLinearMap)
    ?_
  ext a
  exact (localizationFunctor_map_hom_algebraMap M f a).trans
    (IsLocalizedModule.map_apply M
      (IsScalarTower.toAlgHom R A ((localizationFunctor M).obj A)).toLinearMap
      (IsScalarTower.toAlgHom R B ((localizationFunctor M).obj B)).toLinearMap
      f.hom.toLinearMap a).symm

/-- If some `m ∈ M` annihilates `1 : A` (equivalently `A`), then `(localizationFunctor M).obj A` is
the zero algebra. -/
theorem subsingleton_localizationFunctor_obj_of_smul_one_eq_zero {M : Submonoid R}
    {A : CommAlgCat.{v} R} {m : R} (hm : m ∈ M) (h : m • (1 : A) = 0) :
    Subsingleton ((localizationFunctor M).obj A) :=
  IsLocalization.subsingleton (M := Algebra.algebraMapSubmonoid A M)
    (S := (localizationFunctor M).obj A)
    ⟨m, hm, by simpa [Algebra.smul_def] using h⟩

/-- When every element of `M` maps to a unit in `A`, `A ≃ₐ[R] (localizationFunctor M).obj A`. -/
noncomputable def localizationFunctorObjAlgEquivOfIsUnit {M : Submonoid R} (A : CommAlgCat.{v} R)
    (hM : ∀ m ∈ M, IsUnit (algebraMap R A m)) :
    A ≃ₐ[R] (localizationFunctor M).obj A :=
  (IsLocalization.atUnits A (Algebra.algebraMapSubmonoid A M)
    (S := (localizationFunctor M).obj A)
    (by rintro _ ⟨m, hm, rfl⟩; exact hM m hm)).restrictScalars R

/-- `localizationFunctorObjAlgEquivOfIsUnit` acts as `algebraMap A _`. -/
@[simp]
theorem localizationFunctorObjAlgEquivOfIsUnit_apply {M : Submonoid R} (A : CommAlgCat.{v} R)
    (hM : ∀ m ∈ M, IsUnit (algebraMap R A m)) (a : A) :
    localizationFunctorObjAlgEquivOfIsUnit A hM a =
      algebraMap A ((localizationFunctor M).obj A) a :=
  (rfl)

section BaseChange

open scoped TensorProduct

universe w

/-- For a commutative `R`-algebra `A`, `(localizationFunctor M).obj A` is canonically isomorphic
as a `Localization M`-algebra to `Localization (Algebra.algebraMapSubmonoid A M)`. -/
noncomputable def localizationFunctorEquiv (M : Submonoid R) (A : CommAlgCat.{v} R) :
    ((localizationFunctor.{u, v} M).obj A) ≃ₐ[Localization M]
      Localization (Algebra.algebraMapSubmonoid A M) :=
  let e₁ : ((localizationFunctor.{u, v} M).obj A) ≃ₐ[A]
      Localization (Algebra.algebraMapSubmonoid A M) :=
    IsLocalization.algEquiv (Algebra.algebraMapSubmonoid A M) _ _
  (e₁.restrictScalars R).extendScalarsOfIsLocalization (Localization M) M

/-- `localizationFunctorEquiv` commutes with `algebraMap` from `A`. -/
@[simp]
theorem localizationFunctorEquiv_algebraMap (M : Submonoid R) (A : CommAlgCat.{v} R) (a : A) :
    localizationFunctorEquiv M A (algebraMap A ((localizationFunctor M).obj A) a) =
      algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) a :=
  (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid A M) _ _).commutes a

/-- The inverse of `localizationFunctorEquiv` commutes with `algebraMap` from `A`. -/
@[simp]
theorem localizationFunctorEquiv_symm_algebraMap (M : Submonoid R) (A : CommAlgCat.{v} R) (a : A) :
    (localizationFunctorEquiv M A).symm
        (algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) a) =
      algebraMap A ((localizationFunctor M).obj A) a :=
  (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid A M) _ _).symm.commutes a

private noncomputable def localizationFunctorAlgEquiv (M : Submonoid R)
    (A : CommAlgCat.{max u w} R) :
    ((localizationFunctor.{u, max u w} M).obj A) ≃ₐ[Localization M]
      (Localization M ⊗[R] A) :=
  (localizationFunctorEquiv M A).trans (Localization.tensorRightAlgEquiv M A).symm

private theorem localizationFunctorAlgEquiv_algebraMap (M : Submonoid R)
    (A : CommAlgCat.{max u w} R) (a : A) :
    localizationFunctorAlgEquiv M A
        (algebraMap A ((localizationFunctor.{u, max u w} M).obj A) a) =
      (1 : Localization M) ⊗ₜ[R] a := by
  dsimp [localizationFunctorAlgEquiv]
  rw [localizationFunctorEquiv_algebraMap, AlgEquiv.symm_apply_eq,
    Localization.tensorRightAlgEquiv_apply_one_tmul]

private noncomputable def localizationFunctorObjIso (M : Submonoid R)
    (A : CommAlgCat.{max u w} R) :
    (localizationFunctor.{u, max u w} M).obj A ≅
      (extendScalars.{u, u, max u w} R (Localization M)).obj A :=
  isoMk (localizationFunctorAlgEquiv M A)

private theorem localizationFunctorObjIso_hom_algebraMap (M : Submonoid R)
    (A : CommAlgCat.{max u w} R) (a : A) :
    (localizationFunctorObjIso M A).hom.hom
        (algebraMap A ((localizationFunctor.{u, max u w} M).obj A) a) =
      (1 : Localization M) ⊗ₜ[R] a :=
  localizationFunctorAlgEquiv_algebraMap M A a

/-- Algebra localization at `M` is naturally isomorphic to extension of scalars along
`R → Localization M`. -/
noncomputable def localizationFunctorIsoExtendScalars (M : Submonoid R) :
    localizationFunctor.{u, max u w} M ≅ extendScalars.{u, u, max u w} R (Localization M) :=
  NatIso.ofComponents (localizationFunctorObjIso M) fun {A B} f ↦ by
    apply hom_ext
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid A M)
    ext a
    simp only [hom_comp, AlgHom.coe_toRingHom, RingHom.coe_comp, AlgHom.coe_comp,
      Function.comp_apply, localizationFunctor_map_hom_algebraMap, hom_ofHom]
    rw [localizationFunctorObjIso_hom_algebraMap, localizationFunctorObjIso_hom_algebraMap,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

/-- The forward component of `localizationFunctorIsoExtendScalars` sends `algebraMap A _ a` to
`1 ⊗ₜ a`. -/
@[simp]
theorem localizationFunctorIsoExtendScalars_hom_app_algebraMap (M : Submonoid R)
    (A : CommAlgCat.{max u w} R) (a : A) :
    (localizationFunctorIsoExtendScalars M).hom.app A
        (algebraMap A ((localizationFunctor M).obj A) a) =
      (1 : Localization M) ⊗ₜ[R] a :=
  localizationFunctorAlgEquiv_algebraMap M A a

/-- The inverse component of `localizationFunctorIsoExtendScalars` sends `1 ⊗ₜ a` to
`algebraMap A _ a`. -/
@[simp]
theorem localizationFunctorIsoExtendScalars_inv_app_one_tmul (M : Submonoid R)
    (A : CommAlgCat.{max u w} R) (a : A) :
    (localizationFunctorIsoExtendScalars M).inv.app A ((1 : Localization M) ⊗ₜ[R] a) =
      algebraMap A ((localizationFunctor M).obj A) a :=
  (congrArg ((localizationFunctorIsoExtendScalars M).inv.app A)
    (localizationFunctorIsoExtendScalars_hom_app_algebraMap M A a).symm).trans
    (ConcreteCategory.congr_hom ((localizationFunctorIsoExtendScalars M).hom_inv_id_app A) _)

end BaseChange

section Away

variable {R : Type u} [CommRing R] {A : CommAlgCat.{v} R}

/-- The localization map `A ⟶ A[1/f]` in `CommAlgCat R`. -/
noncomputable def toAway (f : A) : A ⟶ of R (Localization.Away f) :=
  ofHom (IsScalarTower.toAlgHom R A (Localization.Away f))

/-- The underlying algebra map of `A ⟶ A[1/f]` is the scalar-tower algebra map. -/
@[simp]
lemma hom_toAway (f : A) :
    (toAway f).hom = IsScalarTower.toAlgHom R A (Localization.Away f) := (rfl)

/-- The localization map `A ⟶ A[1/f]` is `algebraMap A A[1/f]`. -/
lemma toAway_apply (f : A) (a : A) :
    (toAway f).hom a = algebraMap A (Localization.Away f) a := (rfl)

/-- Morphisms out of `A[1/f]` are determined by their composite with `A ⟶ A[1/f]`. -/
instance (f : A) : Epi (toAway f) :=
  ⟨fun _ _ h ↦ hom_ext <| AlgHom.toRingHom_injective <|
    IsLocalization.ringHom_ext (Submonoid.powers f) <| RingHom.ext fun a ↦ by
      simpa using DFunLike.congr_fun (congrArg Hom.hom h) a⟩

end Away

end CommAlgCat
