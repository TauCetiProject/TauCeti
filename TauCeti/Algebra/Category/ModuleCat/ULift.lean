/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Module.ULift
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Module.LocalizedModule.Map
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.RingTheory.Finiteness.Small

/-!
# Universe lifts of modules

Every module `M` over a ring `R` carries a scalar action of the universe-lifted ring `ULift.{u} R`
through `ULift.down : ULift.{u} R → R` (`ULift.module`). Restricting that `ULift.{u} R`-module
structure back to `R` along `ULift.up : R →+* ULift.{u} R` recovers `M` as an `R`-module
(`ModuleCat.restrictScalarsUliftIso`). Unlike `ModuleCat.restrictScalarsAlgebraMapIso`, this
identification needs no commutativity assumption on `R`.

When `R` is small in the universe `w`, the universe lift functor `ModuleCat.uliftFunctor` from
`ModuleCat.{w} R` to `ModuleCat.{max w w'} R` preserves and reflects projective and injective
modules (`ModuleCat.projective_ulift_iff`, `ModuleCat.injective_ulift_iff`),
and every finitely generated module in the larger universe is, up to isomorphism, the lift of one
in universe `w` (`ModuleCat.exists_uliftFunctor_obj_iso`). The lift also preserves limits of
diagrams in the larger universe when the ring and source modules are in the same universe, and it
preserves colimits indexed in the universe of its source, with no constraint on the universe of the
ring (`ModuleCat.uliftFunctor_preservesColimitsOfSize`), because the universe lift of additive
groups does and the forgetful functor to additive groups preserves and reflects colimits.
Lifting twice is naturally lifting once (`ModuleCat.uliftFunctorCompIso`).

Raising a localization of modules, and restricting scalars to `ULift R`, gives a localization of
`ULift R`-modules (`ModuleCat.isLocalizedModule_restrictScalars_uliftFunctor_map`).
-/

public section

noncomputable section

open CategoryTheory Limits

universe u v w w'

namespace ModuleCat

variable {R : Type v} [Ring R]

/-- Restricting the scalars of an `R`-module `M`, viewed as a `ULift.{u} R`-module via
`ULift.module`, along `ULift.up : R →+* ULift.{u} R` recovers `M` as an `R`-module. -/
def restrictScalarsUliftIso (M : Type w) [AddCommGroup M] [Module R M] :
    (restrictScalars.{w} ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).obj
      (of (ULift.{u} R) M) ≅ of R M :=
  LinearEquiv.toModuleIso
    { __ := AddEquiv.refl M
      map_smul' := fun _ _ ↦ rfl }

/-- Evaluating the forward map of `ModuleCat.restrictScalarsUliftIso` is the identity on `M`. -/
@[simp]
theorem restrictScalarsUliftIso_hom_apply (M : Type w) [AddCommGroup M] [Module R M] (m : M) :
    (restrictScalarsUliftIso.{u} (R := R) M).hom m = m :=
  (rfl)

/-- Evaluating the inverse map of `ModuleCat.restrictScalarsUliftIso` is the identity on `M`. -/
@[simp]
theorem restrictScalarsUliftIso_inv_apply (M : Type w) [AddCommGroup M] [Module R M] (m : M) :
    (restrictScalarsUliftIso.{u} (R := R) M).inv m = m :=
  (rfl)

/-- A module is projective exactly when its universe lift `ModuleCat.of R (ULift M)` is, when the
ring is small in the universe of the module. The lift is stated in the form `simp` puts
`(uliftFunctor R).obj M` in. -/
@[simp]
theorem projective_ulift_iff [Small.{w} R] (M : ModuleCat.{w} R) :
    Projective (ModuleCat.of R (ULift.{w'} M)) ↔ Projective M :=
  ⟨fun h ↦ (uliftFunctor.{w'} R).projective_of_map_projective h,
    fun h ↦ (uliftFunctor.{w'} R).projective_obj_of_projective h⟩

/-- A module is injective exactly when its universe lift `ModuleCat.of R (ULift M)` is, when the
ring is small in the universe of the module. The lift is stated in the form `simp` puts
`(uliftFunctor R).obj M` in. -/
@[simp]
theorem injective_ulift_iff [Small.{w} R] (M : ModuleCat.{w} R) :
    Injective (ModuleCat.of R (ULift.{w'} M)) ↔ Injective M :=
  ⟨fun h ↦ (uliftFunctor.{w'} R).injective_of_map_injective h,
    fun h ↦ (uliftFunctor.{w'} R).injective_obj_of_injective h⟩

/-- The universe lift of a morphism `f` sends `ULift.up x` to `ULift.up (f x)`. This is not a `simp`
lemma, since `simp` first unfolds `(uliftFunctor R).map f` by `ModuleCat.uliftFunctor_map`. -/
theorem uliftFunctor_map_up {M N : ModuleCat.{w} R} (f : M ⟶ N) (x : M) :
    (uliftFunctor.{w'} R).map f (ULift.up x) = ULift.up (f x) :=
  (rfl)

/-- When the ring is small in the universe `w`, a finitely generated module in a larger universe
is the universe lift of a finitely generated module in universe `w`. -/
theorem exists_uliftFunctor_obj_iso [Small.{w} R] (X : ModuleCat.{max w w'} R)
    [Module.Finite R X] :
    ∃ X₀ : ModuleCat.{w} R, Module.Finite R X₀ ∧ Nonempty ((uliftFunctor.{w'} R).obj X₀ ≅ X) := by
  have : Small.{w} X := Module.Finite.small R X
  exact ⟨of R (Shrink.{w} X), Module.Finite.equiv (Shrink.linearEquiv R X).symm,
    ⟨(ULift.moduleEquiv.trans (Shrink.linearEquiv R X)).toModuleIso⟩⟩

/-- For modules in the universe of the scalar ring, the universe lift preserves limits
indexed in the target universe. This applies to matching families on large sites. -/
noncomputable instance (priority := 100) uliftFunctor_preservesLimitsOfSize :
    PreservesLimitsOfSize.{w', max v w} (uliftFunctor.{w, v} R) where
  preservesLimitsOfShape := by
    intro J _
    have : PreservesLimitsOfShape J (uliftFunctor.{w, v} R ⋙ forget _) :=
      preservesLimitsOfShape_of_natIso (uliftFunctorForgetIso.{w} R).symm
    have : ReflectsLimitsOfShape J (forget (ModuleCat.{max v w} R)) :=
      ⟨by intro K; exact reflectsLimit_of_reflectsIsomorphisms K _⟩
    exact preservesLimitsOfShape_of_reflects_of_preserves (uliftFunctor.{w, v} R) (forget _)

/-- The universe lift of modules preserves colimits indexed in the universe of its source, with no
constraint on the universe of the ring. -/
instance uliftFunctor_preservesColimitsOfSize :
    PreservesColimitsOfSize.{w', w'} (uliftFunctor.{w, w'} R) where
  preservesColimitsOfShape {J} _ := by
    -- Both composites send `M` to the additive group `ULift M`, by definition.
    let e : forget₂ (ModuleCat.{w'} R) AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{w, w'} ≅
        uliftFunctor.{w, w'} R ⋙ forget₂ _ AddCommGrpCat := Iso.refl _
    have : PreservesColimitsOfShape J (uliftFunctor.{w, w'} R ⋙ forget₂ _ AddCommGrpCat) :=
      preservesColimitsOfShape_of_natIso e
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat)

/-- Lifting the universe of a module twice is lifting it once, naturally in the module. -/
def uliftFunctorCompIso :
    uliftFunctor.{w, u} R ⋙ uliftFunctor.{w', max u w} R ≅ uliftFunctor.{max w w', u} R :=
  NatIso.ofComponents (fun _ ↦ LinearEquiv.toModuleIso
    ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans ULift.moduleEquiv.symm)) (by
    intro X Y g
    ext x
    -- Both composites lower `x` through the two lifts, apply `g`, and lift once.
    rfl)

/-- The forward map of `ModuleCat.uliftFunctorCompIso` lowers both lifts and lifts once. -/
@[simp]
theorem uliftFunctorCompIso_hom_app_apply (X : ModuleCat.{u} R)
    (x : (uliftFunctor.{w', max u w} R).obj ((uliftFunctor.{w, u} R).obj X)) :
    dsimp% (uliftFunctorCompIso (R := R)).hom.app X x = ULift.up x.down.down :=
  (rfl)

/-- The inverse map of `ModuleCat.uliftFunctorCompIso` lowers the lift and lifts twice. -/
@[simp]
theorem uliftFunctorCompIso_inv_app_apply (X : ModuleCat.{u} R)
    (x : (uliftFunctor.{max w w', u} R).obj X) :
    dsimp% (uliftFunctorCompIso.{u, v, w, w'} (R := R)).inv.app X x =
      ULift.up (ULift.up x.down) :=
  (rfl)

/-- Raising the universe of a localization of `R`-modules at `S`, and restricting scalars to
`ULift R`, gives a localization at the image of `S` in `ULift R`. -/
lemma isLocalizedModule_restrictScalars_uliftFunctor_map {R : Type v} [CommRing R]
    (S : Submonoid R) {X Y : ModuleCat.{w} R} (g : X ⟶ Y) (h : IsLocalizedModule S g.hom) :
    IsLocalizedModule (S.map (ULift.ringEquiv.{v, u} (R := R)).symm)
      ((restrictScalars (ULift.ringEquiv.{v, u} (R := R)).toRingHom).map
        ((uliftFunctor.{w'} R).map g)).hom := by
  -- `ULift.up` is semilinear along `ULift.up : R → ULift R`, and the raised map is `g` conjugated
  -- by `ULift.up`, by definition of `restrictScalars` and `uliftFunctor`.
  let σ : R →+* ULift.{u} R := (ULift.ringEquiv.{v, u} (R := R)).symm.toRingHom
  let eX : X →ₛₗ[σ] (restrictScalars (ULift.ringEquiv.{v, u} (R := R)).toRingHom).obj
      ((uliftFunctor.{w'} R).obj X) := ⟨⟨ULift.up, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let eY : Y →ₛₗ[σ] (restrictScalars (ULift.ringEquiv.{v, u} (R := R)).toRingHom).obj
      ((uliftFunctor.{w'} R).obj Y) := ⟨⟨ULift.up, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  exact (IsLocalizedModule.iff_of_bijective_semilinearMap S g.hom _ eX eY ULift.up_bijective
    ULift.up_bijective fun _ ↦ rfl).1 h

end ModuleCat

end
