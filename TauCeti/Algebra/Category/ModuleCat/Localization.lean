/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Localization
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Module localization and extension of scalars

For a commutative ring `R` and a submonoid `T` of `R`, Mathlib's
`ModuleCat.localizedModuleFunctor T` sends an `R`-module `M` to the shrunk localized module
`Shrink (LocalizedModule T M)`. When `M` lives in a universe `max u v` at least that of `R`,
unshrinking identifies `M.localizedModule T` with `LocalizedModule T M`
(`ModuleCat.localizedModuleIso`), naturally in `M` (`ModuleCat.localizedModuleIso_naturality`),
and composing with `ModuleCat.extendScalarsLocalizationIso` gives a natural isomorphism
`ModuleCat.localizedModuleFunctor T ≅ ModuleCat.extendScalars (algebraMap R (Localization T))`
(`ModuleCat.localizedModuleFunctorIsoExtendScalars`). In particular, extension of scalars to a
localization preserves finite limits.

The target of a localization of a zero module is zero (`ModuleCat.isZero_of_isLocalizedModule`).

For localization away from a single element `f`, `toLocalizedModuleZPow f n` sends `x` to
`fⁿ • (x/1)` for any integer `n`. Its image in `M[1/f]` is used to describe the terms of
a décalage complex. This image is isomorphic to `M` when multiplication by `f` is injective.
-/

public section

universe u v

namespace ModuleCat

open CategoryTheory Limits
open scoped TensorProduct ChangeOfRings

variable {R : Type u} [CommRing R]

/-- The localized module is zero exactly when its underlying localization is subsingleton. -/
@[simp]
theorem isZero_localizedModule_iff [Small.{v} R] (M : ModuleCat.{v} R) (T : Submonoid R) :
    IsZero (M.localizedModule T) ↔ Subsingleton (LocalizedModule T M) :=
  isZero_iff_subsingleton.trans
    (IsLocalizedModule.iso T (M.localizedModuleMkLinearMap T)).toEquiv.subsingleton_congr.symm

/-- The target of a localization of a zero module is zero. -/
theorem isZero_of_isLocalizedModule (T : Submonoid R) {M N : ModuleCat.{v} R} (f : M ⟶ N)
    [IsLocalizedModule T f.hom] (hM : IsZero M) : IsZero N := by
  have := isZero_iff_subsingleton.1 hM
  exact isZero_iff_subsingleton.2 (IsLocalizedModule.subsingleton_of_subsingleton T f.hom)

/-- Localization inverts multiplication by any denominator. -/
theorem isIso_localizedModuleMap_smul_id [Small.{v} R] (M : ModuleCat.{v} R)
    {T : Submonoid R} {a : R} (ha : a ∈ T) :
    IsIso (localizedModuleMap T (a • 𝟙 M)) := by
  let f := M.localizedModuleMkLinearMap T
  rw [ConcreteCategory.isIso_iff_bijective]
  have e : ⇑(localizedModuleMap T (a • 𝟙 M)) = ⇑(algebraMap R (Module.End R
      (M.localizedModule T)) a) := by
    funext x
    simp [localizedModuleMap_hom_apply, IsLocalizedModule.map_id, Module.algebraMap_end_apply]
  rw [e]
  exact (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f (⟨a, ha⟩ : T))

/-- For `M : ModuleCat.{max u v} R`, unshrinking identifies `M.localizedModule T` with
`LocalizedModule T M` as `Localization T`-modules. -/
noncomputable def localizedModuleIso (M : ModuleCat.{max u v} R) (T : Submonoid R) :
    M.localizedModule T ≅ of (Localization T) (LocalizedModule T M) :=
  (Shrink.linearEquiv.{max u v} (Localization T) (LocalizedModule T M)).toModuleIso

/-- `localizedModuleIso` sends `M.localizedModuleMkLinearMap T m` to `LocalizedModule.mk m 1`. -/
@[simp]
theorem localizedModuleIso_hom_mkLinearMap (M : ModuleCat.{max u v} R) (T : Submonoid R) (m : M) :
    (M.localizedModuleIso T).hom (M.localizedModuleMkLinearMap T m) = LocalizedModule.mk m 1 :=
  -- `localizedModuleIso` unshrinks via `(equivShrink _).symm`, while `localizedModuleMkLinearMap`
  -- shrinks `LocalizedModule.mk m 1` via `equivShrink _`.
  (equivShrink (LocalizedModule T M)).symm_apply_apply (LocalizedModule.mk m 1)

/-- The inverse of `localizedModuleIso` sends `m / t` to
`(1 / t) • localizedModuleMkLinearMap m`. -/
@[simp]
theorem localizedModuleIso_inv_mk (M : ModuleCat.{max u v} R) (T : Submonoid R) (m : M) (t : T) :
    (M.localizedModuleIso T).inv (LocalizedModule.mk m t) =
      Localization.mk 1 t • M.localizedModuleMkLinearMap T m := by
  apply (ConcreteCategory.bijective_of_isIso (M.localizedModuleIso T).hom).1
  have h : Localization.mk 1 t • (LocalizedModule.mk m 1 : LocalizedModule T M) =
      LocalizedModule.mk m t := by
    simpa using LocalizedModule.mk_smul_mk (R := R) (S := T) 1 m t 1
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply, map_smul,
    localizedModuleIso_hom_mkLinearMap, h]

/-- Naturality of `ModuleCat.localizedModuleIso`: `(localizedModuleFunctor T).map f` corresponds
to `LocalizedModule.map T f.hom`. -/
@[reassoc]
theorem localizedModuleIso_naturality {T : Submonoid R} {M₁ M₂ : ModuleCat.{max u v} R}
    (f : M₁ ⟶ M₂) :
    (localizedModuleFunctor.{max u v} T).map f ≫ (M₂.localizedModuleIso T).hom =
      (M₁.localizedModuleIso T).hom ≫ ofHom (LocalizedModule.map T f.hom) := by
  have h : localizedModuleMap T f ≫ (M₂.localizedModuleIso T).hom =
      (M₁.localizedModuleIso T).hom ≫ ofHom (LocalizedModule.map T f.hom) := by
    apply hom_ext
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.linearMap_ext T (M₁.localizedModuleMkLinearMap T)
      (LocalizedModule.mkLinearMap T M₂)
    ext m
    simp only [LinearMap.coe_restrictScalars, LinearMap.comp_apply, hom_comp,
      ConcreteCategory.hom_ofHom]
    rw [localizedModuleMap_hom_apply, IsLocalizedModule.map_apply T
        (M₁.localizedModuleMkLinearMap T) (M₂.localizedModuleMkLinearMap T) f.hom m,
      localizedModuleIso_hom_mkLinearMap, localizedModuleIso_hom_mkLinearMap,
      LocalizedModule.map_mk]
  rw [localizedModuleFunctor_map]
  exact h

/-- Naturality of `M.localizedModuleIso T ≪≫ (M.extendScalarsLocalizationIso T).symm`. -/
private theorem localizedModuleMap_comp_extendScalarsLocalizationIso
    (T : Submonoid R) {M N : ModuleCat.{max u v} R} (f : M ⟶ N) :
    localizedModuleMap T f ≫
        (N.localizedModuleIso T).hom ≫ (N.extendScalarsLocalizationIso T).inv =
      ((M.localizedModuleIso T).hom ≫ (M.extendScalarsLocalizationIso T).inv) ≫
        (extendScalars (algebraMap R (Localization T))).map f := by
  have hnat : localizedModuleMap T f ≫ (N.localizedModuleIso T).hom =
      (M.localizedModuleIso T).hom ≫ ofHom (LocalizedModule.map T f.hom) := by
    have h := localizedModuleIso_naturality (T := T) f
    rw [localizedModuleFunctor_map] at h
    exact h
  have hmid : ofHom (LocalizedModule.map T f.hom) ≫ (N.extendScalarsLocalizationIso T).inv =
      (M.extendScalarsLocalizationIso T).inv ≫
        (extendScalars (algebraMap R (Localization T))).map f := by
    rw [← cancel_mono (N.extendScalarsLocalizationIso T).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply hom_ext
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.linearMap_ext T (LocalizedModule.mkLinearMap T M)
      (LocalizedModule.mkLinearMap T N)
    ext m
    simp only [LinearMap.coe_restrictScalars, LinearMap.comp_apply,
      LocalizedModule.mkLinearMap_apply, ConcreteCategory.hom_ofHom, LocalizedModule.map_mk,
      hom_comp]
    rw [extendScalarsLocalizationIso_inv_mk_one]
    -- `ExtendScalars.map_tmul` and `extendScalarsLocalizationIso_hom_one_tmul` act on the
    -- `Module.compHom` tensor product presentation of `extendScalars`.
    erw [ExtendScalars.map_tmul, extendScalarsLocalizationIso_hom_one_tmul]
  rw [← Category.assoc, hnat, Category.assoc, hmid, Category.assoc]

/-- Module localization at `T` is naturally isomorphic to extension of scalars along
`R → Localization T`. -/
noncomputable def localizedModuleFunctorIsoExtendScalars (T : Submonoid R) :
    localizedModuleFunctor.{max u v} T ≅
      extendScalars.{u, u, max u v} (algebraMap R (Localization T)) :=
  NatIso.ofComponents
    (fun M ↦
      (M.localizedModuleIso T : (localizedModuleFunctor.{max u v} T).obj M ≅ _) ≪≫
        (M.extendScalarsLocalizationIso T).symm)
    (fun f ↦ localizedModuleMap_comp_extendScalarsLocalizationIso T f)

/-- Forward component of `localizedModuleFunctorIsoExtendScalars`. -/
@[simp]
theorem localizedModuleFunctorIsoExtendScalars_hom_app (T : Submonoid R)
    (M : ModuleCat.{max u v} R) :
    (localizedModuleFunctorIsoExtendScalars T).hom.app M =
      (M.localizedModuleIso T).hom ≫ (M.extendScalarsLocalizationIso T).inv :=
  (rfl)

/-- Inverse component of `localizedModuleFunctorIsoExtendScalars`. -/
@[simp]
theorem localizedModuleFunctorIsoExtendScalars_inv_app (T : Submonoid R)
    (M : ModuleCat.{max u v} R) :
    (localizedModuleFunctorIsoExtendScalars T).inv.app M =
      (M.extendScalarsLocalizationIso T).hom ≫ (M.localizedModuleIso T).inv :=
  (rfl)

/-- Extension of scalars to a localization preserves finite limits, since localization is flat. -/
instance preservesFiniteLimits_extendScalars_localization (T : Submonoid R) :
    PreservesFiniteLimits (extendScalars.{u, u, max u v} (algebraMap R (Localization T))) :=
  preservesFiniteLimits_of_natIso (localizedModuleFunctorIsoExtendScalars.{u, v} T)

end ModuleCat

namespace TauCeti

open CategoryTheory ModuleCat

variable {R : Type u} [CommRing R] [Small.{v} R] (f : R)

local notation "fUnit" =>
  IsUnit.unit (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f)

private noncomputable def toLocalizedModuleZPowApp (n : ℤ) (M : ModuleCat.{v} R) :
    M ⟶ (restrictScalars (algebraMap R (Localization.Away f))).obj
      (M.localizedModule (.powers f)) :=
  let scaled := (Algebra.lsmul R R (M.localizedModule (.powers f))
    (↑(fUnit ^ n) : Localization.Away f)).comp (M.localizedModuleMkLinearMap (.powers f))
  -- Convert the `R`-action on the shrunk localization to the restriction-of-scalars action.
  semilinearMapAddEquiv _ M (M.localizedModule (.powers f))
    { toFun := scaled
      map_add' := scaled.map_add
      map_smul' := fun r x ↦ by rw [scaled.map_smul, IsScalarTower.algebraMap_smul] }

private lemma toLocalizedModuleZPowApp_apply (n : ℤ) (M : ModuleCat.{v} R) (x : M) :
    toLocalizedModuleZPowApp f n M x = (fUnit ^ n) • M.localizedModuleMkLinearMap (.powers f) x :=
  rfl

/-- The natural map `M → M[1/f]` sending `x` to `fⁿ • (x/1)`. The exponent may be negative. -/
noncomputable def toLocalizedModuleZPow (n : ℤ) : 𝟭 (ModuleCat.{v} R) ⟶
    localizedModuleFunctor (.powers f) ⋙ restrictScalars (algebraMap R (Localization.Away f)) where
  app := toLocalizedModuleZPowApp f n
  naturality {M N} g := by
    have h (x : M) : (g ≫ toLocalizedModuleZPowApp f n N) x =
        (toLocalizedModuleZPowApp f n M ≫
          (restrictScalars (algebraMap R (Localization.Away f))).map
            (localizedModuleMap (.powers f) g)) x := by
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, toLocalizedModuleZPowApp_apply,
        restrictScalars.map_apply, toLocalizedModuleZPowApp_apply,
        Units.smul_def, Units.smul_def, map_smul]
      exact congrArg _ (IsLocalizedModule.map_apply (.powers f) (M.localizedModuleMkLinearMap _)
        (N.localizedModuleMkLinearMap _) g.hom x).symm
    rw [Functor.id_map, Functor.comp_map, localizedModuleFunctor_map]
    exact ModuleCat.hom_ext (LinearMap.ext h)

/-- Evaluation of the scaled localization map. -/
@[simp]
lemma toLocalizedModuleZPow_app_apply (M : ModuleCat.{v} R) (n : ℤ) (x : M) :
    dsimp% only [Functor.id_obj, Functor.comp_obj] (toLocalizedModuleZPow f n).app M x =
      (fUnit ^ n) • M.localizedModuleMkLinearMap (.powers f) x :=
  toLocalizedModuleZPowApp_apply f n M x

/-- Raising the exponent by one is equivalent to multiplying the input by `f`. -/
lemma toLocalizedModuleZPow_succ_apply (M : ModuleCat.{v} R) (n : ℤ) (x : M) :
    (toLocalizedModuleZPow f (n + 1)).app M x = (toLocalizedModuleZPow f n).app M (f • x) := by
  simp only [Functor.id_obj, Functor.comp_obj, toLocalizedModuleZPow_app_apply]
  rw [zpow_add_one, mul_smul,
    Units.smul_def fUnit, IsUnit.unit_spec, IsScalarTower.algebraMap_smul, map_smul]

/-- Scaling by any integer power of `f` embeds an `f`-torsion-free module in its localization. -/
lemma toLocalizedModuleZPow_injective {M : ModuleCat.{v} R} (h : IsSMulRegular M f) (n : ℤ) :
    Function.Injective ((toLocalizedModuleZPow f n).app M) := by
  have hι := (IsLocalizedModule.injective_iff_isRegular (.powers f)
    (M.localizedModuleMkLinearMap (.powers f))).2 (fun ⟨_, k, hk⟩ ↦ hk ▸ h.pow k)
  intro x y hxy
  simp only [Functor.id_obj, Functor.comp_obj, toLocalizedModuleZPow_app_apply] at hxy
  exact hι (MulAction.injective (fUnit ^ n) hxy)

end TauCeti
