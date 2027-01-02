/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Module.LocalizedModule.Basic

/-!
# Extension of scalars of a localization of the base ring

Let `f : A → B` be a homomorphism of commutative rings, `S` a multiplicative subset of `A` and `T`
its image in `B`. Extension of scalars along `f` sends the `A`-module `S⁻¹A` to the `B`-module
`T⁻¹B` (`ModuleCat.extendScalarsObjLocalizationIso`), by `b ⊗ a / s ↦ f a * b / f s`
(`ModuleCat.extendScalarsObjLocalizationIso_hom_tmul_mk'`), with inverse `b / f s ↦ b ⊗ 1 / s`
(`ModuleCat.extendScalarsObjLocalizationIso_inv_mk'`).

If `B` itself is a localization of `A` at a multiplicative subset `U`, then the unit
`M ⟶ B ⊗_A M` of extension and restriction of scalars along `A → B` is a localization of `M` at
`U` (`ModuleCat.isLocalizedModule_extendRestrictScalarsAdj_unit_app`), so it is an isomorphism
exactly for the `A`-modules `M` on which every element of `U` acts bijectively
(`ModuleCat.isIso_extendRestrictScalarsAdj_unit_app_iff`). For the fullness of restriction of
scalars along `A → B`, see `TauCeti.Algebra.Category.ModuleCat.RestrictScalars.Epi`.
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

universe u v w

namespace ModuleCat

variable {A : Type u} {B : Type (max u v)} [CommRing A] [CommRing B] (f : A →+* B) {S : Submonoid A}
  {T : Submonoid B} (h : S.map f = T)

/-- Extension of scalars along `f : A → B` sends `S⁻¹A` to `T⁻¹B`, where `T` is the image of
`S`. -/
def extendScalarsObjLocalizationIso :
    (extendScalars f).obj (.of A (Localization S)) ≅ .of B (Localization T) :=
  letI := f.toAlgebra
  haveI : IsLocalization T (B ⊗[A] Localization S) :=
    h ▸ IsLocalization.tensor (Localization S) S
  extendScalarsAlgebraMapIso (R := A) (S := B) (.of A (Localization S)) ≪≫
    (IsLocalization.algEquiv T (B ⊗[A] Localization S) (Localization T)).toLinearEquiv.toModuleIso

/-- `extendScalarsObjLocalizationIso` sends `b ⊗ a / s` to `f a * b / f s`. -/
@[simp]
theorem extendScalarsObjLocalizationIso_hom_tmul_mk' (b : B) (a : A) (s : S) :
    (extendScalarsObjLocalizationIso f h).hom
        (b ⊗ₜ[A, f] (IsLocalization.mk' (Localization S) a s : of A (Localization S))) =
      IsLocalization.mk' (Localization T) (f a * b)
        ⟨f s, h ▸ Submonoid.mem_map_of_mem f s.property⟩ := by
  subst h
  let := f.toAlgebra
  have : IsLocalization (S.map f) (B ⊗[A] Localization S) :=
    IsLocalization.tensor (Localization S) S
  -- `IsLocalization.tmul_mk'` is stated for `Algebra.algebraMapSubmonoid B S` and `algebraMap A B`,
  -- which for the algebra structure `f.toAlgebra` are `S.map f` and `f` by definition.
  have hmk : b ⊗ₜ[A] IsLocalization.mk' (Localization S) a s =
      IsLocalization.mk' (B ⊗[A] Localization S) (f a * b)
        (⟨f s, Submonoid.mem_map_of_mem f s.property⟩ : S.map f) :=
    IsLocalization.tmul_mk' (Localization S) S b a s
  rw [extendScalarsObjLocalizationIso, Iso.trans_hom]
  -- The two lemmas below are applied as terms, not by `rw`: the pure tensor `b ⊗ₜ[A, f] _` is
  -- formed over `(restrictScalars f).obj (of B B)`, whose carrier is `B` only by definition.
  refine (comp_apply _ _ _).trans <|
    (congrArg _ (extendScalarsAlgebraMapIso_hom_tmul _ b _)).trans ?_
  rw [hmk, LinearEquiv.toModuleIso_hom, ofHom_apply, LinearEquiv.coe_toLinearMap,
    AlgEquiv.toLinearEquiv_apply, IsLocalization.algEquiv_mk']

/-- The inverse of `extendScalarsObjLocalizationIso` sends `b / f s` to `b ⊗ 1 / s`. -/
@[simp]
theorem extendScalarsObjLocalizationIso_inv_mk' (b : B) (s : S) :
    (extendScalarsObjLocalizationIso f h).inv
        (IsLocalization.mk' (Localization T) b ⟨f s, h ▸ Submonoid.mem_map_of_mem f s.property⟩) =
      b ⊗ₜ[A, f] (IsLocalization.mk' (Localization S) 1 s : of A (Localization S)) := by
  have hb := extendScalarsObjLocalizationIso_hom_tmul_mk' f h b 1 s
  rw [map_one, one_mul] at hb
  exact (congrArg (extendScalarsObjLocalizationIso f h).inv hb.symm).trans (inv_hom_apply _ _)

section IsLocalization

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] (U : Submonoid A)
  [IsLocalization U B]

/-- For a localization `B` of `A` at `U`, the unit `M ⟶ B ⊗_A M` of extension and restriction of
scalars is a localization of `M` at `U`. -/
theorem isLocalizedModule_extendRestrictScalarsAdj_unit_app (M : ModuleCat.{max w v} A) :
    IsLocalizedModule U ((extendRestrictScalarsAdj (algebraMap A B)).unit.app M).hom := by
  -- `extendScalars` uses the `A`-module structure on `B` induced by the ring homomorphism, so work
  -- with the corresponding algebra structure, which is equal to the given one.
  have hB : @IsLocalization A _ U B _ (algebraMap A B).toAlgebra := by
    rwa [show (algebraMap A B).toAlgebra = ‹Algebra A B› from Algebra.algebra_ext _ _ fun _ ↦ rfl]
  generalize algebraMap A B = f at hB ⊢
  let : Algebra A B := f.toAlgebra
  have hunit : ((extendRestrictScalarsAdj f).unit.app M).hom = TensorProduct.mk A B M 1 :=
    LinearMap.ext (extendRestrictScalarsAdj_unit_app_apply f M)
  rw [hunit]
  exact (isLocalizedModule_iff_isBaseChange U B (TensorProduct.mk A B M 1)).2
    (TensorProduct.isBaseChange A M B)

/-- For a localization `B` of `A` at `U`, the unit `M ⟶ B ⊗_A M` is an isomorphism exactly when
every element of `U` acts bijectively on `M`. -/
theorem isIso_extendRestrictScalarsAdj_unit_app_iff (M : ModuleCat.{max w v} A) :
    IsIso ((extendRestrictScalarsAdj (algebraMap A B)).unit.app M) ↔
      ∀ s ∈ U, Function.Bijective fun m : M ↦ s • m := by
  have := isLocalizedModule_extendRestrictScalarsAdj_unit_app.{u, v, w} (B := B) U M
  have h := IsLocalizedModule.bijective_iff_forall_isUnit U
    ((extendRestrictScalarsAdj (algebraMap A B)).unit.app M).hom
  simp only [Module.End.isUnit_iff, Subtype.forall] at h
  rw [ConcreteCategory.isIso_iff_bijective, h]
  exact forall₂_congr fun s _ ↦
    iff_of_eq (congrArg Function.Bijective (funext (Module.algebraMap_end_apply A A M s)))

end IsLocalization

end ModuleCat
