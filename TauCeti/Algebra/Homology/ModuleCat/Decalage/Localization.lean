/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Localization
public import TauCeti.Algebra.Homology.HomologicalComplex.OfSubobjects
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic

import Mathlib.Algebra.Category.ModuleCat.Subobject

/-!
# Décalage inside the localized complex

Inside the termwise localization `C[1/f]` of a cochain complex of modules, the classical
décalage `η_f C` consists in degree `n` of the elements of `fⁿ Cⁿ` whose differential is in
`fⁿ⁺¹ Cⁿ⁺¹`. Here both submodules are images in the localization, so the construction works
in negative degrees and the differential is the restriction of the localized differential.

When multiplication by `f` is injective on the terms of `C`,
`CochainComplex.principalDecalageIsoLocalizedDecalage` identifies the normalized décalage
with this subcomplex. It sends `x` in degree `n` to `fⁿ • (x/1)`.

## References

* B. Bhatt, J. Lurie, A. Mathew, *Revisiting the de Rham–Witt complex*, Construction 2.1.3.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Definition 6.2.
-/

public section

open CategoryTheory ModuleCat TauCeti

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] [Small.{v} R]
variable (C : CochainComplex (ModuleCat.{v} R) ℤ) (f : R)

local notation "locChains" => Functor.mapHomologicalComplex
  (localizedModuleFunctor (Submonoid.powers f) ⋙
    restrictScalars (algebraMap R (Localization.Away f)))
  (ComplexShape.up ℤ)
local notation "locC" => Functor.obj (locChains) C

/-- The degree-`n` term of the classical décalage inside `C[1/f]`. -/
noncomputable def localizedDecalageSubmodule (n : ℤ) : Submodule R ((locC).X n) :=
  LinearMap.range ((toLocalizedModuleZPow f n).app (C.X n)).hom ⊓
    (LinearMap.range ((toLocalizedModuleZPow f (n + 1)).app (C.X (n + 1))).hom).comap
      ((locC).d n (n + 1)).hom

/-- A localized décalage term is the intersection of the scaled range and the differential
preimage of the next scaled range. -/
lemma localizedDecalageSubmodule_def (n : ℤ) :
    C.localizedDecalageSubmodule f n =
      LinearMap.range ((toLocalizedModuleZPow f n).app (C.X n)).hom ⊓
        (LinearMap.range ((toLocalizedModuleZPow f (n + 1)).app (C.X (n + 1))).hom).comap
          ((locC).d n (n + 1)).hom :=
  (rfl)

/-- Membership in `η_f Cⁿ` amounts to lifting the element and its differential to
`Cⁿ` and `Cⁿ⁺¹` with respective factors `fⁿ` and `fⁿ⁺¹`. -/
@[simp]
lemma mem_localizedDecalageSubmodule_iff {n : ℤ} {z : (locC).X n} :
    z ∈ C.localizedDecalageSubmodule f n ↔
      (∃ x, (toLocalizedModuleZPow f n).app (C.X n) x = z) ∧
      ∃ y, (toLocalizedModuleZPow f (n + 1)).app (C.X (n + 1)) y = (locC).d n (n + 1) z :=
  Iff.rfl

/-- The localized differential preserves the décalage submodules. -/
lemma d_mem_localizedDecalageSubmodule {i j : ℤ} {z : (locC).X i}
    (hz : z ∈ C.localizedDecalageSubmodule f i) :
    (locC).d i j z ∈ C.localizedDecalageSubmodule f j := by
  by_cases hij : i + 1 = j
  · subst j
    refine (C.mem_localizedDecalageSubmodule_iff f).2
      ⟨((C.mem_localizedDecalageSubmodule_iff f).1 hz).2, 0, ?_⟩
    rw [map_zero, (locC).d_comp_d_apply]
  · rw [(locC).shape i j hij]
    exact Submodule.zero_mem _

/-- The categorical subobject represented by the degreewise localized décalage submodule. -/
noncomputable def localizedDecalageSubobject (i : ℤ) : Subobject ((locC).X i) :=
  (ModuleCat.subobjectModule ((locC).X i)).symm (C.localizedDecalageSubmodule f i)

private noncomputable def localizedDecalageSubobjectIso (i : ℤ) :
    (C.localizedDecalageSubobject f i : ModuleCat R) ≅
      ModuleCat.of R (C.localizedDecalageSubmodule f i) :=
  -- The inverse of `ModuleCat.subobjectModule` sends a submodule to its subtype inclusion.
  Subobject.underlyingIso (ModuleCat.ofHom (Y := (locC).X i)
    (C.localizedDecalageSubmodule f i).subtype)

private lemma localizedDecalageSubobjectIso_hom_subtype (i : ℤ) :
    (localizedDecalageSubobjectIso C f i).hom ≫
      ModuleCat.ofHom (Y := (locC).X i) (C.localizedDecalageSubmodule f i).subtype =
        (C.localizedDecalageSubobject f i).arrow :=
  Subobject.underlyingIso_hom_comp_eq_mk _

private lemma factors_localizedDecalageSubobject {M : ModuleCat.{v} R} (i : ℤ)
    (g : M ⟶ (locC).X i) (hg : ∀ x, g x ∈ C.localizedDecalageSubmodule f i) :
    (C.localizedDecalageSubobject f i).Factors g := by
  -- Use the subtype representative of the subobject given by `ModuleCat.subobjectModule`.
  apply (Subobject.mk_factors_iff
    (ModuleCat.ofHom (Y := (locC).X i) (C.localizedDecalageSubmodule f i).subtype) g).2
  refine ⟨ModuleCat.ofHom (g.hom.codRestrict _ hg), ?_⟩
  rw [MonoOver.mk_arrow]
  exact congrArg (ModuleCat.ofHom (Y := (locC).X i))
    (LinearMap.subtype_comp_codRestrict g.hom _ hg)

/-- The localized differentials factor through the next décalage subobject. -/
lemma localizedDecalageSubobject_factors_d (i j : ℤ) :
    (C.localizedDecalageSubobject f j).Factors
      ((C.localizedDecalageSubobject f i).arrow ≫ (locC).d i j) := by
  apply C.factors_localizedDecalageSubobject f
  intro x
  rw [ModuleCat.comp_apply]
  apply C.d_mem_localizedDecalageSubmodule f
  rw [← localizedDecalageSubobjectIso_hom_subtype, ModuleCat.comp_apply]
  exact ((localizedDecalageSubobjectIso C f i).hom x).property

/-- The classical décalage `η_f C ⊆ C[1/f]`, with the ambient differential. -/
noncomputable abbrev localizedDecalage : CochainComplex (ModuleCat.{v} R) ℤ :=
  (locC).ofSubobjects (C.localizedDecalageSubobject f)
    (fun i j _ ↦ C.localizedDecalageSubobject_factors_d f i j)

/-- The degreewise coordinates of the classical décalage as a submodule of the localized term. -/
noncomputable def localizedDecalageXIso (i : ℤ) :
    (C.localizedDecalage f).X i ≅ ModuleCat.of R (C.localizedDecalageSubmodule f i) :=
  (locC).ofSubobjectsXIso _ _ i ≪≫ localizedDecalageSubobjectIso C f i

/-- The inclusion of the classical décalage in the termwise localization of `C`. -/
noncomputable def localizedDecalageι : C.localizedDecalage f ⟶ locC :=
  (locC).ofSubobjectsι (C.localizedDecalageSubobject f)
    (fun i j _ ↦ C.localizedDecalageSubobject_factors_d f i j)

/-- The inclusion sends each term to its underlying value in the localized module. -/
@[simp]
lemma localizedDecalageι_f_apply (i : ℤ) (x : (C.localizedDecalage f).X i) :
    dsimp% only [Functor.mapHomologicalComplex_obj_X, Functor.comp_obj]
      (C.localizedDecalageι f).f i x = ((C.localizedDecalageXIso f i).hom x).val := by
  have h : (C.localizedDecalageXIso f i).hom ≫
      ModuleCat.ofHom (Y := (locC).X i) (C.localizedDecalageSubmodule f i).subtype =
        (C.localizedDecalageι f).f i := by
    rw [localizedDecalageXIso, Iso.trans_hom, Category.assoc,
      localizedDecalageSubobjectIso_hom_subtype]
    exact (locC).ofSubobjectsXIso_hom_arrow _ _ i
  rw [← h, ModuleCat.comp_apply, ModuleCat.ofHom_apply, Submodule.subtype_apply]

-- Keep the coordinate simplifications indexed by the applied maps, without indexing the
-- dependent types of the linear maps used by the coercions.
/-- In submodule coordinates, the décalage differential is the ambient localized differential. -/
@[simp]
lemma localizedDecalage_d_apply (i j : ℤ) (x : (C.localizedDecalage f).X i) :
    (DFunLike.coe (F := no_index _) (C.localizedDecalageXIso f j).hom.hom
      ((C.localizedDecalage f).d i j x)).val =
      (locC).d i j ((C.localizedDecalageXIso f i).hom x).val := by
  have h := ((C.localizedDecalageι f).comm_apply i j x).symm
  rw [localizedDecalageι_f_apply, localizedDecalageι_f_apply] at h
  exact h

instance : Mono (C.localizedDecalageι f) :=
  inferInstanceAs (Mono ((locC).ofSubobjectsι (C.localizedDecalageSubobject f)
    (fun i j _ ↦ C.localizedDecalageSubobject_factors_d f i j)))

/-- A cochain map into the localization whose image lies in the décalage lifts to it. -/
noncomputable def localizedDecalageLift {K : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ locC) (hφ : ∀ n x, φ.f n x ∈ C.localizedDecalageSubmodule f n) :
    K ⟶ C.localizedDecalage f :=
  HomologicalComplex.ofSubobjectsLift (fun i j _ ↦ C.localizedDecalageSubobject_factors_d f i j) φ
    (fun n ↦ C.factors_localizedDecalageSubobject f n (φ.f n) (hφ n))

/-- Composing the lift with the inclusion recovers the original cochain map. -/
@[reassoc (attr := simp)]
lemma localizedDecalageLift_ι {K : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ locC) (hφ : ∀ n x, φ.f n x ∈ C.localizedDecalageSubmodule f n) :
    C.localizedDecalageLift f φ hφ ≫ C.localizedDecalageι f = φ :=
  HomologicalComplex.ofSubobjectsLift_ofSubobjectsι _ _ _ _ _

section Map

variable {D K : CochainComplex (ModuleCat.{v} R) ℤ}

/-- Localizing a cochain map carries the décalage submodule into the décalage submodule. -/
lemma map_mem_localizedDecalageSubmodule (φ : C ⟶ D) {n : ℤ} {z : (locC).X n}
    (hz : z ∈ C.localizedDecalageSubmodule f n) :
    ((locChains).map φ).f n z ∈ D.localizedDecalageSubmodule f n := by
  obtain ⟨⟨x, rfl⟩, y, hy⟩ := (C.mem_localizedDecalageSubmodule_iff f).1 hz
  refine (D.mem_localizedDecalageSubmodule_iff f).2 ⟨⟨φ.f n x, ?_⟩, φ.f (n + 1) y, ?_⟩
  · rw [Functor.mapHomologicalComplex_map_f]
    exact (toLocalizedModuleZPow f n).naturality_apply (φ.f n) x
  · rw [HomologicalComplex.Hom.comm_apply ((locChains).map φ), ← hy]
    rw [Functor.mapHomologicalComplex_map_f]
    exact (toLocalizedModuleZPow f (n + 1)).naturality_apply (φ.f (n + 1)) y

/-- The map of classical décalages induced by restricting the localized cochain map. -/
noncomputable def localizedDecalageMap (φ : C ⟶ D) :
    C.localizedDecalage f ⟶ D.localizedDecalage f :=
  D.localizedDecalageLift f (C.localizedDecalageι f ≫ (locChains).map φ) (fun n x ↦ by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, localizedDecalageι_f_apply]
    exact C.map_mem_localizedDecalageSubmodule f φ ((C.localizedDecalageXIso f n).hom x).property)

/-- The inclusion of the classical décalage into the localization is natural. -/
@[reassoc (attr := simp)]
lemma localizedDecalageMap_ι (φ : C ⟶ D) :
    C.localizedDecalageMap f φ ≫ D.localizedDecalageι f =
      C.localizedDecalageι f ≫ (locChains).map φ :=
  D.localizedDecalageLift_ι f _ _

/-- In submodule coordinates, the map of décalages acts by the localized cochain map. -/
@[simp]
lemma localizedDecalageMap_f_apply (φ : C ⟶ D) (n : ℤ) (x : (C.localizedDecalage f).X n) :
    (DFunLike.coe (F := no_index _) (D.localizedDecalageXIso f n).hom.hom
      ((C.localizedDecalageMap f φ).f n x)).val =
      ((locChains).map φ).f n ((C.localizedDecalageXIso f n).hom x).val := by
  have h := congrArg (fun ψ ↦ HomologicalComplex.Hom.f ψ n) (C.localizedDecalageMap_ι f φ)
  simp only [HomologicalComplex.comp_f] at h
  have hx := congr($h x)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
    localizedDecalageι_f_apply, localizedDecalageι_f_apply] at hx
  exact hx

@[simp]
lemma localizedDecalageMap_id : C.localizedDecalageMap f (𝟙 C) = 𝟙 _ := by
  rw [← cancel_mono (C.localizedDecalageι f)]
  simp

@[simp]
lemma localizedDecalageMap_comp (φ : C ⟶ D) (ψ : D ⟶ K) :
    C.localizedDecalageMap f (φ ≫ ψ) = C.localizedDecalageMap f φ ≫ D.localizedDecalageMap f ψ := by
  rw [← cancel_mono (K.localizedDecalageι f)]
  simp

end Map

private lemma localized_d_toLocalizedModuleZPow (n : ℤ) (x : C.X n) :
    (locC).d n (n + 1) ((toLocalizedModuleZPow f n).app (C.X n) x) =
      (toLocalizedModuleZPow f n).app (C.X (n + 1)) (C.d n (n + 1) x) := by
  rw [Functor.mapHomologicalComplex_obj_d]
  exact ((toLocalizedModuleZPow f n).naturality_apply (C.d n (n + 1)) x).symm

/-- The image of the normalized degree-`n` term under `x ↦ fⁿ • (x/1)` is precisely
the classical degree-`n` term. Regularity is needed only in degree `n + 1`. -/
lemma map_decalageSubmodule_toLocalizedModuleZPow (n : ℤ) (h : IsSMulRegular (C.X (n + 1)) f) :
    (C.decalageSubmodule f n).map ((toLocalizedModuleZPow f n).app (C.X n)).hom =
      C.localizedDecalageSubmodule f n := by
  let scale := ((toLocalizedModuleZPow f n).app (C.X n)).hom
  let scaleNext := ((toLocalizedModuleZPow f n).app (C.X (n + 1))).hom
  let smulF := LinearMap.lsmul R (C.X (n + 1)) f
  have hcomp : ((locC).d n (n + 1)).hom.comp scale = scaleNext.comp (C.d n (n + 1)).hom :=
    LinearMap.ext (C.localized_d_toLocalizedModuleZPow f n)
  have hsucc : ((toLocalizedModuleZPow f (n + 1)).app (C.X (n + 1))).hom =
      scaleNext.comp smulF :=
    LinearMap.ext (toLocalizedModuleZPow_succ_apply f (C.X (n + 1)) n)
  rw [C.localizedDecalageSubmodule_def, ← Submodule.map_comap_eq, ← Submodule.comap_comp,
    hcomp, Submodule.comap_comp, hsucc, LinearMap.range_comp,
    Submodule.comap_map_eq_of_injective (toLocalizedModuleZPow_injective f h n)]
  congr 1
  ext x
  rw [mem_decalageSubmodule_iff, Submodule.mem_comap, LinearMap.mem_range]
  have hsmul (y : C.X (n + 1)) : smulF y = f • y := LinearMap.lsmul_apply f y
  exact exists_congr fun y ↦ by rw [hsmul]

variable {f}

private noncomputable def localizedDecalageEquiv (n : ℤ) (hi : IsSMulRegular (C.X n) f)
    (hj : IsSMulRegular (C.X (n + 1)) f) :
    C.decalageSubmodule f n ≃ₗ[R] C.localizedDecalageSubmodule f n :=
  (Submodule.equivMapOfInjective ((toLocalizedModuleZPow f n).app (C.X n)).hom
    (toLocalizedModuleZPow_injective f hi n) _).trans
    (LinearEquiv.ofEq _ _ (C.map_decalageSubmodule_toLocalizedModuleZPow f n hj))

private noncomputable def localizedDecalageComponentIso (n : ℤ) (hi : IsSMulRegular (C.X n) f)
    (hj : IsSMulRegular (C.X (n + 1)) f) :
    ModuleCat.of R (C.decalageSubmodule f n) ≅ (C.localizedDecalage f).X n :=
  (C.localizedDecalageEquiv n hi hj).toModuleIso ≪≫ (C.localizedDecalageXIso f n).symm

private lemma localizedDecalageComponentIso_hom_apply (n : ℤ) (hi : IsSMulRegular (C.X n) f)
    (hj : IsSMulRegular (C.X (n + 1)) f) (x : C.decalageSubmodule f n) :
    ((C.localizedDecalageXIso f n).hom ((C.localizedDecalageComponentIso n hi hj).hom x)).val =
      (toLocalizedModuleZPow f n).app (C.X n) x.val := by
  rw [localizedDecalageComponentIso, Iso.trans_hom, Iso.symm_hom, CategoryTheory.comp_apply,
    ModuleCat.hom_inv_apply, LinearEquiv.toModuleIso_hom, ModuleCat.ofHom_apply,
    LinearEquiv.coe_coe]
  simp only [localizedDecalageEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Submodule.coe_equivMapOfInjective_apply]

variable (hC : ∀ n, IsSMulRegular (C.X n) f)

/-- Multiplication by `fⁿ` in degree `n` identifies the normalized décalage with the
classical décalage inside `C[1/f]`. -/
noncomputable def principalDecalageIsoLocalizedDecalage :
    C.principalDecalage f hC ≅ C.localizedDecalage f :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ C.localizedDecalageComponentIso n (hC n) (hC (n + 1)))
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      apply ConcreteCategory.hom_ext
      intro x
      rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply]
      apply (ModuleCat.mono_iff_injective (C.localizedDecalageXIso f (i + 1)).hom).1 inferInstance
      apply Subtype.ext
      rw [localizedDecalage_d_apply, localizedDecalageComponentIso_hom_apply,
        localizedDecalageComponentIso_hom_apply, toLocalizedModuleZPow_succ_apply,
        smul_principalDecalage_d]
      exact C.localized_d_toLocalizedModuleZPow f i x.val

/-- In the ambient localization the comparison isomorphism sends `x` to `fⁿ • (x/1)`. -/
@[simp]
lemma principalDecalageIsoLocalizedDecalage_hom_f_apply (n : ℤ) (x : C.decalageSubmodule f n) :
    (DFunLike.coe (F := no_index _) (C.localizedDecalageXIso f n).hom.hom
      (no_index ((C.principalDecalageIsoLocalizedDecalage hC).hom.f n x))).val =
        (toLocalizedModuleZPow f n).app (C.X n) x.val := by
  simp only [principalDecalageIsoLocalizedDecalage, HomologicalComplex.Hom.isoOfComponents_hom_f]
  exact C.localizedDecalageComponentIso_hom_apply n (hC n) (hC (n + 1)) x

/-- The isomorphism between normalized and classical décalage is natural in the complex. -/
@[reassoc]
lemma principalDecalageIsoLocalizedDecalage_naturality {D : CochainComplex (ModuleCat.{v} R) ℤ}
    (hD : ∀ n, IsSMulRegular (D.X n) f) (φ : C ⟶ D) :
    principalDecalageMap hC hD φ ≫ (D.principalDecalageIsoLocalizedDecalage hD).hom =
      (C.principalDecalageIsoLocalizedDecalage hC).hom ≫ C.localizedDecalageMap f φ := by
  ext1 n
  apply ConcreteCategory.hom_ext
  intro x
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    CategoryTheory.comp_apply, CategoryTheory.comp_apply]
  apply (ModuleCat.mono_iff_injective (D.localizedDecalageXIso f n).hom).1 inferInstance
  apply Subtype.ext
  rw [principalDecalageIsoLocalizedDecalage_hom_f_apply,
    localizedDecalageMap_f_apply, principalDecalageMap_f_apply,
    principalDecalageIsoLocalizedDecalage_hom_f_apply]
  rw [Functor.mapHomologicalComplex_map_f]
  exact (toLocalizedModuleZPow f n).naturality_apply (φ.f n) x.val

end CochainComplex
