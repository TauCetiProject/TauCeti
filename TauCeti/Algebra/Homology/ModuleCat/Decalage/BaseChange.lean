/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic

/-!
# Flat base change for the principal décalage

Let `f` be an element of a commutative ring `R` that acts injectively on the terms of a cochain
complex `C` of `R`-modules. The degree-`n` term of the principal décalage `E_f(C)` is the pullback
of the differential `Cⁿ ⟶ Cⁿ⁺¹` and the multiplication `f : Cⁿ⁺¹ ⟶ Cⁿ⁺¹`, and the divided
differential is the second projection. So a functor to modules over a ring `S` that preserves
finite limits and carries multiplication by `f` to multiplication by `g ∈ S` commutes with the
principal décalage. For a flat ring homomorphism `φ : R →+* S` this gives the isomorphism
`S ⊗ E_f(C) ≅ E_{φ f}(S ⊗ C)`.

## Main definitions

* `CochainComplex.mapPrincipalDecalageIso`: the isomorphism `F(E_f(C)) ≅ E_g(F(C))`, for a functor
  `F` that preserves zero morphisms and finite limits and carries multiplication by `f` on the
  terms of `C` to multiplication by `g`.
* `CochainComplex.extendScalarsPrincipalDecalageIso`: the isomorphism `S ⊗ E_f(C) ≅ E_{φ f}(S ⊗ C)`
  for a flat ring homomorphism `φ`.

## Main results

* `CochainComplex.isPullback_decalageSubmodule`: the pullback square of `E_f(C)ⁿ`, when `f` acts
  injectively on the terms of `C`.
* `CochainComplex.mapPrincipalDecalageIso_hom_naturality` and
  `CochainComplex.extendScalarsPrincipalDecalageIso_hom_naturality`: under the hypotheses of the
  two isomorphisms, they are natural in `C`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  arXiv:1602.03148, Lemma 6.14.
-/

public section

open CategoryTheory Limits
open scoped ChangeOfRings

universe w v u₁ u₂

/-- Let `F` be a functor between module categories that preserves monomorphisms and carries
multiplication by `f` on `M` to multiplication by `g`. If `f` acts injectively on `M`, then `g`
acts injectively on `F(M)`. -/
lemma IsSMulRegular.moduleCat_obj {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S]
    {F : ModuleCat.{v} R ⥤ ModuleCat.{w} S} [F.PreservesMonomorphisms] {f : R} {g : S}
    {M : ModuleCat.{v} R} (hM : IsSMulRegular M f) (hF : F.map (f • 𝟙 M) = g • 𝟙 (F.obj M)) :
    IsSMulRegular (F.obj M) g := by
  have : Mono (f • 𝟙 M) := (ModuleCat.mono_iff_injective _).2 hM
  exact (ModuleCat.mono_iff_injective (g • 𝟙 (F.obj M))).1 (hF ▸ inferInstance)

namespace CochainComplex

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S]
  {C D : CochainComplex (ModuleCat.{v} R) ℤ} {f : R} (hC : ∀ n, IsSMulRegular (C.X n) f)
  (hD : ∀ n, IsSMulRegular (D.X n) f)

/-- The degree-`n` term of `E_f(C)` is the pullback of the differential of `C` and multiplication
by `f`. The projections are the inclusion into `Cⁿ` and the divided differential. -/
lemma isPullback_decalageSubmodule (n : ℤ) :
    IsPullback (ModuleCat.ofHom (C.decalageSubmodule f n).subtype)
      (ModuleCat.ofHom ((C.decalageSubmodule f (n + 1)).subtype ∘ₗ principalDecalageD hC n))
      (C.d n (n + 1)) (f • 𝟙 (C.X (n + 1))) where
  w := by
    ext x
    exact (smul_principalDecalageD hC n x).symm
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ ModuleCat.ofHom (s.fst.hom.codRestrict _ fun x ↦
      mem_decalageSubmodule_of_smul_eq (ConcreteCategory.congr_hom s.condition x).symm))
    (fun s ↦ rfl)
    (fun s ↦ by
      ext x
      exact (principalDecalageD_eq_iff hC).2 (ConcreteCategory.congr_hom s.condition x).symm)
    (fun s m hm _ ↦ by
      ext x : 2
      exact Subtype.ext (ConcreteCategory.congr_hom hm x))⟩

section Functor

variable (F : ModuleCat.{v} R ⥤ ModuleCat.{w} S) [F.PreservesZeroMorphisms]
  [PreservesFiniteLimits F] {g : S} (hF : ∀ n, F.map (f • 𝟙 (C.X n)) = g • 𝟙 (F.obj (C.X n)))
  (hF' : ∀ n, F.map (f • 𝟙 (D.X n)) = g • 𝟙 (F.obj (D.X n)))

local notation "mapF" => F.mapHomologicalComplex (ComplexShape.up ℤ)

/-- The degree-`n` component of `mapPrincipalDecalageIso`. -/
private noncomputable def mapPrincipalDecalageXIso (n : ℤ) :
    F.obj (ModuleCat.of R (C.decalageSubmodule f n)) ≅
      ModuleCat.of S (decalageSubmodule ((mapF).obj C) g n) :=
  ((isPullback_decalageSubmodule hC n).map F).isoIsPullback _ _
    (hF (n + 1) ▸ isPullback_decalageSubmodule (C := (mapF).obj C)
      (fun i ↦ (hC i).moduleCat_obj (hF i)) n)

/-- `mapPrincipalDecalageXIso` followed by the inclusion into `F(Cⁿ)` is the image under `F` of the
inclusion `E_f(C)ⁿ ⊆ Cⁿ`. -/
private lemma mapPrincipalDecalageXIso_hom_subtype (n : ℤ) :
    (mapPrincipalDecalageXIso hC F hF n).hom ≫
        ModuleCat.ofHom (decalageSubmodule ((mapF).obj C) g n).subtype =
      F.map (ModuleCat.ofHom (C.decalageSubmodule f n).subtype) :=
  IsPullback.isoIsPullback_hom_fst ..

/-- A functor `F` between module categories that preserves zero morphisms and finite limits, and
carries multiplication by `f` on the terms of `C` to multiplication by `g`, commutes with the
principal décalage: `F(E_f(C)) ≅ E_g(F(C))`. -/
noncomputable def mapPrincipalDecalageIso :
    (mapF).obj (C.principalDecalage f hC) ≅
      principalDecalage ((mapF).obj C) g fun n ↦ (hC n).moduleCat_obj (hF n) :=
  HomologicalComplex.Hom.isoOfComponents (mapPrincipalDecalageXIso hC F hF) (by
    rintro n _ rfl
    rw [← cancel_mono (ModuleCat.ofHom (decalageSubmodule ((mapF).obj C) g (n + 1)).subtype)]
    simp only [Functor.mapHomologicalComplex_obj_d, principalDecalage, CochainComplex.of_d,
      Category.assoc, mapPrincipalDecalageXIso_hom_subtype, ← F.map_comp, ← ModuleCat.ofHom_comp]
    exact IsPullback.isoIsPullback_hom_snd ..)

-- Not `@[simp]`: `Functor.mapHomologicalComplex_obj_X` rewrites the types in the left side first.
/-- On underlying elements, `mapPrincipalDecalageIso` is the image under `F` of the inclusion
`E_f(C)ⁿ ⊆ Cⁿ`. -/
lemma mapPrincipalDecalageIso_hom_f_apply (n : ℤ)
    (x : F.obj (ModuleCat.of R (C.decalageSubmodule f n))) :
    Subtype.val ((mapPrincipalDecalageIso hC F hF).hom.f n x) =
      F.map (ModuleCat.ofHom (C.decalageSubmodule f n).subtype) x :=
  ConcreteCategory.congr_hom (mapPrincipalDecalageXIso_hom_subtype hC F hF n) x

-- Not `@[simp]`: `Functor.mapHomologicalComplex_obj_X` rewrites the types in the left side first.
/-- The image under `F` of the inclusion `E_f(C)ⁿ ⊆ Cⁿ` sends the inverse of
`mapPrincipalDecalageIso` at `y` to the underlying element of `y`. -/
lemma map_subtype_mapPrincipalDecalageIso_inv_f_apply (n : ℤ)
    (y : decalageSubmodule ((mapF).obj C) g n) :
    F.map (ModuleCat.ofHom (C.decalageSubmodule f n).subtype)
      ((mapPrincipalDecalageIso hC F hF).inv.f n y) = y.val := by
  rw [← mapPrincipalDecalageIso_hom_f_apply hC F hF]
  exact congrArg Subtype.val (ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (mapPrincipalDecalageIso hC F hF).inv_hom_id n) y)

/-- `mapPrincipalDecalageIso` is natural in the complex. -/
@[reassoc]
lemma mapPrincipalDecalageIso_hom_naturality (φ : C ⟶ D) :
    (mapF).map (principalDecalageMap hC hD φ) ≫ (mapPrincipalDecalageIso hD F hF').hom =
      (mapPrincipalDecalageIso hC F hF).hom ≫
        principalDecalageMap (fun n ↦ (hC n).moduleCat_obj (hF n))
          (fun n ↦ (hD n).moduleCat_obj (hF' n)) ((mapF).map φ) := by
  ext n x
  have h : (principalDecalageMap hC hD φ).f n ≫ ModuleCat.ofHom (D.decalageSubmodule f n).subtype =
      ModuleCat.ofHom (C.decalageSubmodule f n).subtype ≫ φ.f n := by
    ext y
    exact principalDecalageMap_f_apply hC hD φ n y
  have h' := ConcreteCategory.congr_hom (congrArg F.map h) x
  rw [F.map_comp, F.map_comp] at h'
  have h'' := principalDecalageMap_f_apply (fun n ↦ (hC n).moduleCat_obj (hF n))
    (fun n ↦ (hD n).moduleCat_obj (hF' n)) ((mapF).map φ) n
    ((mapPrincipalDecalageIso hC F hF).hom.f n x)
  rw [mapPrincipalDecalageIso_hom_f_apply] at h''
  exact (mapPrincipalDecalageIso_hom_f_apply hD F hF' n _).trans (h'.trans h''.symm)

end Functor

section ExtendScalars

variable {φ : R →+* S} (hφ : φ.Flat)

local notation "extφ" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars φ) (ComplexShape.up ℤ)

include hC hφ in
/-- If `f` acts injectively on the terms of `C` and `φ : R →+* S` is flat, then `φ f` acts
injectively on the terms of `S ⊗ C`. -/
lemma isSMulRegular_extendScalars_X (n : ℤ) : IsSMulRegular (((extφ).obj C).X n) (φ f) :=
  have := hφ.preservesHomology_extendScalars
  (hC n).moduleCat_obj (F := ModuleCat.extendScalars φ) (g := φ f) (by simp)

/-- Flat base change for the principal décalage: `S ⊗ E_f(C) ≅ E_{φ f}(S ⊗ C)` for a flat ring
homomorphism `φ : R →+* S`. -/
noncomputable def extendScalarsPrincipalDecalageIso :
    (extφ).obj (C.principalDecalage f hC) ≅
      principalDecalage ((extφ).obj C) (φ f) (isSMulRegular_extendScalars_X hC hφ) :=
  have := hφ.preservesHomology_extendScalars
  have := (ModuleCat.extendScalars.{u₁, u₂, v} φ).preservesFiniteLimits_of_preservesHomology
  mapPrincipalDecalageIso hC (ModuleCat.extendScalars φ) (g := φ f) (by simp)

-- Not `@[simp]`: `Functor.mapHomologicalComplex_obj_X` rewrites the types in the left side first.
/-- `extendScalarsPrincipalDecalageIso` sends `s ⊗ x` to `s ⊗ x`. -/
lemma extendScalarsPrincipalDecalageIso_hom_f_tmul (n : ℤ) (s : S)
    (x : C.decalageSubmodule f n) :
    Subtype.val ((extendScalarsPrincipalDecalageIso hC hφ).hom.f n
      (s ⊗ₜ[R,φ] x : (ModuleCat.extendScalars φ).obj (ModuleCat.of R (C.decalageSubmodule f n)))) =
      (s ⊗ₜ[R,φ] x.val : (ModuleCat.extendScalars φ).obj (C.X n)) :=
  have := hφ.preservesHomology_extendScalars
  have := (ModuleCat.extendScalars.{u₁, u₂, v} φ).preservesFiniteLimits_of_preservesHomology
  mapPrincipalDecalageIso_hom_f_apply hC (ModuleCat.extendScalars φ) (g := φ f) (by simp) n _

-- Not `@[simp]`: `Functor.mapHomologicalComplex_obj_X` rewrites the types in the left side first.
/-- The inverse of `extendScalarsPrincipalDecalageIso` sends an element of `E_{φ f}(S ⊗ C)` with
underlying element `s ⊗ x`, where `x` lies in `E_f(C)`, to `s ⊗ x`. -/
lemma extendScalarsPrincipalDecalageIso_inv_f_tmul (n : ℤ) (s : S)
    (x : C.decalageSubmodule f n)
    (h : (s ⊗ₜ[R,φ] x.val : (ModuleCat.extendScalars φ).obj (C.X n)) ∈
      decalageSubmodule ((extφ).obj C) (φ f) n) :
    (extendScalarsPrincipalDecalageIso hC hφ).inv.f n ⟨_, h⟩ = (s ⊗ₜ[R,φ] x :
      (ModuleCat.extendScalars φ).obj (ModuleCat.of R (C.decalageSubmodule f n))) := by
  have h' := Subtype.ext (a2 := ⟨_, h⟩) (extendScalarsPrincipalDecalageIso_hom_f_tmul hC hφ n s x)
  refine (congrArg ((extendScalarsPrincipalDecalageIso hC hφ).inv.f n) h'.symm).trans ?_
  exact ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (extendScalarsPrincipalDecalageIso hC hφ).hom_inv_id n) _

/-- `extendScalarsPrincipalDecalageIso` is natural in the complex. -/
@[reassoc]
lemma extendScalarsPrincipalDecalageIso_hom_naturality (ψ : C ⟶ D) :
    (extφ).map (principalDecalageMap hC hD ψ) ≫ (extendScalarsPrincipalDecalageIso hD hφ).hom =
      (extendScalarsPrincipalDecalageIso hC hφ).hom ≫
        principalDecalageMap (isSMulRegular_extendScalars_X hC hφ)
          (isSMulRegular_extendScalars_X hD hφ) ((extφ).map ψ) :=
  have := hφ.preservesHomology_extendScalars
  have := (ModuleCat.extendScalars.{u₁, u₂, v} φ).preservesFiniteLimits_of_preservesHomology
  mapPrincipalDecalageIso_hom_naturality hC hD (ModuleCat.extendScalars φ) (g := φ f)
    (by simp) (by simp) ψ

end ExtendScalars

end CochainComplex
