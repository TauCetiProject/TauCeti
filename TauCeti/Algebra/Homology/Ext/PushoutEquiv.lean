/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.EquivFor
public import TauCeti.Algebra.Homology.Ext.Total
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import TauCeti.Algebra.Exact.Triangle

/-!
# `Ext`-equivalences from pushouts and meeting short exact sequences

Given a monomorphism `i : W' ⟶ W` and endomorphisms `δ' : W' ⟶ W'`, `δ : W ⟶ W` with
`δ' ≫ i = i ≫ δ`, the pushout map `pushout.desc i δ h_comm : pushout δ' i ⟶ W` is an
`Ext`-equivalence for `F` after any exact functor `Φ` making `Φ (cokernel i)` acyclic for `F`
(`CategoryTheory.Abelian.isExtEquivFor_pushout_desc`), and induces a bijection on `TotalExt (-, F)`
(`CategoryTheory.Abelian.TotalExt.bijective_comp_mk₀_pushout_desc`).

For two short exact sequences `0 → I → W → B → 0` and `0 → K → P → I → 0` meeting at `I`, if
precomposition with `g₂ ≫ f₁ : P ⟶ W` is bijective on `TotalExt (-, F)`, then precomposition with
the Yoneda product of their connecting `Ext¹` classes is bijective on `TotalExt (-, F)`
(`CategoryTheory.Abelian.TotalExt.bijective_comp_extClass_comp_extClass`, and its functorial form
`CategoryTheory.Abelian.TotalExt.bijective_comp_map_extClass_comp_extClass`), via
`AddMonoidHom.bijective_of_two_triangles`.

## Provenance

Adapted and generalized to arbitrary abelian categories from `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean`
(`New.Variety.isCohomEquiv_pushout_desc` and the coimage-splitting step of
`New.Variety.exists_isTodaCancellation`).
-/

public section

open CategoryTheory Limits Abelian

namespace CategoryTheory.Abelian

/-- If `Extⁿ(Φ (cokernel i), F)` vanishes, then `Extⁿ(Φ (cokernel (pushout.inl δ' i)), F)` also
vanishes, via the pushout cokernel isomorphism. -/
theorem subsingleton_ext_cokernel_pushout_inl {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {ℬ : Type*}
    [Category* ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] {W' W V : 𝒜} (i : W' ⟶ W) (δ' : W' ⟶ V)
    (Φ : 𝒜 ⥤ ℬ) {F : ℬ} {n : ℕ} [Subsingleton (Ext.{w'} (Φ.obj (cokernel i)) F n)] :
    Subsingleton (Ext.{w'} (Φ.obj (cokernel (pushout.inl δ' i))) F n) := by
  have h_sq : IsPushout i δ' (pushout.inr δ' i) (pushout.inl δ' i) :=
    (IsPushout.of_hasPushout δ' i).flip
  have : IsIso (cokernel.map i (pushout.inl δ' i) δ' (pushout.inr δ' i) h_sq.w.symm) :=
    isIso_cokernel_map_of_isPushout h_sq
  exact (TauCeti.extAddEquivOfIso
    (asIso (Φ.map (cokernel.map i (pushout.inl δ' i) δ' (pushout.inr δ' i) h_sq.w.symm)))
    (Iso.refl F) n).symm.injective.subsingleton

/-- Given `δ' ≫ i = i ≫ δ` with `i` mono and an exact functor `Φ` making `Φ (cokernel i)` acyclic
for `F`, the map `Φ.map (pushout.desc i δ h_comm)` is an `Ext`-equivalence for `F`. -/
theorem isExtEquivFor_pushout_desc {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {ℬ : Type*}
    [Category* ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] {W' W : 𝒜} {i : W' ⟶ W} [Mono i] {δ' : W' ⟶ W'}
    {δ : W ⟶ W} (h_comm : δ' ≫ i = i ≫ δ) (Φ : 𝒜 ⥤ ℬ) [Φ.Additive] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ] {F : ℬ}
    (h_acyclic : ∀ n : ℕ, Subsingleton (Ext.{w'} (Φ.obj (cokernel i)) F n)) :
    IsExtEquivFor.{w'} F (Φ.map (pushout.desc i δ h_comm)) := by
  have h_inl : IsExtEquivFor.{w'} F (Φ.map (pushout.inl δ' i)) :=
    isExtEquivFor_map_of_mono (pushout.inl δ' i) Φ fun k ↦
      have := h_acyclic k
      subsingleton_ext_cokernel_pushout_inl i δ' Φ
  refine (h_inl.comp_iff_right _).mp ?_
  rw [← Φ.map_comp, pushout.inl_desc]
  exact isExtEquivFor_map_of_mono i Φ h_acyclic

namespace TotalExt

/-- Given `δ' ≫ i = i ≫ δ` with `i` mono and an exact functor `Φ` making `Φ (cokernel i)` acyclic
for `F`, precomposition with `Φ.map (pushout.desc i δ h_comm)` is bijective on
`TotalExt (-, F)`. -/
theorem bijective_comp_mk₀_pushout_desc {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {ℬ : Type*}
    [Category* ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] {W' W : 𝒜} {i : W' ⟶ W} [Mono i] {δ' : W' ⟶ W'}
    {δ : W ⟶ W} (h_comm : δ' ≫ i = i ≫ δ) (Φ : 𝒜 ⥤ ℬ) [Φ.Additive] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ] {F : ℬ}
    (h_acyclic : ∀ n : ℕ, Subsingleton (Ext.{w'} (Φ.obj (cokernel i)) F n)) :
    Function.Bijective
      (TotalExt.comp (Z := F) (TotalExt.mk₀ (Φ.map (pushout.desc i δ h_comm)))) :=
  bijective_comp_mk₀_iff_isExtEquivFor.mpr (isExtEquivFor_pushout_desc h_comm Φ h_acyclic)

/-- If two short exact sequences `0 → I → W → B → 0` and `0 → K → P → I → 0` meet at `I` and
precomposition with `g₂ ≫ f₁ : P ⟶ W` is bijective on `TotalExt (-, F)`, then precomposition with
the Yoneda product of their connecting classes is bijective on `TotalExt (-, F)`. -/
theorem bijective_comp_extClass_comp_extClass {ℬ : Type*} [Category* ℬ] [Abelian ℬ]
    [HasExt.{w} ℬ] {K P I W B F : ℬ} {f₁ : I ⟶ W} {g₁ : W ⟶ B} {w₁ : f₁ ≫ g₁ = 0}
    (hS₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact) {f₂ : K ⟶ P} {g₂ : P ⟶ I} {w₂ : f₂ ≫ g₂ = 0}
    (hS₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact)
    (h : Function.Bijective (TotalExt.comp (Z := F) (TotalExt.mk₀ (g₂ ≫ f₁)))) :
    Function.Bijective (TotalExt.comp (Z := F)
      (TotalExt.comp (DirectSum.of _ 1 hS₁.extClass) (DirectSum.of _ 1 hS₂.extClass))) := by
  have h_fac : Function.Bijective
      ((TotalExt.comp (Z := F) (TotalExt.mk₀ g₂)).comp (TotalExt.comp (TotalExt.mk₀ f₁))) := by
    rw [← TotalExt.mk₀_comp_mk₀] at h
    simpa only [AddMonoidHom.coe_comp, Function.comp_def, ← TotalExt.comp_assoc] using h
  have h_tri := AddMonoidHom.bijective_of_two_triangles
    (TotalExt.exact_triangle hS₁ F) (TotalExt.exact_triangle hS₂ F) h_fac
  simpa only [AddMonoidHom.coe_comp, Function.comp_def, ← TotalExt.comp_assoc] using h_tri

/-- Functorial form of `TotalExt.bijective_comp_extClass_comp_extClass`: for two short exact
sequences `0 → I → W → B → 0` and `0 → K → P → I → 0` in `𝒜` and an exact functor `Φ : 𝒜 ⥤ ℬ`,
if precomposition with `Φ.map (g₂ ≫ f₁)` is bijective on `TotalExt (-, F)`, then precomposition
with `TotalExt.map Φ` of the product of their connecting classes is bijective on
`TotalExt (-, F)`. -/
theorem bijective_comp_map_extClass_comp_extClass {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    [HasExt.{w} 𝒜] {ℬ : Type*} [Category* ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] {K P I W B : 𝒜}
    {f₁ : I ⟶ W} {g₁ : W ⟶ B} {w₁ : f₁ ≫ g₁ = 0}
    (hS₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact) {f₂ : K ⟶ P} {g₂ : P ⟶ I} {w₂ : f₂ ≫ g₂ = 0}
    (hS₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact) (Φ : 𝒜 ⥤ ℬ) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] {F : ℬ}
    (h : Function.Bijective (TotalExt.comp (Z := F) (TotalExt.mk₀ (Φ.map (g₂ ≫ f₁))))) :
    Function.Bijective (TotalExt.comp (Z := F)
      (TotalExt.map Φ (TotalExt.comp (DirectSum.of _ 1 hS₁.extClass)
        (DirectSum.of _ 1 hS₂.extClass)))) := by
  rw [TotalExt.map_comp, TotalExt.map_of_extClass Φ hS₁, TotalExt.map_of_extClass Φ hS₂]
  exact bijective_comp_extClass_comp_extClass (hS₁.map_of_exact Φ) (hS₂.map_of_exact Φ)
    (by rwa [← Φ.map_comp])

end TotalExt

end CategoryTheory.Abelian
