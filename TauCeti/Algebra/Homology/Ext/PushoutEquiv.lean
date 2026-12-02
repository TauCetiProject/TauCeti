/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.EquivFor
public import TauCeti.Algebra.Homology.Ext.Total
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import TauCeti.Algebra.Exact.TwoTriangles

/-!
# `Ext`-equivalences from pushouts and coimage factorizations

Given a monomorphism `i : W' ⟶ W` and endomorphisms `δ' : W' ⟶ W'`, `δ : W ⟶ W` with
`δ' ≫ i = i ≫ δ`, the pushout map `pushout.desc i δ h_comm : pushout δ' i ⟶ W` is an
`Ext`-equivalence for `F` after any exact functor `Φ` making `Φ (cokernel i)` acyclic for `F`
(`CategoryTheory.Abelian.isExtEquivFor_pushout_desc`), and any `Ext`-equivalence induces a
bijection on `TotalExt (-, F)`
(`CategoryTheory.Abelian.TotalExt.bijective_comp_mk₀_of_isExtEquivFor`, specialized to pushouts in
`CategoryTheory.Abelian.TotalExt.bijective_comp_mk₀_pushout_desc`).

Splitting any morphism `σ : P ⟶ W` whose `Φ`-image induces a bijection on `TotalExt (-, F)` through
its coimage yields two short exact sequences whose connecting `Ext¹` classes compose to a class
inducing a bijection `TotalExt (Φ (kernel σ)) F ≃ TotalExt (Φ (cokernel ι)) F`
(`CategoryTheory.Abelian.TotalExt.bijective_comp_map_coimage_extClass`), via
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

/-- Acyclicity of `Ext (-, F)` transports along an isomorphism in the first variable. -/
theorem subsingleton_ext_of_isIso {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{w'} 𝒜]
    {X Y F : 𝒜} (e : X ⟶ Y) [IsIso e] {n : ℕ} [Subsingleton (Ext.{w'} X F n)] :
    Subsingleton (Ext.{w'} Y F n) :=
  (TauCeti.extAddEquivOfIso (asIso e) (Iso.refl F) n).symm.injective.subsingleton

/-- If `Extⁿ(Φ (cokernel i), F)` vanishes, then `Extⁿ(Φ (cokernel (pushout.inl δ' i)), F)` also
vanishes, via the pushout cokernel isomorphism. -/
theorem subsingleton_ext_cokernel_pushout_inl {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {ℬ : Type*}
    [Category* ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] {W' W : 𝒜} (i : W' ⟶ W) (δ' : W' ⟶ W')
    (Φ : 𝒜 ⥤ ℬ) {F : ℬ} {n : ℕ} [Subsingleton (Ext.{w'} (Φ.obj (cokernel i)) F n)] :
    Subsingleton (Ext.{w'} (Φ.obj (cokernel (pushout.inl δ' i))) F n) := by
  have h_sq : IsPushout i δ' (pushout.inr δ' i) (pushout.inl δ' i) :=
    (IsPushout.of_hasPushout δ' i).flip
  have : IsIso (cokernel.map i (pushout.inl δ' i) δ' (pushout.inr δ' i) h_sq.w.symm) :=
    isIso_cokernel_map_of_isPushout h_sq
  exact subsingleton_ext_of_isIso
    (Φ.map (cokernel.map i (pushout.inl δ' i) δ' (pushout.inr δ' i) h_sq.w.symm))

/-- Given `δ' ≫ i = i ≫ δ` with `i` mono and an exact functor `Φ` making `Φ (cokernel i)` acyclic
for `F`, the map `Φ.map (pushout.desc i δ h_comm)` is an `Ext`-equivalence for `F`. -/
theorem isExtEquivFor_pushout_desc {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {ℬ : Type*}
    [Category* ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] {W' W : 𝒜} {i : W' ⟶ W} [Mono i] {δ' : W' ⟶ W'}
    {δ : W ⟶ W} (h_comm : δ' ≫ i = i ≫ δ) (Φ : 𝒜 ⥤ ℬ) [Φ.Additive] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ] {F : ℬ}
    (h_acyclic : ∀ n : ℕ, Subsingleton (Ext.{w'} (Φ.obj (cokernel i)) F n)) :
    IsExtEquivFor.{w'} F (Φ.map (pushout.desc i δ h_comm)) := by
  have h_eqv {M N : 𝒜} (g : M ⟶ N) [Mono g]
      (hg : ∀ k : ℕ, Subsingleton (Ext.{w'} (Φ.obj (cokernel g)) F k)) :
      IsExtEquivFor.{w'} F (Φ.map g) :=
    (isExtEquivFor_iff_of_shortExact
      ((ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel g)).map_of_exact Φ)).mpr hg
  have h_inl : IsExtEquivFor.{w'} F (Φ.map (pushout.inl δ' i)) :=
    h_eqv (pushout.inl δ' i) fun k ↦
      have := h_acyclic k
      subsingleton_ext_cokernel_pushout_inl i δ' Φ
  refine (h_inl.comp_iff_right _).mp ?_
  rw [← Φ.map_comp, pushout.inl_desc]
  exact h_eqv i h_acyclic

namespace TotalExt

/-- An `Ext`-equivalence for `F` induces a bijection on `TotalExt (-, F)`. -/
theorem bijective_comp_mk₀_of_isExtEquivFor {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{w'} 𝒜]
    {X' X F : 𝒜} {α : X' ⟶ X} (hα : IsExtEquivFor.{w'} F α) :
    Function.Bijective (TotalExt.comp (Z := F) (TotalExt.mk₀ α)) := by
  have h : (TotalExt.comp (Z := F) (TotalExt.mk₀ α) : TotalExt.{w'} X F → _) =
      DirectSum.map (fun n ↦ (Ext.mk₀ α).precomp F (zero_add n)) :=
    funext (TotalExt.mk₀_comp α)
  rw [h]
  have hα' := (isExtEquivFor_iff F α).mp hα
  exact ⟨(DirectSum.map_injective _).mpr fun n ↦ (hα' n).injective,
    (DirectSum.map_surjective _).mpr fun n ↦ (hα' n).surjective⟩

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
  bijective_comp_mk₀_of_isExtEquivFor (isExtEquivFor_pushout_desc h_comm Φ h_acyclic)

/-- Splitting a morphism `σ : P ⟶ W` through its coimage yields two short exact sequences; if
precomposition with `Φ.map σ` is bijective on `TotalExt (-, F)`, then the product of their
connecting classes maps by `Φ` to a class inducing a bijection on `TotalExt (-, F)`. -/
theorem bijective_comp_map_coimage_extClass {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]
    {ℬ : Type*} [Category* ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] {P W : 𝒜} (σ : P ⟶ W) (Φ : 𝒜 ⥤ ℬ)
    [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] {F : ℬ}
    (hσ : Function.Bijective (TotalExt.comp (Z := F) (TotalExt.mk₀ (Φ.map σ)))) :
    let ι := Abelian.factorThruCoimage σ
    let c₁ : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
      ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel ι)
    let c₂ : (ShortComplex.mk (kernel.ι σ) (cokernel.π (kernel.ι σ))
        (cokernel.condition (kernel.ι σ))).ShortExact :=
      ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel (kernel.ι σ))
    Function.Bijective (TotalExt.comp (Z := F)
      (TotalExt.map Φ (TotalExt.comp (DirectSum.of _ 1 c₁.extClass)
        (DirectSum.of _ 1 c₂.extClass)))) := by
  intro ι c₁ c₂
  have h_fac : Function.Bijective
      ((TotalExt.comp (Z := F) (TotalExt.mk₀ (Φ.map (cokernel.π (kernel.ι σ))))).comp
        (TotalExt.comp (TotalExt.mk₀ (Φ.map ι)))) := by
    rw [← Abelian.coimage.fac σ, Φ.map_comp, ← TotalExt.mk₀_comp_mk₀] at hσ
    simpa only [AddMonoidHom.coe_comp, Function.comp_def, ← TotalExt.comp_assoc] using hσ
  have h_tri := AddMonoidHom.bijective_of_two_triangles
    (TotalExt.exact_triangle (c₁.map_of_exact Φ) F)
    (TotalExt.exact_triangle (c₂.map_of_exact Φ) F) h_fac
  have h_eq :
      (TotalExt.comp (Z := F) (TotalExt.map Φ (TotalExt.comp (DirectSum.of _ 1 c₁.extClass)
        (DirectSum.of _ 1 c₂.extClass))) : TotalExt (Φ.obj (kernel σ)) F → _) =
      ((TotalExt.comp (Z := F) (DirectSum.of _ 1 (c₁.map_of_exact Φ).extClass)).comp
        (TotalExt.comp (DirectSum.of _ 1 (c₂.map_of_exact Φ).extClass))) := by
    funext x
    simp only [AddMonoidHom.coe_comp, Function.comp_def, TotalExt.map_comp, TotalExt.map_of,
      TotalExt.comp_assoc, Ext.mapExactFunctor_extClass]
    rfl
  exact h_eq ▸ h_tri

end TotalExt

end CategoryTheory.Abelian
