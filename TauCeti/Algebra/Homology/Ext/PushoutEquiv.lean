/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.EquivFor
public import TauCeti.Algebra.Homology.Ext.Total
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# `Ext`-equivalences from pushouts and coimage factorizations

Given a monomorphism `i : W' ⟶ W` and endomorphisms `δ' : W' ⟶ W'`, `δ : W ⟶ W` with
`δ' ≫ i = i ≫ δ`, the pushout map `pushout.desc i δ h_comm : pushout δ' i ⟶ W` is an
`Ext`-equivalence for `F` after any exact functor `Φ` making `Φ (cokernel i)` acyclic for `F`
(`CategoryTheory.Abelian.isExtEquivFor_pushout_desc`) and induces a bijection on `TotalExt (-, F)`
(`CategoryTheory.Abelian.TotalExt.bijective_comp_mk₀_pushout_desc`).

Splitting any morphism `σ : P ⟶ W` whose `Φ`-image induces a bijection on `TotalExt (-, F)` through
its coimage yields two short exact sequences whose connecting `Ext¹` classes compose to a class
inducing a bijection `TotalExt (Φ (kernel σ)) F ≃ TotalExt (Φ (cokernel ι)) F`
(`CategoryTheory.Abelian.TotalExt.bijective_comp_map_coimage_extClass`), via a two-triangle diagram
chase (`AddMonoidHom.bijective_of_two_triangles`).

## Provenance

Adapted and generalized to arbitrary abelian categories from `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean`
(`New.Variety.TotalH.bijective_of_two_triangles`, `New.Variety.isCohomEquiv_pushout_desc`, and the
coimage-splitting step of `New.Variety.exists_isTodaCancellation`).
-/

public section

open CategoryTheory Limits Abelian

/-- If two exact triangles `B → W → I → B` (`a, b, c`) and `I → P → K → I` (`d, e, f`) meet at
`I` and the composite `d ∘ b : W → P` is bijective, then `c ∘ f : K → B` is bijective. -/
theorem AddMonoidHom.bijective_of_two_triangles {K P I W B : Type*} [AddGroup K] [AddCancelMonoid P]
    [AddGroup I] [AddMonoid W] [AddMonoid B] {a : B → W} {b : W →+ I} {c : I →+ B} {d : I →+ P}
    {e : P → K} {f : K →+ I}
    (h_first : Function.Exact a b ∧ Function.Exact b c ∧ Function.Exact c a)
    (h_second : Function.Exact d e ∧ Function.Exact e f ∧ Function.Exact f d)
    (h_bij : Function.Bijective (d.comp b)) : Function.Bijective (c.comp f) := by
  obtain ⟨hab, hbc, hca⟩ := h_first
  obtain ⟨hde, hef, hfd⟩ := h_second
  obtain ⟨h_inj, h_surj⟩ := h_bij
  have h_e_zero : ∀ p, e p = 0 := h_surj.forall.mpr fun w ↦ hde.apply_apply_eq_zero (b w)
  have h_zero (w : W) (hw : d (b w) = 0) : w = 0 := h_inj (hw.trans (map_zero (d.comp b)).symm)
  refine ⟨(injective_iff_map_eq_zero (c.comp f)).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨w, hw⟩ := (hbc (f x)).mp hx
    obtain rfl : w = 0 := h_zero w (by rw [hw, hfd.apply_apply_eq_zero x])
    obtain ⟨p, rfl⟩ := (hef x).mp (by rw [← hw, map_zero])
    exact h_e_zero p
  · obtain ⟨r, rfl⟩ := (hca y).mp (h_zero (a y) (by rw [hab.apply_apply_eq_zero y, map_zero]))
    obtain ⟨w, hw⟩ := h_surj (d r)
    have hdr : d (r - b w) = 0 :=
      add_right_cancel (b := d (b w)) (by rw [← map_add, sub_add_cancel, zero_add]; exact hw.symm)
    obtain ⟨x, hx⟩ := (hfd (r - b w)).mp hdr
    refine ⟨x, ?_⟩
    rw [AddMonoidHom.comp_apply, hx, ← add_zero (c (r - b w)), ← hbc.apply_apply_eq_zero w,
      ← map_add, sub_add_cancel]

namespace CategoryTheory.Abelian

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
  have h_sq : IsPushout i δ' (pushout.inr δ' i) (pushout.inl δ' i) :=
    (IsPushout.of_hasPushout δ' i).flip
  let e := cokernel.map i (pushout.inl δ' i) δ' (pushout.inr δ' i) h_sq.w.symm
  have : IsIso e := isIso_cokernel_map_of_isPushout h_sq
  have h_inl : IsExtEquivFor.{w'} F (Φ.map (pushout.inl δ' i)) :=
    h_eqv (pushout.inl δ' i) fun k ↦
      have := h_acyclic k
      (Function.LeftInverse.injective (f := (Ext.mk₀ (Φ.map e)).precomp F (zero_add k))
        (g := (Ext.mk₀ (Φ.map (inv e))).precomp F (zero_add k)) fun x ↦ by
        simp [Ext.precomp, ← Ext.comp_assoc, Ext.mk₀_comp_mk₀]).subsingleton
  refine (h_inl.comp_iff_right _).mp ?_
  rw [← Φ.map_comp, pushout.inl_desc]
  exact h_eqv i h_acyclic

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
      (TotalExt.comp (Z := F) (TotalExt.mk₀ (Φ.map (pushout.desc i δ h_comm)))) := by
  have h_bij {M N : 𝒜} (g : M ⟶ N) [Mono g]
      (hg : ∀ k : ℕ, Subsingleton (Ext.{w'} (Φ.obj (cokernel g)) F k)) :
      Function.Bijective (TotalExt.comp (Z := F) (TotalExt.mk₀ (Φ.map g))) := by
    have hsub : Subsingleton (TotalExt.{w'} (Φ.obj (cokernel g)) F) :=
      ⟨fun x y ↦ DirectSum.ext fun k ↦ (hg k).elim _ _⟩
    obtain ⟨h₁, h₂, _⟩ := TotalExt.exact_triangle
      ((ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel g)).map_of_exact Φ) F
    exact ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ by
      obtain ⟨z, rfl⟩ := (h₁ x).mp hx; rw [hsub.elim z 0, map_zero],
      fun y ↦ (h₂ y).mp (hsub.elim _ _)⟩
  have h_sq : IsPushout i δ' (pushout.inr δ' i) (pushout.inl δ' i) :=
    (IsPushout.of_hasPushout δ' i).flip
  let e := cokernel.map i (pushout.inl δ' i) δ' (pushout.inr δ' i) h_sq.w.symm
  have : IsIso e := isIso_cokernel_map_of_isPushout h_sq
  have h_inl : Function.Bijective
      (TotalExt.comp (Z := F) (TotalExt.mk₀ (Φ.map (pushout.inl δ' i)))) :=
    h_bij (pushout.inl δ' i) fun k ↦
      have := h_acyclic k
      (Function.LeftInverse.injective (f := (Ext.mk₀ (Φ.map e)).precomp F (zero_add k))
        (g := (Ext.mk₀ (Φ.map (inv e))).precomp F (zero_add k)) fun x ↦ by
        simp [Ext.precomp, ← Ext.comp_assoc, Ext.mk₀_comp_mk₀]).subsingleton
  have h_comp : Function.Bijective
      ((TotalExt.comp (Z := F) (TotalExt.mk₀ (Φ.map (pushout.inl δ' i)))).comp
        (TotalExt.comp (TotalExt.mk₀ (Φ.map (pushout.desc i δ h_comm))))) := by
    have h1 := h_bij i h_acyclic
    rw [← pushout.inl_desc i δ h_comm, Φ.map_comp, ← TotalExt.mk₀_comp_mk₀] at h1
    simpa only [AddMonoidHom.coe_comp, Function.comp_def, ← TotalExt.comp_assoc] using h1
  exact (h_inl.of_comp_iff' _).mp h_comp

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
