/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.ULift
public import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# Elements of modules as morphisms out of the base ring

An element `m` of an `R`-module `M` is the morphism `R ⟶ M`, `a ↦ a • m`, of the category of
`R`-modules (`LinearMap.toSpanSingleton`). Following it by a morphism `f` gives the morphism of
`f m` (`ModuleCat.ofHom_toSpanSingleton_comp`), the categorical form of
`LinearMap.comp_toSpanSingleton`. An isomorphism of modules carries generators to generators
(`ModuleCat.span_singleton_apply_eq_top_iff`), the categorical form of
`LinearEquiv.span_singleton_apply_eq_top_iff`. Conversely, every morphism `R ⟶ M` arises this
way, from its value at `1` (`ModuleCat.homSelfLinearEquiv`).

With the integers realised as `ULift ℤ`, as for integral coefficients of singular homology in a
universe `u`, an element `a` of a module `N` over `ℤ` is the morphism `ℤ ⟶ N`, `1 ↦ a`
(`TauCeti.uliftIntHom`), additive in `a` and natural in `N` (`TauCeti.uliftIntHom_comp`).

## Main results

* `ModuleCat.homSelfLinearEquiv`: `(R ⟶ M) ≃ₗ M`, evaluation at `1`.
* `ModuleCat.ofHom_toSpanSingleton_comp`: `(a ↦ a • m) ≫ f` is `a ↦ a • f m`.
* `ModuleCat.span_singleton_apply_eq_top_iff`: `f x` spans the codomain of an isomorphism `f` if
  and only if `x` spans its domain.
* `TauCeti.uliftIntHom`: the morphism `ULift ℤ ⟶ N`, `1 ↦ a`, of modules over `ℤ`.
-/

public section

open CategoryTheory

universe v u

namespace ModuleCat

section HomSelf

variable {R : Type u} [Ring R] {S : Type*} [Semiring S] {M : ModuleCat.{u} R} [Module S M]
  [SMulCommClass R S M]

variable (S M) in
/-- The morphisms `R ⟶ M` of `R`-modules are the elements of `M`, by evaluation at `1`. -/
noncomputable def homSelfLinearEquiv : (of R R ⟶ M) ≃ₗ[S] M :=
  homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R S M)

/-- `ModuleCat.homSelfLinearEquiv` evaluates a morphism `R ⟶ M` at `1`. -/
@[simp]
theorem homSelfLinearEquiv_apply (g : of R R ⟶ M) : homSelfLinearEquiv S M g = g.hom 1 := by
  unfold homSelfLinearEquiv; rfl

/-- The inverse of `ModuleCat.homSelfLinearEquiv` sends `m` to the morphism `a ↦ a • m`. -/
@[simp]
theorem homSelfLinearEquiv_symm_apply (m : M) :
    (homSelfLinearEquiv S M).symm m = ofHom (LinearMap.toSpanSingleton R M m) := by
  apply (homSelfLinearEquiv S M).injective
  simp

end HomSelf

/-- Following the morphism `R ⟶ M`, `a ↦ a • m`, by a morphism `f` gives `a ↦ a • f m`. -/
theorem ofHom_toSpanSingleton_comp {R : Type u} [Ring R] {M N : ModuleCat.{u} R} (m : M)
    (f : M ⟶ N) :
    ofHom (LinearMap.toSpanSingleton R M m) ≫ f = ofHom (LinearMap.toSpanSingleton R N (f m)) :=
  hom_ext (LinearMap.comp_toSpanSingleton f.hom m)

/-- An isomorphism of modules carries generators to generators: `f x` spans the codomain if and
only if `x` spans the domain. -/
theorem span_singleton_apply_eq_top_iff {R : Type u} [Ring R] {M N : ModuleCat.{v} R}
    (f : M ⟶ N) [IsIso f] {x : M} :
    Submodule.span R {f x} = ⊤ ↔ Submodule.span R {x} = ⊤ :=
  (asIso f).toLinearEquiv.span_singleton_apply_eq_top_iff

end ModuleCat

namespace TauCeti

/-- The map of integral coefficients `ℤ ⟶ N`, with `ℤ` realised as `ULift ℤ`, sending `1` to
`a`. Its effect on singular chains is multiplication of an integral chain by `a`. -/
noncomputable def uliftIntHom {N : ModuleCat.{u} ℤ} (a : N) : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ N :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ N a).comp
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap)

@[simp]
lemma uliftIntHom_apply {N : ModuleCat.{u} ℤ} (a : N) (n : ModuleCat.of ℤ (ULift.{u} ℤ)) :
    (uliftIntHom a).hom n = n.down • a := by
  simp only [uliftIntHom, ModuleCat.hom_ofHom, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, ULift.moduleEquiv_apply, LinearMap.toSpanSingleton_apply]
  exact Int.cast_smul_eq_zsmul ℤ n.down a

@[simp]
lemma uliftIntHom_add {N : ModuleCat.{u} ℤ} (a b : N) :
    uliftIntHom (a + b) = uliftIntHom a + uliftIntHom b := by
  ext n
  rw [ModuleCat.hom_add, LinearMap.add_apply, uliftIntHom_apply, uliftIntHom_apply,
    uliftIntHom_apply, zsmul_add]

/-- Following the morphism `ℤ ⟶ N`, `1 ↦ a`, by a morphism `f` gives `1 ↦ f a`. -/
@[simp, reassoc]
lemma uliftIntHom_comp {N N' : ModuleCat.{u} ℤ} (a : N) (f : N ⟶ N') :
    uliftIntHom a ≫ f = uliftIntHom (f a) := by
  ext n
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, uliftIntHom_apply, uliftIntHom_apply]
  exact map_zsmul f.hom n.down a

end TauCeti
