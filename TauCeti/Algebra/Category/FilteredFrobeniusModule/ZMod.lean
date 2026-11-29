/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic

/-!
# `ZMod p`-module structure on morphisms into a `p`-torsion filtered Frobenius module

When the target `N` of morphisms `M ⟶ N` in `TauCeti.FilteredFrobeniusModule σ ϖ` is killed by
`p : ℕ`, the additive group `M ⟶ N` is killed by `p` and therefore carries a canonical
`ZMod p`-module structure (`TauCeti.FilteredFrobeniusModule.zmodModuleHom`), with precomposition and
postcomposition functorial as `ZMod p`-linear maps.

## Main definitions

* `TauCeti.FilteredFrobeniusModule.zmodModuleHom`: the `ZMod p`-module structure on `M ⟶ N` when
  `N` is killed by `p`.
* `TauCeti.FilteredFrobeniusModule.precompZModLinearMap`: precomposition
  `(M₂ ⟶ N) →ₗ[ZMod p] (M₁ ⟶ N)`.
* `TauCeti.FilteredFrobeniusModule.postcompZModLinearMap`: postcomposition
  `(M ⟶ N₁) →ₗ[ZMod p] (M ⟶ N₂)`.

## Main results

* `TauCeti.FilteredFrobeniusModule.precompZModLinearMap_apply`, `precompZModLinearMap_id`,
  `precompZModLinearMap_comp`: evaluation and functoriality for precomposition.
* `TauCeti.FilteredFrobeniusModule.postcompZModLinearMap_apply`, `postcompZModLinearMap_id`,
  `postcompZModLinearMap_comp`: evaluation and functoriality for postcomposition.
-/

public section

open CategoryTheory

namespace TauCeti.FilteredFrobeniusModule

variable {W : Type*} [CommRing W] {σ : W →+* W} {ϖ : W}

/-- Morphisms into a filtered Frobenius module killed by `p` form a `ZMod p`-module. -/
@[expose, instance_reducible]
noncomputable def zmodModuleHom {p : ℕ} (M N : FilteredFrobeniusModule σ ϖ)
    (hN : ∀ y : N, p • y = 0) : Module (ZMod p) (M ⟶ N) :=
  AddCommGroup.zmodModule (nsmul_hom_eq_zero hN)

/-- Precomposition with `f : M₁ ⟶ M₂` as a `ZMod p`-linear map `(M₂ ⟶ N) →ₗ[ZMod p] (M₁ ⟶ N)`
when `N` is killed by `p`. -/
@[expose]
noncomputable def precompZModLinearMap {p : ℕ} {M₁ M₂ : FilteredFrobeniusModule σ ϖ}
    (N : FilteredFrobeniusModule σ ϖ) (hN : ∀ y : N, p • y = 0) (f : M₁ ⟶ M₂) :
    let _ : Module (ZMod p) (M₂ ⟶ N) := zmodModuleHom M₂ N hN
    let _ : Module (ZMod p) (M₁ ⟶ N) := zmodModuleHom M₁ N hN
    (M₂ ⟶ N) →ₗ[ZMod p] (M₁ ⟶ N) :=
  let _ : Module (ZMod p) (M₂ ⟶ N) := zmodModuleHom M₂ N hN
  let _ : Module (ZMod p) (M₁ ⟶ N) := zmodModuleHom M₁ N hN
  (Preadditive.leftComp N f).toZModLinearMap p

@[simp]
theorem precompZModLinearMap_apply {p : ℕ} {M₁ M₂ : FilteredFrobeniusModule σ ϖ}
    (N : FilteredFrobeniusModule σ ϖ) (hN : ∀ y : N, p • y = 0) (f : M₁ ⟶ M₂) (g : M₂ ⟶ N) :
    precompZModLinearMap N hN f g = f ≫ g :=
  rfl

theorem precompZModLinearMap_id {p : ℕ} (M N : FilteredFrobeniusModule σ ϖ)
    (hN : ∀ y : N, p • y = 0) :
    let _ : Module (ZMod p) (M ⟶ N) := zmodModuleHom M N hN
    precompZModLinearMap N hN (𝟙 M) = LinearMap.id := by
  let _ : Module (ZMod p) (M ⟶ N) := zmodModuleHom M N hN
  ext g
  simp

theorem precompZModLinearMap_comp {p : ℕ} {M₁ M₂ M₃ : FilteredFrobeniusModule σ ϖ}
    (N : FilteredFrobeniusModule σ ϖ) (hN : ∀ y : N, p • y = 0) (f₁ : M₁ ⟶ M₂) (f₂ : M₂ ⟶ M₃) :
    let _ : Module (ZMod p) (M₁ ⟶ N) := zmodModuleHom M₁ N hN
    let _ : Module (ZMod p) (M₂ ⟶ N) := zmodModuleHom M₂ N hN
    let _ : Module (ZMod p) (M₃ ⟶ N) := zmodModuleHom M₃ N hN
    precompZModLinearMap N hN (f₁ ≫ f₂) =
      (precompZModLinearMap N hN f₁).comp (precompZModLinearMap N hN f₂) := by
  let _ : Module (ZMod p) (M₁ ⟶ N) := zmodModuleHom M₁ N hN
  let _ : Module (ZMod p) (M₂ ⟶ N) := zmodModuleHom M₂ N hN
  let _ : Module (ZMod p) (M₃ ⟶ N) := zmodModuleHom M₃ N hN
  ext g
  simp [Category.assoc]

/-- Postcomposition with `f : N₁ ⟶ N₂` as a `ZMod p`-linear map
`(M ⟶ N₁) →ₗ[ZMod p] (M ⟶ N₂)` when both `N₁` and `N₂` are killed by `p`. -/
@[expose]
noncomputable def postcompZModLinearMap {p : ℕ} (M : FilteredFrobeniusModule σ ϖ)
    {N₁ N₂ : FilteredFrobeniusModule σ ϖ}
    (hN₁ : ∀ y : N₁, p • y = 0) (hN₂ : ∀ y : N₂, p • y = 0) (f : N₁ ⟶ N₂) :
    let _ : Module (ZMod p) (M ⟶ N₁) := zmodModuleHom M N₁ hN₁
    let _ : Module (ZMod p) (M ⟶ N₂) := zmodModuleHom M N₂ hN₂
    (M ⟶ N₁) →ₗ[ZMod p] (M ⟶ N₂) :=
  let _ : Module (ZMod p) (M ⟶ N₁) := zmodModuleHom M N₁ hN₁
  let _ : Module (ZMod p) (M ⟶ N₂) := zmodModuleHom M N₂ hN₂
  (Preadditive.rightComp M f).toZModLinearMap p

@[simp]
theorem postcompZModLinearMap_apply {p : ℕ} (M : FilteredFrobeniusModule σ ϖ)
    {N₁ N₂ : FilteredFrobeniusModule σ ϖ}
    (hN₁ : ∀ y : N₁, p • y = 0) (hN₂ : ∀ y : N₂, p • y = 0) (f : N₁ ⟶ N₂) (g : M ⟶ N₁) :
    postcompZModLinearMap M hN₁ hN₂ f g = g ≫ f :=
  rfl

theorem postcompZModLinearMap_id {p : ℕ} (M N : FilteredFrobeniusModule σ ϖ)
    (hN : ∀ y : N, p • y = 0) :
    let _ : Module (ZMod p) (M ⟶ N) := zmodModuleHom M N hN
    postcompZModLinearMap M hN hN (𝟙 N) = LinearMap.id := by
  let _ : Module (ZMod p) (M ⟶ N) := zmodModuleHom M N hN
  ext g
  simp

theorem postcompZModLinearMap_comp {p : ℕ} (M : FilteredFrobeniusModule σ ϖ)
    {N₁ N₂ N₃ : FilteredFrobeniusModule σ ϖ}
    (hN₁ : ∀ y : N₁, p • y = 0) (hN₂ : ∀ y : N₂, p • y = 0) (hN₃ : ∀ y : N₃, p • y = 0)
    (f₁ : N₁ ⟶ N₂) (f₂ : N₂ ⟶ N₃) :
    let _ : Module (ZMod p) (M ⟶ N₁) := zmodModuleHom M N₁ hN₁
    let _ : Module (ZMod p) (M ⟶ N₂) := zmodModuleHom M N₂ hN₂
    let _ : Module (ZMod p) (M ⟶ N₃) := zmodModuleHom M N₃ hN₃
    postcompZModLinearMap M hN₁ hN₃ (f₁ ≫ f₂) =
      (postcompZModLinearMap M hN₂ hN₃ f₂).comp (postcompZModLinearMap M hN₁ hN₂ f₁) := by
  let _ : Module (ZMod p) (M ⟶ N₁) := zmodModuleHom M N₁ hN₁
  let _ : Module (ZMod p) (M ⟶ N₂) := zmodModuleHom M N₂ hN₂
  let _ : Module (ZMod p) (M ⟶ N₃) := zmodModuleHom M N₃ hN₃
  ext g
  simp [Category.assoc]

end TauCeti.FilteredFrobeniusModule
