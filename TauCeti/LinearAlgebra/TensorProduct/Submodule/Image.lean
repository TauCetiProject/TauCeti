/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.BilinearImage
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Exact.LinearLadder
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Map

/-!
# The image of a tensor product of submodules

Let `K` be a commutative `R`-algebra, and let `L ⊆ V` and `M ⊆ W` be `R`-submodules of `K`-modules.
The image of `L ⊗[R] M` in `V ⊗[K] W` is the bilinear image
`Submodule.map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M`, the `R`-span of the products
`x ⊗ y`. This file shows that it spans `V ⊗[K] W` over `K` if `L` spans `V` and `M` spans `W`. If
the map `Submodule.tensorProductMap` from `L ⊗[R] M` to `V ⊗[K] W` is injective, then the image is
isomorphic to `L ⊗[R] M`, and it is free if `L` and `M` are.

Injectivity holds for a free full lattice `L` (`Submodule.tensorProductMap_injective`), and for a
flat submodule `L` and a flat `K`-module `W` when `K` is a localization of `R`
(`Submodule.tensorProductMap_injective_of_flat`).

For an ideal `I` of `R`, the image of `M ⊗[R] I • N` in `M ⊗[R] N` is `I • (M ⊗[R] N)`
(`LinearMap.range_lTensor_subtype_smul_top`).

Under `K ⊗[K] V ≃ V`, the elements `1 ⊗ x` with `x ∈ L` span `L` over the image of `R` in `K`
(`Submodule.mem_span_bot_image_tensorProductMk_iff`).

Exactness descends to the tensor images when the last tensor comparison is injective.
This applies to left tensoring by a flat submodule and right tensoring a right exact
sequence by any submodule.

## Main results

* `Submodule.span_map₂_tensorProductMk_eq_top`: the image spans `V ⊗[K] W`.
* `Submodule.tensorProductEquivOfInjective`: the isomorphism of `L ⊗[R] M` with the image.
* `Submodule.free_map₂_tensorProductMk_of_injective`: the image is free if `L` and `M` are.
* `LinearMap.range_lTensor_subtype_smul_top`: the image of `M ⊗[R] I • N` in `M ⊗[R] N`.
* `Submodule.mem_span_bot_image_tensorProductMk_iff`: under `K ⊗[K] V ≃ V`, the span of `1 ⊗ L`
  over the image of `R` in `K` is `L`.
-/

public section

open TensorProduct

namespace Submodule

variable {R K V W : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
  [AddCommMonoid V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommMonoid W] [Module K W] [Module R W] [IsScalarTower R K W]

/-- If `L` spans `V` and `M` spans `W` over a commutative `R`-algebra `K`, then the products `x ⊗ y`
with `x ∈ L` and `y ∈ M` span `V ⊗[K] W`. -/
theorem span_map₂_tensorProductMk_eq_top {L : Submodule R V} {M : Submodule R W}
    (hL : span K (L : Set V) = ⊤) (hM : span K (M : Set W) = ⊤) :
    span K (map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M : Set (V ⊗[K] W)) = ⊤ := by
  rw [eq_top_iff, ← TensorProduct.map₂_mk_top_top_eq_top, ← hL, ← hM, map₂_span_span]
  exact span_mono (Set.image2_subset_iff.mpr fun x hx y hy => apply_mem_map₂
    ((TensorProduct.mk K V W).restrictScalars₁₂ R R) hx hy)

/-- Under `K ⊗[K] V ≃ V`, the span of the elements `1 ⊗ v` with `v ∈ L` over the image of `R` in `K`
is `L`. -/
@[simp]
theorem mem_span_bot_image_tensorProductMk_iff {L : Submodule R V} {x : K ⊗[K] V} :
    x ∈ span (⊥ : Subalgebra R K) (TensorProduct.mk K K V 1 '' L) ↔
      TensorProduct.lid K V x ∈ L := by
  let e : V ≃ₗ[R] K ⊗[K] V := (TensorProduct.lid K V).symm.restrictScalars R
  have h : TensorProduct.mk K K V 1 '' (L : Set V) = e '' L :=
    Set.image_congr fun v _ ↦ by simp [e]
  rw [← restrictScalars_mem R, restrictScalars_span R (⊥ : Subalgebra R K)
    (Algebra.ofId R K).rangeRestrict_surjective, h, span_image_linearEquiv, span_eq,
    mem_map_equiv]
  simp [e]

section OfInjective

variable (L : Submodule R V) (M : Submodule R W)
  (h : Function.Injective (L.tensorProductMap (K := K) M))

/-- If `L ⊗[R] M → V ⊗[K] W` is injective, then `L ⊗[R] M` is isomorphic to its image, the `R`-span
of the products `x ⊗ y` with `x ∈ L` and `y ∈ M`. -/
noncomputable def tensorProductEquivOfInjective :
    L ⊗[R] M ≃ₗ[R] map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M :=
  (LinearEquiv.ofInjective _ h).trans (LinearEquiv.ofEq _ _ (L.range_tensorProductMap M))

/-- `tensorProductEquivOfInjective` is `tensorProductMap`, with values in the image. -/
@[simp]
theorem coe_tensorProductEquivOfInjective_apply (z : L ⊗[R] M) :
    (L.tensorProductEquivOfInjective M h z : V ⊗[K] W) = L.tensorProductMap M z := by
  simp [tensorProductEquivOfInjective]

/-- `tensorProductEquivOfInjective` sends a pure tensor to the product in the image. -/
@[simp]
theorem tensorProductEquivOfInjective_tmul (x : L) (y : M) :
    L.tensorProductEquivOfInjective M h (x ⊗ₜ[R] y) =
      ⟨(x : V) ⊗ₜ[K] (y : W), apply_mem_map₂ _ x.property y.property⟩ := by
  apply Subtype.ext
  simp

/-- The inverse of `tensorProductEquivOfInjective` sends a product in the image to the pure
tensor. -/
@[simp]
theorem tensorProductEquivOfInjective_symm_tmul (x : L) (y : M) :
    (L.tensorProductEquivOfInjective M h).symm
      ⟨(x : V) ⊗ₜ[K] (y : W), apply_mem_map₂ _ x.property y.property⟩ = x ⊗ₜ[R] y := by
  rw [LinearEquiv.symm_apply_eq, tensorProductEquivOfInjective_tmul]

include h in
/-- If `L` and `M` are free and `L ⊗[R] M → V ⊗[K] W` is injective, then the `R`-span of the
products `x ⊗ y` with `x ∈ L` and `y ∈ M` is free. -/
theorem free_map₂_tensorProductMk_of_injective [Module.Free R L] [Module.Free R M] :
    Module.Free R (map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M) :=
  .of_equiv (L.tensorProductEquivOfInjective M h)

end OfInjective

/-- The image of `M ⊗[R] I N` in `M ⊗[R] N` is `I (M ⊗[R] N)`. This is
`LinearMap.range_lTensor_inclusion_smul` for the submodule `⊤` of `N`. -/
theorem _root_.LinearMap.range_lTensor_subtype_smul_top {R : Type*} (M N : Type*) [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (I : Ideal R) :
    LinearMap.range ((I • ⊤ : Submodule R N).subtype.lTensor M) =
      (I • ⊤ : Submodule R (M ⊗[R] N)) := by
  have h : (I • ⊤ : Submodule R N).subtype =
      topEquiv.toLinearMap ∘ₗ inclusion smul_le_right := by
    ext x
    simp
  rw [h, LinearMap.lTensor_comp, LinearMap.range_comp, LinearMap.range_lTensor_inclusion_smul,
    map_smul'', map_top, LinearMap.range_eq_top.2 (LinearMap.lTensor_surjective M
      topEquiv.surjective)]

section Naturality

variable {R K V W X Y : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]
  [AddCommGroup X] [Module K X] [Module R X] [IsScalarTower R K X]
  [AddCommGroup Y] [Module K Y] [Module R Y] [IsScalarTower R K Y]
  {L : Submodule R V} {M : Submodule R W} {N : Submodule R X}

variable {f : V →ₗ[K] W} {g : W →ₗ[K] X}

/-- Left tensoring an exact sequence of submodules by a flat submodule preserves
exactness on the images if the last tensor comparison is injective. -/
theorem exact_restrict_lTensor (P : Submodule R Y) [Module.Flat R P]
    (hinj : Function.Injective (P.tensorProductMap (K := K) N))
    (hf : ∀ x ∈ L, f x ∈ M) (hg : ∀ y ∈ M, g y ∈ N)
    (h : Function.Exact ((f.restrictScalars R).restrict hf) ((g.restrictScalars R).restrict hg)) :
    let hi : ∀ x ∈ P, (LinearMap.id : Y →ₗ[K] Y) x ∈ P := fun _ hx ↦ hx
    Function.Exact
      ((f.lTensor Y).restrictScalars R |>.restrict (map_mem_map₂_tensorProductMk hi hf))
      ((g.lTensor Y).restrictScalars R |>.restrict (map_mem_map₂_tensorProductMk hi hg)) := by
  intro hi
  have hid : ((LinearMap.id : Y →ₗ[K] Y).restrictScalars R).restrict hi = LinearMap.id := (rfl)
  have h₁ := map_comp_tensorProductMap hi hf
  have h₂ := map_comp_tensorProductMap hi hg
  simp only [hid, ← LinearMap.lTensor_def] at h₁ h₂
  exact (Module.Flat.lTensor_exact P h).restrict_of_ladder _ _ h₁ h₂
    (range_tensorProductMap _ _) (range_tensorProductMap _ _)
    (LinearMap.ker_eq_bot_of_injective hinj)

/-- Right tensoring a right exact sequence of submodules by any submodule preserves
exactness on the tensor images if the last tensor comparison is injective. -/
theorem exact_restrict_rTensor (P : Submodule R Y)
    (hinj : Function.Injective (N.tensorProductMap (K := K) P))
    (hf : ∀ x ∈ L, f x ∈ M) (hg : ∀ y ∈ M, g y ∈ N)
    (h : Function.Exact ((f.restrictScalars R).restrict hf) ((g.restrictScalars R).restrict hg))
    (hs : Function.Surjective ((g.restrictScalars R).restrict hg)) :
    let hi : ∀ x ∈ P, (LinearMap.id : Y →ₗ[K] Y) x ∈ P := fun _ hx ↦ hx
    Function.Exact
      ((f.rTensor Y).restrictScalars R |>.restrict (map_mem_map₂_tensorProductMk hf hi))
      ((g.rTensor Y).restrictScalars R |>.restrict (map_mem_map₂_tensorProductMk hg hi)) := by
  intro hi
  have hid : ((LinearMap.id : Y →ₗ[K] Y).restrictScalars R).restrict hi = LinearMap.id := (rfl)
  have h₁ := map_comp_tensorProductMap hf hi
  have h₂ := map_comp_tensorProductMap hg hi
  simp only [hid, ← LinearMap.rTensor_def] at h₁ h₂
  exact (rTensor_exact P h hs).restrict_of_ladder _ _ h₁ h₂
    (range_tensorProductMap _ _) (range_tensorProductMap _ _)
    (LinearMap.ker_eq_bot_of_injective hinj)

end Naturality

end Submodule
