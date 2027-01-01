/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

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

Algebra maps `f : A → C` and `g : B → C` into a commutative algebra give `f ⊗ g : A ⊗[R] B → C`. It
maps the image of `S ⊗[R] T` onto the product of the images of `S` and `T`
(`AlgHom.map_productMap_range_mapIncl`).

Under `K ⊗[K] V ≃ V`, the elements `1 ⊗ x` with `x ∈ L` span `L` over the image of `R` in `K`
(`Submodule.mem_span_bot_image_tensorProductMk_iff`).

## Main results

* `Submodule.span_map₂_tensorProductMk_eq_top`: the image spans `V ⊗[K] W`.
* `Submodule.tensorProductEquivOfInjective`: the isomorphism of `L ⊗[R] M` with the image.
* `Submodule.free_map₂_tensorProductMk_of_injective`: the image is free if `L` and `M` are.
* `LinearMap.range_lTensor_subtype_smul_top`: the image of `M ⊗[R] I • N` in `M ⊗[R] N`.
* `AlgHom.map_productMap_range_mapIncl`: the image of `S ⊗[R] T` under `a ⊗ b ↦ f a * g b`.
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

/-- The algebra map `a ⊗ b ↦ f a * g b` maps the image of `S ⊗ T` onto the product of the images of
`S` and `T`. -/
theorem _root_.AlgHom.map_productMap_range_mapIncl {R A B C : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] [CommSemiring C] [Algebra R C] (f : A →ₐ[R] C)
    (g : B →ₐ[R] C) (S : Submodule R A) (T : Submodule R B) :
    (LinearMap.range (TensorProduct.mapIncl S T)).map
        (Algebra.TensorProduct.productMap f g).toLinearMap =
      S.map f.toLinearMap * T.map g.toLinearMap := by
  rw [TensorProduct.range_mapIncl, map_map₂, mul_eq_map₂, map₂_map_map]
  exact congrArg (map₂ · S T) <| LinearMap.ext₂ fun a b ↦
    Algebra.TensorProduct.productMap_apply_tmul f g a b

end Submodule
