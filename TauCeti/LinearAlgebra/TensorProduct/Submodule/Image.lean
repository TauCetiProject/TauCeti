/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

## Main results

* `Submodule.span_map₂_tensorProductMk_eq_top`: the image spans `V ⊗[K] W`.
* `Submodule.tensorProductEquivOfInjective`: the isomorphism of `L ⊗[R] M` with the image.
* `Submodule.free_map₂_tensorProductMk_of_injective`: the image is free if `L` and `M` are.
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

end Submodule
