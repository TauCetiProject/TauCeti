/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Submodule
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Tensor products of flat submodules over a localization

Let `K` be a localization of a commutative ring `R`, let `V` and `W` be `K`-modules, with `W` flat,
and let `L ⊆ V` and `M ⊆ W` be `R`-submodules. If `L` is flat over `R`, then `L ⊗[R] M` embeds in
`V ⊗[K] W`, and its image is `Submodule.map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M`,
the `R`-span of the products `x ⊗ y`. If `L` and `M` are free, then so is this span.

`Submodule.tensorProductMap_injective` is the corresponding result for a free full lattice `L`,
which is finitely generated and spans `V`. Here neither is assumed. The main case is a free module
over a domain `R` with fraction field `K`, in a vector space of any dimension. It is needed for the
tensor products of crystal lattices, whose weight spaces can have infinite rank.

## Main results

* `Submodule.tensorProductMap_injective_of_flat`: the embedding.
* `Submodule.tensorProductEquivOfFlat`: the isomorphism of `L ⊗[R] M` with its image.
* `Submodule.free_map₂_tensorProductMk_of_isLocalization`: the image is free if `L` and `M` are.
* `Submodule.span_map₂_tensorProductMk_eq_top`: the image spans `V ⊗[K] W` over `K` if `L` spans `V`
  and `M` spans `W`.
-/

public section

open Module TensorProduct

namespace Submodule

variable {R K V W : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]

/-- If `L` spans `V` and `M` spans `W` over a commutative `R`-algebra `K`, then the products `x ⊗ y`
with `x ∈ L` and `y ∈ M` span `V ⊗[K] W`. -/
theorem span_map₂_tensorProductMk_eq_top {L : Submodule R V} {M : Submodule R W}
    (hL : span K (L : Set V) = ⊤) (hM : span K (M : Set W) = ⊤) :
    span K (map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M : Set (V ⊗[K] W)) = ⊤ := by
  rw [eq_top_iff, ← TensorProduct.map₂_mk_top_top_eq_top, ← hL, ← hM, map₂_span_span]
  exact span_mono (Set.image2_subset_iff.mpr fun x hx y hy => apply_mem_map₂
    ((TensorProduct.mk K V W).restrictScalars₁₂ R R) hx hy)

variable (S : Submonoid R) [IsLocalization S K]

include S

/-- If `K` is a localization of `R`, `L` is a flat `R`-submodule of a `K`-module `V`, and `W` is a
flat `K`-module, then `L ⊗[R] M` embeds in `V ⊗[K] W` for every `R`-submodule `M` of `W`. -/
theorem tensorProductMap_injective_of_flat (L : Submodule R V) (M : Submodule R W)
    [Module.Flat R L] [Module.Flat K W] :
    Function.Injective (L.tensorProductMap (K := K) M) := by
  have := IsLocalization.tensorProduct_compatibleSMul S K V W
  have := IsLocalization.flat K S
  have := Module.Flat.trans R K W
  have h : L.tensorProductMap (K := K) M =
      TensorProduct.mapOfCompatibleSMul K R R V W ∘ₗ TensorProduct.map L.subtype M.subtype :=
    TensorProduct.ext' fun x y => by simp
  have hinj : Function.Injective (TensorProduct.mapOfCompatibleSMul K R R V W) :=
    (TensorProduct.equivOfCompatibleSMul K R R V W).injective
  rw [h, LinearMap.coe_comp]
  exact hinj.comp
    (TensorProduct.map_injective_of_flat_flat' L.subtype M.subtype L.injective_subtype
      M.injective_subtype)

/-- The tensor product of a flat `R`-submodule of a `K`-module and of an `R`-submodule of a flat
`K`-module is isomorphic to its image in the tensor product over `K`, for a localization `K` of
`R`. -/
noncomputable def tensorProductEquivOfFlat (L : Submodule R V) (M : Submodule R W)
    [Module.Flat R L] [Module.Flat K W] :
    L ⊗[R] M ≃ₗ[R] map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M :=
  (LinearEquiv.ofInjective _ (L.tensorProductMap_injective_of_flat S M)).trans
    (LinearEquiv.ofEq _ _ (L.range_tensorProductMap M))

@[simp]
theorem coe_tensorProductEquivOfFlat_apply (L : Submodule R V) (M : Submodule R W)
    [Module.Flat R L] [Module.Flat K W] (z : L ⊗[R] M) :
    (L.tensorProductEquivOfFlat (K := K) S M z : V ⊗[K] W) = L.tensorProductMap M z := by
  simp [tensorProductEquivOfFlat]

/-- `tensorProductEquivOfFlat` sends a pure tensor to the product in the image. -/
@[simp]
theorem tensorProductEquivOfFlat_tmul (L : Submodule R V) (M : Submodule R W)
    [Module.Flat R L] [Module.Flat K W] (x : L) (y : M) :
    L.tensorProductEquivOfFlat (K := K) S M (x ⊗ₜ[R] y) =
      ⟨(x : V) ⊗ₜ[K] (y : W), apply_mem_map₂ _ x.property y.property⟩ := by
  apply Subtype.ext
  simp

/-- The inverse of `tensorProductEquivOfFlat` sends a product in the image to the pure tensor. -/
@[simp]
theorem tensorProductEquivOfFlat_symm_tmul (L : Submodule R V) (M : Submodule R W)
    [Module.Flat R L] [Module.Flat K W] (x : L) (y : M) :
    (L.tensorProductEquivOfFlat (K := K) S M).symm
      ⟨(x : V) ⊗ₜ[K] (y : W), apply_mem_map₂ _ x.property y.property⟩ = x ⊗ₜ[R] y := by
  rw [LinearEquiv.symm_apply_eq, tensorProductEquivOfFlat_tmul]

/-- Over a localization `K` of `R`, the `R`-span of the products `x ⊗ y` with `x` in a free
`R`-submodule `L` of a `K`-module and `y` in a free `R`-submodule `M` of a flat `K`-module is free.
Neither finite generation of `L` and `M` nor fullness is assumed. -/
theorem free_map₂_tensorProductMk_of_isLocalization (L : Submodule R V) (M : Submodule R W)
    [Module.Free R L] [Module.Free R M] [Module.Flat K W] :
    Module.Free R (map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M) :=
  .of_equiv (L.tensorProductEquivOfFlat (K := K) S M)

end Submodule
