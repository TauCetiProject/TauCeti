/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Image
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Tensor products of flat submodules over a localization

Let `K` be a localization of a commutative semiring `R`, let `V` and `W` be `K`-modules, with `W`
flat, and let `L ⊆ V` and `M ⊆ W` be `R`-submodules. If `L` is flat over `R`, then `L ⊗[R] M` embeds
in `V ⊗[K] W`, and its image is
`Submodule.map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M`, the `R`-span of the products
`x ⊗ y`. If `L` and `M` are free, then so is this span. The isomorphism of `L ⊗[R] M` with the image
is `Submodule.tensorProductEquivOfInjective`.

`Submodule.tensorProductMap_injective` is the corresponding result for a free full lattice `L`,
which is finitely generated and spans `V`. Here neither is assumed. The main case is a free module
over a domain `R` with fraction field `K`, in a vector space of any dimension. It is needed for the
tensor products of crystal lattices, whose weight spaces can have infinite rank.

## Main results

* `Submodule.tensorProductMap_injective_of_flat`: the embedding.
* `Submodule.free_map₂_tensorProductMk_of_isLocalization`: the image is free if `L` and `M` are.
-/

public section

open Module TensorProduct

namespace Submodule

variable {R K V W : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
  [AddCommMonoid V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommMonoid W] [Module K W] [Module R W] [IsScalarTower R K W]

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
  -- `equivOfCompatibleSMul` is by definition `mapOfCompatibleSMul` together with an inverse map.
  have hinj : Function.Injective (TensorProduct.mapOfCompatibleSMul K R R V W) :=
    (TensorProduct.equivOfCompatibleSMul K R R V W).injective
  -- The body of `tensorProductMap` is not exposed, so it is compared with this composite here.
  have h : L.tensorProductMap (K := K) M =
      TensorProduct.mapOfCompatibleSMul K R R V W ∘ₗ TensorProduct.mapIncl L M :=
    TensorProduct.ext' fun x y => by simp [TensorProduct.mapIncl]
  rw [h, LinearMap.coe_comp]
  exact hinj.comp (Module.Flat.tensorProduct_mapIncl_injective_of_left L M)

/-- Over a localization `K` of `R`, the `R`-span of the products `x ⊗ y` with `x` in a free
`R`-submodule `L` of a `K`-module and `y` in a free `R`-submodule `M` of a flat `K`-module is free.
Neither finite generation of `L` and `M` nor fullness is assumed. -/
theorem free_map₂_tensorProductMk_of_isLocalization (L : Submodule R V) (M : Submodule R W)
    [Module.Free R L] [Module.Free R M] [Module.Flat K W] :
    Module.Free R (map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M) :=
  L.free_map₂_tensorProductMk_of_injective M (L.tensorProductMap_injective_of_flat S M)

end Submodule
