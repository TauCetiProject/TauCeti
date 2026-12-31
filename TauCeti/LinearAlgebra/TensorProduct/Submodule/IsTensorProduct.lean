/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Localization.Defs
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Flat
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Image

/-!
# Spans of products in a tensor product given by a bilinear map

Let `K` be a commutative `R`-algebra, and let `β : V → W → T` be a `K`-bilinear map that makes `T` a
tensor product of `V` and `W` over `K` (`IsTensorProduct β`). For `R`-submodules `L ⊆ V` and
`M ⊆ W`, the `R`-span of the values `β x y` with `x ∈ L` and `y ∈ M` corresponds to the `R`-span of
the products `x ⊗ y` in `V ⊗[K] W`. This file transfers two results on the latter to `T`. They apply
for instance to a type synonym of `V ⊗[K] W` with its own module structure.

## Main results

* `IsTensorProduct.map_equiv_map₂_mk`: the isomorphism of `V ⊗[K] W` with `T` identifies the spans.
* `IsTensorProduct.span_map₂_eq_top`: the span in `T` spans `T` over `K` if `L` and `M` span `V` and
  `W`.
* `IsTensorProduct.free_map₂_of_isLocalization`: over a localization `K` of `R`, the span in `T` is
  free if `L` and `M` are.
-/

public section

open Submodule

namespace IsTensorProduct

variable {R K V W T : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
  [AddCommMonoid V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommMonoid W] [Module K W] [Module R W] [IsScalarTower R K W]
  [AddCommMonoid T] [Module K T] [Module R T] [IsScalarTower R K T] {β : V →ₗ[K] W →ₗ[K] T}
  (hβ : IsTensorProduct β)
include hβ

/-- The isomorphism of `V ⊗[K] W` with `T` maps the `R`-span of the products `x ⊗ y` with `x ∈ L`
and `y ∈ M` onto the `R`-span of the values `β x y`. -/
theorem map_equiv_map₂_mk (L : Submodule R V) (M : Submodule R W) :
    (map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M).map
      (hβ.equiv.restrictScalars R).toLinearMap = map₂ (β.restrictScalars₁₂ R R) L M := by
  rw [map_map₂]
  exact congrArg (map₂ · L M) (LinearMap.ext₂ fun x y => by simp)

/-- If `L` spans `V` and `M` spans `W` over `K`, then the values `β x y` with `x ∈ L` and `y ∈ M`
span `T` over `K`. -/
theorem span_map₂_eq_top {L : Submodule R V} {M : Submodule R W} (hL : span K (L : Set V) = ⊤)
    (hM : span K (M : Set W) = ⊤) :
    span K (map₂ (β.restrictScalars₁₂ R R) L M : Set T) = ⊤ := by
  rw [← hβ.map_equiv_map₂_mk, map_coe]
  refine (map_span hβ.equiv.toLinearMap _).symm.trans ?_
  rw [span_map₂_tensorProductMk_eq_top hL hM, Submodule.map_top, LinearEquiv.range]

/-- Let `K` be a localization of `R`, and let `W` be flat over `K`. If `L` and `M` are free over
`R`, then so is the `R`-span of the values `β x y` with `x ∈ L` and `y ∈ M`. -/
theorem free_map₂_of_isLocalization (S : Submonoid R) [IsLocalization S K] (L : Submodule R V)
    (M : Submodule R W) [Module.Free R L] [Module.Free R M] [Module.Flat K W] :
    Module.Free R (map₂ (β.restrictScalars₁₂ R R) L M) := by
  have := free_map₂_tensorProductMk_of_isLocalization (K := K) S L M
  rw [← hβ.map_equiv_map₂_mk]
  exact .of_equiv ((hβ.equiv.restrictScalars R).submoduleMap _)

end IsTensorProduct
