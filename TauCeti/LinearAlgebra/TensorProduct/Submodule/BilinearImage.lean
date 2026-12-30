/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.Algebra.Module.Submodule.Bilinear

/-!
# Tensor images of submodules under the tensor product isomorphisms

For modules over an algebra `K` over `R`, the `R`-span of pure tensors from two
`R`-submodules is functorial in both factors. The canonical associator, unitors and
symmetry carry these images onto the corresponding images, so the tensor product
of lattices inherits its coherence maps from the ambient modules.
-/

public section

open scoped TensorProduct

namespace Submodule

variable {R K X Y Z W : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
  [AddCommMonoid X] [Module K X] [Module R X] [IsScalarTower R K X]
  [AddCommMonoid Y] [Module K Y] [Module R Y] [IsScalarTower R K Y]
  [AddCommMonoid Z] [Module K Z] [Module R Z] [IsScalarTower R K Z]
  [AddCommMonoid W] [Module K W] [Module R W] [IsScalarTower R K W]

/-- Taking the tensor image commutes with applying linear maps to both factors. -/
theorem map_map₂_tensorProductMk (L : Submodule R X) (M : Submodule R Y)
    (f : X →ₗ[K] Z) (g : Y →ₗ[K] W) :
    (map₂ ((TensorProduct.mk K X Y).restrictScalars₁₂ R R) L M).map
      ((TensorProduct.map f g).restrictScalars R) =
      map₂ ((TensorProduct.mk K Z W).restrictScalars₁₂ R R)
        (L.map (f.restrictScalars R)) (M.map (g.restrictScalars R)) := by
  rw [map_map₂, map₂_map_map]
  refine congrArg (fun b ↦ map₂ b L M) ?_
  ext x y
  simp

/-- Maps preserving the two submodules also preserve their tensor image. -/
theorem map_mem_map₂_tensorProductMk {L : Submodule R X} {M : Submodule R Y}
    {L' : Submodule R Z} {M' : Submodule R W} {f : X →ₗ[K] Z} {g : Y →ₗ[K] W}
    (hf : ∀ x ∈ L, f x ∈ L') (hg : ∀ y ∈ M, g y ∈ M') :
    ∀ z ∈ map₂ ((TensorProduct.mk K X Y).restrictScalars₁₂ R R) L M,
      TensorProduct.map f g z ∈ map₂ ((TensorProduct.mk K Z W).restrictScalars₁₂ R R) L' M' :=
  map_le_iff_le_comap.mp <| (map_map₂_tensorProductMk L M f g).trans_le <|
    map₂_le_map₂ (map_le_iff_le_comap.mpr hf) (map_le_iff_le_comap.mpr hg)

/-- The ambient tensor map intertwines the canonical tensor maps of submodules
with the tensor product of the restrictions. -/
theorem map_comp_tensorProductMap {L : Submodule R X} {M : Submodule R Y}
    {L' : Submodule R Z} {M' : Submodule R W} {f : X →ₗ[K] Z} {g : Y →ₗ[K] W}
    (hf : ∀ x ∈ L, f x ∈ L') (hg : ∀ y ∈ M, g y ∈ M') :
    (TensorProduct.map f g).restrictScalars R ∘ₗ L.tensorProductMap M =
      L'.tensorProductMap M' ∘ₗ TensorProduct.map ((f.restrictScalars R).restrict hf)
        ((g.restrictScalars R).restrict hg) := by
  refine TensorProduct.ext' fun x y ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, tensorProductMap_tmul,
    TensorProduct.map_tmul]
  -- The membership proofs are stated for the ambient maps before restricting scalars.
  erw [LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply]
  simp only [LinearMap.restrictScalars_apply]

/-- The associator carries the iterated tensor image onto the other bracketing. -/
theorem map_map₂_tensorProductMk_assoc (L : Submodule R X) (M : Submodule R Y) (N : Submodule R Z) :
    (map₂ ((TensorProduct.mk K (X ⊗[K] Y) Z).restrictScalars₁₂ R R)
      (map₂ ((TensorProduct.mk K X Y).restrictScalars₁₂ R R) L M) N).map
        ((TensorProduct.assoc K X Y Z).toLinearMap.restrictScalars R) =
      map₂ ((TensorProduct.mk K X (Y ⊗[K] Z)).restrictScalars₁₂ R R) L
        (map₂ ((TensorProduct.mk K Y Z).restrictScalars₁₂ R R) M N) := by
  rw [map_map₂]
  exact map₂_assoc (fun x y z ↦ by simp) L M N

/-- The left unitor takes the tensor image with the span of one onto the original submodule. -/
theorem map_map₂_tensorProductMk_lid (L : Submodule R X) :
    (map₂ ((TensorProduct.mk K K X).restrictScalars₁₂ R R) (span R {1}) L).map
      ((TensorProduct.lid K X).toLinearMap.restrictScalars R) = L := by
  rw [map₂_span_singleton_eq_map, ← map_comp]
  convert map_id L using 2
  ext
  simp

/-- The right unitor takes the tensor image with the span of one onto the original submodule. -/
theorem map_map₂_tensorProductMk_rid (L : Submodule R X) :
    (map₂ ((TensorProduct.mk K X K).restrictScalars₁₂ R R) L (span R {1})).map
      ((TensorProduct.rid K X).toLinearMap.restrictScalars R) = L := by
  rw [map₂_span_singleton_eq_map_flip, ← map_comp]
  convert map_id L using 2
  ext
  simp

/-- The symmetry exchanges the two factors of a tensor image. -/
theorem map_map₂_tensorProductMk_comm (L : Submodule R X) (M : Submodule R Y) :
    (map₂ ((TensorProduct.mk K X Y).restrictScalars₁₂ R R) L M).map
      ((TensorProduct.comm K X Y).toLinearMap.restrictScalars R) =
      map₂ ((TensorProduct.mk K Y X).restrictScalars₁₂ R R) M L := by
  rw [map_map₂, ← map₂_flip ((TensorProduct.mk K Y X).restrictScalars₁₂ R R)]
  refine congrArg (fun b ↦ map₂ b L M) ?_
  ext x y
  simp

end Submodule
