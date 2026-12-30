/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.Domain
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.RingTheory.Finiteness.Bilinear

/-!
# The rank of a tensor product of submodules

Over an integral domain, the image `Submodule.map₂ (TensorProduct.mk R M N) P Q` of the pure
tensors of two free submodules `P` and `Q` has `finrank` the product of their `finrank`s
(`Submodule.finrank_map₂_tensorProductMk`). It is the image of `P ⊗ Q → M ⊗ N`, which is injective
because free modules are flat and `R` is a domain
(`TensorProduct.map_injective_of_flat_flat_of_isDomain`). Over a field every subspace is free, so
this computes the dimension of the tensor product of any two subspaces.

Over a field, let `U` and `V` be internal decompositions of `M` and `N` into finite-dimensional
subspaces. Then the images of the `U i ⊗ V j` in `M ⊗ N` are independent, so for a map `g` of the
index types, the sum of the images of the `U i ⊗ V (g i)` has dimension the sum of the
`dim U i · dim V (g i)` (`Submodule.finrank_iSup_map₂_tensorProductMk`). For `U` and `V` indexed by
an additive group and `g a = c - a`, this is the dimension of the degree `c` piece of a tensor
product of graded vector spaces.
-/

public section

open Module

namespace Submodule

/-- Over an integral domain, the submodule spanned by the pure tensors of two free submodules has
`finrank` the product of their `finrank`s. Over a field this is the dimension of the tensor product
of any two subspaces. -/
@[simp]
theorem finrank_map₂_tensorProductMk {R M N : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : Submodule R M) (Q : Submodule R N)
    [Module.Free R P] [Module.Free R Q] :
    finrank R (map₂ (TensorProduct.mk R M N) P Q) = finrank R P * finrank R Q := by
  rw [← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (TensorProduct.map_injective_of_flat_flat_of_isDomain
      P.subtype Q.subtype P.subtype_injective Q.subtype_injective),
    Module.finrank_tensorProduct]

/-- **Dimensions of the pieces of a tensor product of decomposed vector spaces.** Let `U` and `V`
be independent families of finite-dimensional subspaces spanning `M` and `N`. For a map `g` of the
index types, the sum of the images of the `U i ⊗ V (g i)` in `M ⊗ N` has dimension
`∑ᶠ i, dim U i · dim V (g i)`. If infinitely many terms are nonzero, then the sum is
infinite-dimensional and both sides are zero. -/
theorem finrank_iSup_map₂_tensorProductMk {K M N ι κ : Type*} [Field K] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] {U : ι → Submodule K M} {V : κ → Submodule K N}
    (hU : iSupIndep U) (hU' : ⨆ i, U i = ⊤) (hV : iSupIndep V) (hV' : ⨆ j, V j = ⊤)
    [∀ i, Module.Finite K (U i)] [∀ j, Module.Finite K (V j)] (g : ι → κ) :
    finrank K ↥(⨆ i, map₂ (TensorProduct.mk K M N) (U i) (V (g i))) =
      ∑ᶠ i, finrank K (U i) * finrank K (V (g i)) := by
  classical
  have hind : iSupIndep fun i ↦ map₂ (TensorProduct.mk K M N) (U i) (V (g i)) :=
    (DirectSum.IsInternal.tensorProduct _ _
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hU hU')
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hV hV')).submodule_iSupIndep.comp
        (f := fun i ↦ (i, g i)) fun _ _ h ↦ congrArg Prod.fst h
  exact (TauCeti.finrank_iSup_eq_finsum_finrank_of_iSupIndep hind).trans
    (finsum_congr fun i ↦ finrank_map₂_tensorProductMk _ _)

end Submodule
