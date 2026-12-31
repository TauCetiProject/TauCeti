/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

For internal direct sum decompositions `M = ⨁ μ, V μ` and `N = ⨁ ν, W ν` over a nontrivial
commutative ring, indexed by an additive group, with finite free pieces, the sum over `μ` of the
images of the `V μ ⊗ W (χ - μ)` has `finrank` equal to `∑ᶠ μ, finrank (V μ) * finrank (W (χ - μ))`
(`DirectSum.IsInternal.finrank_iSup_map₂_mk_eq_finsum`). No domain is needed here, because
`V μ ⊗ W ν → M ⊗ N` is injective for direct summands. Over a field this is the dimension count
behind the weight multiplicities of tensor products of weight modules.
-/

public section

open Module
open scoped TensorProduct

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

end Submodule

/-- **Rank of a graded piece of a tensor product.** For internal direct sum decompositions `V` of
`M` and `W` of `N` over a nontrivial commutative ring, indexed by an additive group and with finite
free pieces, the sum over `μ` of the images of the `V μ ⊗ W (χ - μ)` has `finrank` equal to
`∑ᶠ μ, finrank (V μ) * finrank (W (χ - μ))`. If infinitely many terms are nonzero, both sides are
zero. -/
theorem DirectSum.IsInternal.finrank_iSup_map₂_mk_eq_finsum {R M N G : Type*} [CommRing R]
    [Nontrivial R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddGroup G]
    [DecidableEq G] {V : G → Submodule R M} {W : G → Submodule R N}
    (hV : DirectSum.IsInternal V) (hW : DirectSum.IsInternal W)
    [∀ μ, Module.Free R (V μ)] [∀ μ, Module.Finite R (V μ)]
    [∀ ν, Module.Free R (W ν)] [∀ ν, Module.Finite R (W ν)] (χ : G) :
    finrank R ↥(⨆ μ, Submodule.map₂ (TensorProduct.mk R M N) (V μ) (W (χ - μ))) =
      ∑ᶠ μ, finrank R (V μ) * finrank R (W (χ - μ)) := by
  let _ := hV.chooseDecomposition
  let _ := hW.chooseDecomposition
  -- The summand inclusions are split, so each image is isomorphic to `V μ ⊗ W (χ - μ)`.
  let e (μ : G) : V μ ⊗[R] W (χ - μ) ≃ₗ[R]
      Submodule.map₂ (TensorProduct.mk R M N) (V μ) (W (χ - μ)) :=
    (LinearEquiv.ofInjective _ (TauCeti.DirectSum.mapIncl_injective V W μ (χ - μ))).trans
      (LinearEquiv.ofEq _ _ (TensorProduct.range_mapIncl _ _))
  have (μ : G) : Module.Free R (Submodule.map₂ (TensorProduct.mk R M N) (V μ) (W (χ - μ))) :=
    .of_equiv (e μ)
  -- The images are among the summands of the decomposition of `M ⊗ N` indexed by pairs.
  have hind : iSupIndep fun μ ↦ Submodule.map₂ (TensorProduct.mk R M N) (V μ) (W (χ - μ)) :=
    (DirectSum.IsInternal.tensorProduct V W hV hW).submodule_iSupIndep.comp
      (f := fun μ ↦ (μ, χ - μ)) fun _ _ h ↦ congrArg Prod.fst h
  rw [TauCeti.finrank_iSup_eq_finsum_finrank_of_iSupIndep hind]
  exact finsum_congr fun μ ↦ by rw [← (e μ).finrank_eq, Module.finrank_tensorProduct]
