/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Order.SupIndep

/-!
# Graded pieces of a tensor product of spanning families

Let `V` and `W` be families of submodules of `M` and `N`, indexed by an additive commutative group,
each with supremum `⊤`, and let `U` be an independent family of submodules of `M ⊗ N` with
`V μ ⊗ W ν ⊆ U (μ + ν)`. Then each `U χ` is the sum over `μ` of the images of the
`V μ ⊗ W (χ - μ)` (`Submodule.eq_iSup_map₂_mk_of_iSupIndep`). These sums lie in the `U χ`, and
together they span `M ⊗ N`, so `iSupIndep.le_iff_eq_of_iSup_eq_top` makes them agree with the
`U χ` term by term. This is the shape of the weight-space and eigenspace decompositions of tensor
products of representations.
-/

public section

namespace Submodule

variable {R M N G : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup G]

/-- **Graded pieces of a tensor product.** Let `V` and `W` be families of submodules of `M` and
`N` with supremum `⊤`, and let `U` be an independent family of submodules of `M ⊗ N` such that the
image of `V μ ⊗ W ν` lies in `U (μ + ν)`. Then `U χ` is the sum over `μ` of the images of the
`V μ ⊗ W (χ - μ)`. -/
theorem eq_iSup_map₂_mk_of_iSupIndep {V : G → Submodule R M} {W : G → Submodule R N}
    {U : G → Submodule R (TensorProduct R M N)} (hV : ⨆ μ, V μ = ⊤) (hW : ⨆ ν, W ν = ⊤)
    (hU : iSupIndep U) (hle : ∀ μ ν, map₂ (TensorProduct.mk R M N) (V μ) (W ν) ≤ U (μ + ν))
    (χ : G) : U χ = ⨆ μ, map₂ (TensorProduct.mk R M N) (V μ) (W (χ - μ)) := by
  refine (congrFun ((hU.le_iff_eq_of_iSup_eq_top (f := fun ξ ↦ ⨆ μ,
    map₂ (TensorProduct.mk R M N) (V μ) (W (ξ - μ))) ?_).1
      fun ξ ↦ iSup_le fun μ ↦ (hle μ (ξ - μ)).trans_eq (by rw [add_sub_cancel])) χ).symm
  rw [eq_top_iff, ← TensorProduct.map₂_mk_top_top_eq_top, ← hV, ← hW, map₂_iSup_left]
  refine iSup_le fun μ ↦ ?_
  rw [map₂_iSup_right]
  exact iSup_le fun ν ↦ le_iSup_of_le (μ + ν) (le_iSup_of_le μ (by rw [add_sub_cancel_left]))

end Submodule
