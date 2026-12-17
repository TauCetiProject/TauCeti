/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.TensorProduct.Decomposition

/-!
# Weight spaces of a tensor product of comodules over a monoid algebra

For a monoid `G`, the diagonal coaction makes `V ⊗[R] W` a comodule over `R[G]` when `V` and `W`
are comodules over `R[G]`. This file computes the weight spaces of `V ⊗ W`: the `g`-weight space
is the sum of the spans of pure tensors of weights `h` and `k` with `h * k = g`. For a group `G`,
the sum runs over `h`, with `k = h⁻¹ * g`.

The weight spaces of a comodule over `R[G]` form a `G`-grading of it
(`TauCeti.Comodule.isInternal_weightSpace`). The formula says that this grading is compatible
with tensor products: the grading of `V ⊗ W` is the convolution of the gradings of `V` and `W`.

## Main results

* `TauCeti.Comodule.weightSpace_tensor_eq_iSup_mul`: the `g`-weight space of `V ⊗ W` is the sum
  of the spans of pure tensors of weights `h` and `k` with `h * k = g`.
* `TauCeti.Comodule.weightSpace_tensor_eq_iSup`: for a group `G`, the `g`-weight space of `V ⊗ W`
  is the sum over `h` of the spans of pure tensors of weights `h` and `h⁻¹ * g`.

## Implementation notes

The weight decompositions of `V` and `W` give a decomposition of `V ⊗ W` indexed by pairs of
weights. Grouping its pieces by the product of the two weights gives a decomposition indexed by
`G`. Each of its pieces lies in the weight space of the same weight
(`TauCeti.Comodule.tmul_mem_weightSpace_tensor`), so it is the weight decomposition of `V ⊗ W`.
The proof uses decidable equality on `G`, which it obtains classically.

The construction is the multiplicative form of `TauCeti.InternalGrading.tensorProduct`, which
groups the bidegree pieces of a tensor product by the sum of the degrees. That API is not used
here. Its pieces are a private definition, and its public formula for them,
`TauCeti.InternalGrading.tensorProduct_piece_eq_iSup`, needs a commutative additive group of
degrees. For a noncommutative monoid `G`, the index `Additive G` does not give this formula.

These results are kept out of `TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic`, so that the
imports of their proofs do not enter the dependency closure of that file.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable (R : Type*) (G : Type*) (V : Type*)
variable [CommSemiring R] [AddCommMonoid V] [Module R V]

attribute [local instance] Comodule.tensor

section Monoid

variable [Monoid G] [Comodule R (MonoidAlgebra R G) V]
variable (W : Type*) [AddCommMonoid W] [Module R W] [Comodule R (MonoidAlgebra R G) W]

/-- The `g`-weight space of a tensor product is the sum of the submodules spanned by
pure tensors of weights `h` and `k` with `h * k = g`. -/
theorem weightSpace_tensor_eq_iSup_mul (g : G) :
    weightSpace R G (V ⊗[R] W) g =
      ⨆ (h : G) (k : G) (_ : h * k = g),
        Submodule.map₂ (TensorProduct.mk R V W)
          (weightSpace R G V h) (weightSpace R G W k) := by
  classical
  let P : G → Submodule R (V ⊗[R] W) := fun j ↦
    ⨆ p : G × G, ⨆ _ : p.fst * p.snd = j,
      Submodule.map₂ (TensorProduct.mk R V W)
        (weightSpace R G V p.fst) (weightSpace R G W p.snd)
  have hP : DirectSum.IsInternal P :=
    (DirectSum.IsInternal.tensorProduct (weightSpace R G V) (weightSpace R G W)
      (isInternal_weightSpace R G V) (isInternal_weightSpace R G W)).iSup_fiber
        (fun p ↦ p.fst * p.snd)
  let := hP.chooseDecomposition
  let := (isInternal_weightSpace R G (V ⊗[R] W)).chooseDecomposition
  have hle (j : G) : P j ≤ weightSpace R G (V ⊗[R] W) j := by
    refine iSup_le fun p ↦ iSup_le fun hp ↦ ?_
    rw [← hp]
    exact Submodule.map₂_le.mpr fun _ hv _ hw ↦ tmul_mem_weightSpace_tensor hv hw
  have heq := DirectSum.Decomposition.eq_of_subset P (weightSpace R G (V ⊗[R] W))
    (fun j _ hx ↦ hle j hx)
  rw [← heq]
  simp only [P, iSup_prod]

end Monoid

section Group

variable [Group G] [Comodule R (MonoidAlgebra R G) V]
variable (W : Type*) [AddCommMonoid W] [Module R W] [Comodule R (MonoidAlgebra R G) W]

/-- For a group, the `g`-weight space of a tensor product is the sum over weights `h`
of the submodules spanned by pure tensors of weights `h` and `h⁻¹ * g`. -/
theorem weightSpace_tensor_eq_iSup (g : G) :
    weightSpace R G (V ⊗[R] W) g =
      ⨆ h : G, Submodule.map₂ (TensorProduct.mk R V W)
        (weightSpace R G V h) (weightSpace R G W (h⁻¹ * g)) := by
  rw [weightSpace_tensor_eq_iSup_mul]
  simp only [← eq_inv_mul_iff_mul_eq, iSup_iSup_eq_left]

end Group

end TauCeti.Comodule
