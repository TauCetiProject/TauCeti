/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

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

The weight decompositions of `V` and `W`, reindexed by `Additive G`, are internal gradings
(`TauCeti.InternalGrading`). Their tensor product `TauCeti.InternalGrading.tensorProduct` groups
the pure tensors of weights `h` and `k` by `h * k`. Each of its pieces lies in the weight space of
the same weight (`TauCeti.Comodule.tmul_mem_weightSpace_tensor`), so it is the weight
decomposition of `V ⊗ W`. `TauCeti.InternalGrading.tensorProduct_piece_le_of_add_eq` then bounds
each piece by the displayed sum. The proof uses decidable equality on `G`, which it obtains
classically.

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
  -- The weight gradings, indexed by `Additive G`: degrees add where weights multiply. By
  -- definition, `A.piece p` is `weightSpace R G V p.toMul`.
  let A : InternalGrading R V (Additive G) :=
    ⟨weightSpace R G V ∘ Additive.toMul, (isInternal_weightSpace R G V).comp_equiv _⟩
  let B : InternalGrading R W (Additive G) :=
    ⟨weightSpace R G W ∘ Additive.toMul, (isInternal_weightSpace R G W).comp_equiv _⟩
  let := (A.tensorProduct B).isInternal.chooseDecomposition
  let := (isInternal_weightSpace R G (V ⊗[R] W)).chooseDecomposition
  -- Each piece of the total grading lies in the weight space of the same weight, so the two
  -- decompositions agree.
  have heq := DirectSum.Decomposition.eq_of_subset_shift (A.tensorProduct B).piece
    (weightSpace R G (V ⊗[R] W)) Additive.toMul.injective
    (fun _ _ hx ↦ InternalGrading.tensorProduct_piece_le_of_add_eq A B
      (fun p q hpq _ hv _ hw ↦ by
        rw [← hpq, toMul_add]
        exact tmul_mem_weightSpace_tensor hv hw) hx) (.ofMul g)
  rw [toMul_ofMul] at heq
  rw [← heq]
  refine le_antisymm (InternalGrading.tensorProduct_piece_le_of_add_eq A B
    fun p q hpq v hv w hw ↦ ?_) ?_
  · refine Submodule.mem_iSup_of_mem p.toMul <| Submodule.mem_iSup_of_mem q.toMul <|
      Submodule.mem_iSup_of_mem (by rw [← toMul_add, hpq, toMul_ofMul]) ?_
    exact Submodule.apply_mem_map₂ (TensorProduct.mk R V W) hv hw
  · rw [heq]
    exact iSup_le fun h ↦ iSup₂_le fun k hk ↦
      Submodule.map₂_le.mpr fun _ hv _ hw ↦ hk ▸ tmul_mem_weightSpace_tensor hv hw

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
