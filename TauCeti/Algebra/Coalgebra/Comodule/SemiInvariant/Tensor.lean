/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Tensor.Product
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Functional

/-!
# Semi-invariants of a tensor product of comodules

Let `C` be a bialgebra over a commutative semiring `R` and let `f : C → D` be a homomorphism of
algebras. Let `M` and `N` be `C`-comodules. If `m` and `n` are semi-invariant vectors of `M` and `N`
with weights `g` and `g'`, then `m ⊗ n` is a semi-invariant vector of `M ⊗ N` with weight `g * g'`.
The same holds for semi-invariant functionals.

## Main declarations

* `LinearMap.tmul_mem_semiInvariants`: the tensor product of two semi-invariant vectors.
* `LinearMap.dualDistrib_tmul_mem_semiInvariantFunctionals`: the tensor product of two
  semi-invariant functionals.
-/

public section

open TauCeti TauCeti.Comodule
open scoped TensorProduct

namespace LinearMap

variable {R C D M N : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C] [Semiring D]
  [Algebra R D] [AddCommMonoid M] [Module R M] [Comodule R C M] [AddCommMonoid N] [Module R N]
  [Comodule R C N] {f : C →ₐ[R] D} {g g' : D}

-- The diagonal coaction on `M ⊗ N` is not a global instance; see `TauCeti.Comodule.tensor`.
attribute [local instance] tensor

/-- The tensor product of semi-invariant vectors of weights `g` and `g'` is semi-invariant of weight
`g * g'`. -/
theorem tmul_mem_semiInvariants {m : M} {n : N} (hm : m ∈ f.toLinearMap.semiInvariants g M)
    (hn : n ∈ f.toLinearMap.semiInvariants g' N) :
    m ⊗ₜ[R] n ∈ f.toLinearMap.semiInvariants (g * g') (M ⊗[R] N) := by
  rw [mem_semiInvariants] at hm hn ⊢
  rw [tensor_coact, tensorCoact_tmul, ← comp_apply, lTensor_comp_tensorCombine, comp_apply,
    TensorProduct.map_tmul, hm, hn, tensorCombine_tmul_tmul]

/-- The tensor product of semi-invariant functionals of weights `g` and `g'` is semi-invariant of
weight `g * g'`. -/
theorem dualDistrib_tmul_mem_semiInvariantFunctionals {φ : Module.Dual R M} {ψ : Module.Dual R N}
    (hφ : φ ∈ f.toLinearMap.semiInvariantFunctionals g M)
    (hψ : ψ ∈ f.toLinearMap.semiInvariantFunctionals g' N) :
    TensorProduct.dualDistrib R M N (φ ⊗ₜ[R] ψ) ∈
      f.toLinearMap.semiInvariantFunctionals (g * g') (M ⊗[R] N) := by
  rw [mem_semiInvariantFunctionals] at hφ hψ ⊢
  intro x
  induction x with
  | add x y hx hy => simp only [matrixCoefficient_add, map_add, add_smul, hx, hy]
  | tmul m n =>
    rw [matrixCoefficient_tensor, AlgHom.toLinearMap_apply, map_mul]
    refine (congrArg₂ (· * ·) (hφ m) (hψ n)).trans ?_
    rw [smul_mul_smul_comm, TensorProduct.dualDistrib_apply]

end LinearMap
