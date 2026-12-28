/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

/-!
# The total grading of a tensor product of modules over a bialgebra

Let `A` be a bialgebra over a commutative semiring `R`, and let `M` and `N` be `A`-modules with
gradings `G` and `H` by `R`-submodules. The total grading `G.tensorProduct H` of the native tensor
product, transported along `BialgebraModule.tensorEquiv`, is a grading of the `R`-module
`BialgebraModule.Tensor R A M N`. This file describes its pieces by pure tensors, and reduces
statements about the action of an element of `A` on a piece to pure tensors. The action of `A` need
not be compatible with the gradings.

## Main results

* `TauCeti.BialgebraModule.tmul_mem_map_tensorProduct_piece`: `M_p ⊗ N_q ⊆ (M ⊗ N)_(p + q)`.
* `TauCeti.BialgebraModule.map_tensorProduct_piece_le_of_add_eq`: a submodule contains `(M ⊗ N)_n`
  if it contains the pure tensors of homogeneous elements whose degrees have the sum `n`.
* `TauCeti.BialgebraModule.smul_mem_of_mem_map_tensorProduct_piece`,
  `TauCeti.BialgebraModule.smul_eq_smul_of_mem_map_tensorProduct_piece`: to show that `a ∈ A` maps
  `(M ⊗ N)_n` into a submodule, or acts on it by a scalar, it is enough to consider these tensors.
-/

public section

open scoped TensorProduct

namespace TauCeti.BialgebraModule

variable {R A M N ι : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
  [DecidableEq ι] [Add ι] {G : InternalGrading R M ι} {H : InternalGrading R N ι}

/-- A pure tensor of elements of degrees `p` and `q` is homogeneous of degree `p + q` in the total
grading. -/
theorem tmul_mem_map_tensorProduct_piece {p q : ι} {x : M} {y : N} (hx : x ∈ G.piece p)
    (hy : y ∈ H.piece q) :
    tmul R A x y ∈ ((G.tensorProduct H).map (tensorEquiv R A M N).symm).piece (p + q) := by
  rw [InternalGrading.mem_map_piece_iff, LinearEquiv.symm_symm, tensorEquiv_tmul]
  exact InternalGrading.tmul_mem_tensorProduct G H hx hy

/-- A submodule contains the piece of degree `n` of the total grading if it contains the pure
tensors of homogeneous elements whose degrees have the sum `n`. -/
theorem map_tensorProduct_piece_le_of_add_eq {n : ι} {C : Submodule R (Tensor R A M N)}
    (h : ∀ p q, p + q = n → ∀ x ∈ G.piece p, ∀ y ∈ H.piece q, tmul R A x y ∈ C) :
    ((G.tensorProduct H).map (tensorEquiv R A M N).symm).piece n ≤ C := by
  rw [InternalGrading.map_piece, Submodule.map_le_iff_le_comap]
  exact InternalGrading.tensorProduct_piece_le_of_add_eq G H fun p q hpq x hx y hy => by
    simpa using h p q hpq x hx y hy

/-- If `a` maps the pure tensors of homogeneous elements whose degrees have the sum `n` into a
submodule `C`, then it maps the piece of degree `n` of the total grading into `C`. -/
theorem smul_mem_of_mem_map_tensorProduct_piece {n : ι} {a : A} {C : Submodule R (Tensor R A M N)}
    (h : ∀ p q, p + q = n → ∀ x ∈ G.piece p, ∀ y ∈ H.piece q, a • tmul R A x y ∈ C)
    {z : Tensor R A M N}
    (hz : z ∈ ((G.tensorProduct H).map (tensorEquiv R A M N).symm).piece n) : a • z ∈ C := by
  simpa using map_tensorProduct_piece_le_of_add_eq
    (C := C.comap (Algebra.lsmul R R (Tensor R A M N) a))
    (fun p q hpq x hx y hy => by simpa using h p q hpq x hx y hy) hz

/-- If `a` acts by the scalar `c` on the pure tensors of homogeneous elements whose degrees have the
sum `n`, then it acts by `c` on the piece of degree `n` of the total grading. -/
theorem smul_eq_smul_of_mem_map_tensorProduct_piece {n : ι} {a : A} {c : R}
    (h : ∀ p q, p + q = n → ∀ x ∈ G.piece p, ∀ y ∈ H.piece q, a • tmul R A x y = c • tmul R A x y)
    {z : Tensor R A M N}
    (hz : z ∈ ((G.tensorProduct H).map (tensorEquiv R A M N).symm).piece n) : a • z = c • z := by
  simpa using map_tensorProduct_piece_le_of_add_eq
    (C := LinearMap.eqLocus (Algebra.lsmul R R (Tensor R A M N) a) (LinearMap.lsmul R _ c))
    (fun p q hpq x hx y hy => by simpa using h p q hpq x hx y hy) hz

end TauCeti.BialgebraModule
