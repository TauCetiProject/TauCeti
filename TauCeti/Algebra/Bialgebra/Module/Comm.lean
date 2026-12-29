/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.Restrict

/-!
# The flip of tensor products of modules over a cocommutative bialgebra

For a cocommutative bialgebra `H` over a commutative semiring `R` and `H`-modules `M` and `N`, the
flip `m ⊗ n ↦ n ⊗ m` is an isomorphism of `H`-modules `M ⊗ N ≃ N ⊗ M`, where `H` acts through its
coproduct. This is the symmetry of the monoidal category of `H`-modules.

Cocommutativity cannot be dropped. Over a field, let `H` be the bialgebra of functions on a finite
group, whose modules are graded by the group. The tensor product of nonzero modules concentrated in
degrees `g` and `h` is nonzero and concentrated in degree `g h`, so for `g h ≠ h g` the flip is not
`H`-linear.

## Main definitions

* `TauCeti.BialgebraModule.comm`: the flip.

## Main results

* `TauCeti.BialgebraModule.tensorMap_comm`: the flip is natural.
* `CoalgHom.comm_tensorAction_of_map_smul`: the flip is linear over any bialgebra that acts on both
  modules through a coalgebra map to a cocommutative one.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter III.5.
-/

public section

open scoped TensorProduct

namespace TauCeti.BialgebraModule

variable (R H M N : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H] [Coalgebra.IsCocomm R H]
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]
  [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]

private theorem comm_tensorAction (h : H) (x : M ⊗[R] N) :
    TensorProduct.comm R M N (tensorAction R H M N h x) =
      tensorAction R H N M h (TensorProduct.comm R M N x) := by
  rw [tensorAction_apply, tensorAction_apply, comm_tensorPairAction, Coalgebra.comm_comul]

section Factor

omit [Coalgebra.IsCocomm R H]

variable {R H M N} {K : Type*} [Semiring K] [Bialgebra R K] [Module K M] [IsScalarTower R K M]
  [Module K N] [IsScalarTower R K N] (π : H →ₗc[R] K)

/-- The bialgebra `H` need not be cocommutative: the flip of `M ⊗ N` commutes with the action of
`H` whenever `H` acts on `M` and on `N` through a coalgebra map `π` to a cocommutative bialgebra
`K`. The map `π` need not be multiplicative. -/
theorem _root_.CoalgHom.comm_tensorAction_of_map_smul [Coalgebra.IsCocomm R K]
    (hM : ∀ (h : H) (m : M), π h • m = h • m) (hN : ∀ (h : H) (n : N), π h • n = h • n)
    (h : H) (x : M ⊗[R] N) :
    TensorProduct.comm R M N (tensorAction R H M N h x) =
      tensorAction R H N M h (TensorProduct.comm R M N x) := by
  rw [← π.tensorAction_map hM hN, ← π.tensorAction_map hN hM, comm_tensorAction]

end Factor

/-- **The flip `M ⊗ N ≃ N ⊗ M`** of modules over a cocommutative bialgebra `H`, which acts through
its coproduct. -/
noncomputable def comm : Tensor R H M N ≃ₗ[H] Tensor R H N M where
  __ := (tensorEquiv R H M N).trans
    ((TensorProduct.comm R M N).trans (tensorEquiv R H N M).symm)
  map_smul' h x := (tensorEquiv R H N M).injective <| by
    simpa using comm_tensorAction R H M N h (tensorEquiv R H M N x)

/-- Underneath, the flip is the flip of native tensor products. -/
@[simp]
theorem tensorEquiv_comm (x : Tensor R H M N) :
    tensorEquiv R H N M (comm R H M N x) = TensorProduct.comm R M N (tensorEquiv R H M N x) :=
  (tensorEquiv R H N M).apply_symm_apply _

variable {M N}

/-- The flip exchanges the factors of a pure tensor. -/
@[simp]
theorem comm_tmul (m : M) (n : N) : comm R H M N (tmul R H m n) = tmul R H n m :=
  (tensorEquiv R H N M).injective (by simp)

variable (M N) in
/-- The inverse of the flip of `M ⊗ N` is the flip of `N ⊗ M`. -/
@[simp]
theorem comm_symm : (comm R H M N).symm = comm R H N M := by
  refine LinearEquiv.toLinearMap_injective (Tensor.ext fun n m => ?_)
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq,
    comm_tmul, comm_tmul]

/-- Flipping twice is the identity. -/
@[simp]
theorem comm_comm (x : Tensor R H M N) : comm R H N M (comm R H M N x) = x := by
  rw [← comm_symm R H M N, LinearEquiv.symm_apply_apply]

variable {M' N' : Type*}
  [AddCommMonoid M'] [Module R M'] [Module H M'] [IsScalarTower R H M']
  [AddCommMonoid N'] [Module R N'] [Module H N'] [IsScalarTower R H N']

/-- The flip is natural: it exchanges `f ⊗ g` and `g ⊗ f`. -/
theorem tensorMap_comm (f : M →ₗ[H] M') (g : N →ₗ[H] N') (x : Tensor R H M N) :
    tensorMap R H g f (comm R H M N x) = comm R H M' N' (tensorMap R H f g x) := by
  apply (tensorEquiv R H N' M').injective
  simp only [tensorEquiv_tensorMap, tensorEquiv_comm, TensorProduct.map_comm]

end TauCeti.BialgebraModule
