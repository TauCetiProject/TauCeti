/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import TauCeti.Algebra.Bialgebra.Module.TensorProduct

/-!
# The flip of tensor products of modules over a cocommutative bialgebra

For a cocommutative bialgebra `H` over a commutative semiring `R` and `H`-modules `M` and `N`, the
flip `m ⊗ n ↦ n ⊗ m` is an isomorphism of `H`-modules `M ⊗ N ≃ N ⊗ M`, where `H` acts through its
coproduct. This is the symmetry of the monoidal category of `H`-modules.

Cocommutativity cannot be dropped. Let `H` be the bialgebra of functions on a finite group, whose
modules are graded by the group. The tensor product of nonzero modules concentrated in degrees `g`
and `h` is concentrated in degree `g h`, so for `g h ≠ h g` the flip is not `H`-linear.

## Main definitions

* `TauCeti.BialgebraModule.comm`: the flip.

## Main results

* `TauCeti.BialgebraModule.tensorMap_comm`: the flip is natural.
* `TauCeti.BialgebraModule.comm_tensorAction_of_map_smul`: the flip is linear over any
  bialgebra that acts on both modules through a cocommutative one.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter III.5.
-/

public section

open scoped TensorProduct

namespace TauCeti.BialgebraModule

variable (R H M N : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H] [Coalgebra.IsCocomm R H]
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]
  [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]

omit [Coalgebra.IsCocomm R H] in
private theorem comm_tensorPairAction (t : H ⊗[R] H) (x : M ⊗[R] N) :
    TensorProduct.comm R M N (tensorPairAction R M N t x) =
      tensorPairAction R N M (TensorProduct.comm R H H t) (TensorProduct.comm R M N x) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]
  | tmul a b =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m n => simp

private theorem comm_tensorAction (h : H) (x : M ⊗[R] N) :
    TensorProduct.comm R M N (tensorAction R H M N h x) =
      tensorAction R H N M h (TensorProduct.comm R M N x) := by
  rw [tensorAction_apply, tensorAction_apply, comm_tensorPairAction, Coalgebra.comm_comul]

section Factor

omit [Coalgebra.IsCocomm R H]

variable {R H M N} {K : Type*} [Semiring K] [Bialgebra R K] [Module K M] [IsScalarTower R K M]
  [Module K N] [IsScalarTower R K N] (π : H →ₐc[R] K)

private theorem tensorPairAction_map (hM : ∀ (h : H) (m : M), π h • m = h • m)
    (hN : ∀ (h : H) (n : N), π h • n = h • n) (t : H ⊗[R] H) (x : M ⊗[R] N) :
    tensorPairAction R M N (TensorProduct.map (π : H →ₗ[R] K) (π : H →ₗ[R] K) t) x =
      tensorPairAction R M N t x := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]
  | tmul a b =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m n =>
      rw [TensorProduct.map_tmul, tensorPairAction_tmul, tensorPairAction_tmul]
      exact congrArg₂ (· ⊗ₜ[R] ·) (hM a m) (hN b n)

private theorem tensorAction_map (hM : ∀ (h : H) (m : M), π h • m = h • m)
    (hN : ∀ (h : H) (n : N), π h • n = h • n) (h : H) (x : M ⊗[R] N) :
    tensorAction R K M N (π h) x = tensorAction R H M N h x := by
  have hc : TensorProduct.map (π : H →ₗ[R] K) (π : H →ₗ[R] K) (Coalgebra.comul (R := R) h) =
      Coalgebra.comul (R := R) (π h) := CoalgHomClass.map_comp_comul_apply π h
  rw [tensorAction_apply, tensorAction_apply, ← hc, tensorPairAction_map π hM hN]

/-- The bialgebra `H` need not be cocommutative: the flip of `M ⊗ N` commutes with the action of
`H` whenever `H` acts on `M` and on `N` through a homomorphism to a cocommutative bialgebra `K`. -/
theorem comm_tensorAction_of_map_smul [Coalgebra.IsCocomm R K]
    (hM : ∀ (h : H) (m : M), π h • m = h • m) (hN : ∀ (h : H) (n : N), π h • n = h • n)
    (h : H) (x : M ⊗[R] N) :
    TensorProduct.comm R M N (tensorAction R H M N h x) =
      tensorAction R H N M h (TensorProduct.comm R M N x) := by
  rw [← tensorAction_map π hM hN, ← tensorAction_map π hN hM, comm_tensorAction]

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

variable {M' N' : Type*}
  [AddCommMonoid M'] [Module R M'] [Module H M'] [IsScalarTower R H M']
  [AddCommMonoid N'] [Module R N'] [Module H N'] [IsScalarTower R H N']

/-- The flip is natural: it exchanges `f ⊗ g` and `g ⊗ f`. -/
theorem tensorMap_comm (f : M →ₗ[H] M') (g : N →ₗ[H] N') (x : Tensor R H M N) :
    tensorMap R H g f (comm R H M N x) = comm R H M' N' (tensorMap R H f g x) := by
  induction x using Tensor.inductionOn with
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | htmul m n => simp

end TauCeti.BialgebraModule
