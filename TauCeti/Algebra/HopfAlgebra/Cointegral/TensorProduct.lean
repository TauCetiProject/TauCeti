/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Products and base change of cointegrals

Let `H` and `K` be coalgebras with a distinguished element `1`. If `φ` and `ψ` are left cointegrals
on `H` and `K`, then `a ⊗ b ↦ φ a * ψ b` is a left cointegral on `H ⊗ K`. For the coordinate rings
of two affine groups this is the invariant linear form of the product group.

A left cointegral on `H` over `R` also extends to a left cointegral on `S ⊗ H` over each commutative
`R`-algebra `S`.

## Main results

* `TauCeti.IsLeftCointegral.tensorProduct`: the product of two left cointegrals.
* `TauCeti.IsLeftCointegral.baseChange`: the base change of a left cointegral.

## References

* M. E. Sweedler, *Integrals for Hopf algebras*, Ann. of Math. 89 (1969), 323-335.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R H K : Type*} [CommSemiring R] [AddCommMonoidWithOne H] [Module R H] [Coalgebra R H]
  [AddCommMonoidWithOne K] [Module R K] [Coalgebra R K]

/-- The product of two left cointegrals is a left cointegral on the tensor product. -/
theorem IsLeftCointegral.tensorProduct {φ : Module.Dual R H} {ψ : Module.Dual R K}
    (hφ : IsLeftCointegral φ) (hψ : IsLeftCointegral ψ) :
    IsLeftCointegral (TensorProduct.dualDistrib R H K (φ ⊗ₜ[R] ψ)) := by
  refine (isLeftCointegral_def _).mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]
  | tmul a b =>
    have h := LinearMap.tensorComponent_dualDistrib_tensorTensorTensorComm φ ψ
      (Coalgebra.comul a) (Coalgebra.comul b)
    rw [hφ.tensorComponent_comul, hψ.tensorComponent_comul, TensorProduct.smul_tmul_smul] at h
    rw [TensorProduct.comul_tmul, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq,
      TensorProduct.dualDistrib_apply, Algebra.TensorProduct.one_def, ← h,
      LinearMap.tensorComponent_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

/-- The base change of a left cointegral is a left cointegral. -/
theorem IsLeftCointegral.baseChange (S : Type*) [CommSemiring S] [Algebra R S]
    {φ : Module.Dual R H} (hφ : IsLeftCointegral φ) :
    IsLeftCointegral (Module.Dual.baseChange S φ) := by
  refine (isLeftCointegral_def _).mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]
  | tmul s h =>
    have key := LinearMap.tensorComponent_distribBaseChange (A := S) φ s (Coalgebra.comul h)
    rw [hφ.tensorComponent_comul, ← Coalgebra.baseChange_comul_tmul, LinearMap.tensorComponent_def,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at key
    rw [key, Module.Dual.baseChange_apply_tmul, smul_assoc, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_smul]

end TauCeti
