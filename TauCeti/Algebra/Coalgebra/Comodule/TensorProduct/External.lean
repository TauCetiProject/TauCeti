/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct

/-!
# Multiplication of the coefficients of an external tensor product

For two comodules over a bialgebra, multiplication of the two coefficient factors
turns the external tensor coaction into the tensor coaction.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

open TensorProduct

universe u v x y

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
  {M : Type x} {N : Type y} [AddCommMonoid M] [Module R M] [Comodule R H M]
  [AddCommMonoid N] [Module R N] [Comodule R H N]

/-- The diagonal tensor coaction is the external tensor coaction followed by multiplication
of the two coefficient factors. -/
theorem lTensor_mulCoalgHom_comp_externalCoact :
    (Bialgebra.mulCoalgHom R H).toLinearMap.lTensor (M ⊗[R] N) ∘ₗ
      externalCoact (R := R) (B := H) (C := H) (M := M) (N := N) =
        tensorCoact (R := R) (C := H) (M := M) (N := N) := by
  apply TensorProduct.ext'
  intro m n
  simp only [LinearMap.comp_apply, externalCoact_tmul, tensorCoact_tmul]
  induction coact (R := R) (C := H) m using TensorProduct.inductionOn with
  | add y z hy hz => simp only [add_tmul, map_add, hy, hz]
  | tmul m h =>
    induction coact (R := R) (C := H) n using TensorProduct.inductionOn with
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul n k =>
      simp [TensorProduct.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
        tensorCombine_tmul_tmul]

end TauCeti.Comodule
