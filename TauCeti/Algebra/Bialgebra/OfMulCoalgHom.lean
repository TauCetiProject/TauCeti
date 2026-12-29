/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Bialgebras from coalgebra multiplication

If multiplication is a coalgebra map and the unit is group-like, the algebra and
coalgebra structures form a bialgebra.
-/

public section

open Coalgebra
open scoped TensorProduct

/-- A multiplication coalgebra map with the given product and a group-like unit
make an algebra into a bialgebra with its original coalgebra. The body is exposed so that
the original coalgebra is recovered by definitional equality. -/
@[instance_reducible, expose]
noncomputable def Bialgebra.ofMulCoalgHom {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Coalgebra R A] (μ : A ⊗[R] A →ₗc[R] A)
    (hμ : ∀ a b, μ (a ⊗ₜ[R] b) = a * b) (h : IsGroupLikeElem R (1 : A)) :
    Bialgebra R A :=
  .mk' R A h.counit_eq_one
    (fun {a b} ↦ by
      rw [← hμ, CoalgHomClass.counit_comp_apply, TensorProduct.counit_tmul, smul_eq_mul,
        mul_comm])
    (by rw [h.comul_eq_tmul_self, Algebra.TensorProduct.one_def])
    (fun {a b} ↦ by
      have hm : (μ : A ⊗[R] A →ₗ[R] A) =
          LinearMap.mul' R A :=
        TensorProduct.ext' fun x y ↦ (hμ x y).trans LinearMap.mul'_apply.symm
      rw [← hμ, ← CoalgHomClass.map_comp_comul_apply, TensorProduct.comul_tmul, hm,
        TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq]
      exact (DFunLike.congr_fun
        (LinearMap.mul'_tensor (R := R) (A := A) (B := A))
        (comul a ⊗ₜ[R] comul b)).symm.trans LinearMap.mul'_apply)
