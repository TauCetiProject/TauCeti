/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Reducing one factor of a tensor product modulo an ideal

For an ideal `I` of a commutative ring `R` and `R`-modules `M` and `N`, reducing the factor `N`
modulo `I` reduces the whole tensor product: `M ⊗[R] (N ⧸ I • N) ≃ (M ⊗[R] N) ⧸ I • (M ⊗[R] N)`
(`TensorProduct.tensorQuotSMulTopEquiv`), because the image of `M ⊗[R] I • N` in `M ⊗[R] N` is
`I • (M ⊗[R] N)` (`LinearMap.range_lTensor_subtype_smul_top`). For a principal ideal this is
Mathlib's `QuotSMulTop.tensorQuotSMulTopEquivQuotSMulTop`, and for `N = R` it is
`TensorProduct.tensorQuotEquivQuotSMul`. The isomorphism is compatible with the projections
`N ⧸ I • N → N ⧸ J • N` for `I ≤ J`, so it identifies the `I`-adic towers of reductions.
-/

public section

open Submodule

open scoped TensorProduct

/-- The image of `M ⊗[R] I N` in `M ⊗[R] N` is `I (M ⊗[R] N)`. This is
`LinearMap.range_lTensor_inclusion_smul` for the submodule `⊤` of `N`. -/
theorem LinearMap.range_lTensor_subtype_smul_top {R : Type*} (M N : Type*) [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (I : Ideal R) :
    range ((I • ⊤ : Submodule R N).subtype.lTensor M) = (I • ⊤ : Submodule R (M ⊗[R] N)) := by
  have h : (I • ⊤ : Submodule R N).subtype =
      topEquiv.toLinearMap ∘ₗ inclusion smul_le_right := rfl
  rw [h, lTensor_comp, range_comp, range_lTensor_inclusion_smul, map_smul'', Submodule.map_top,
    range_eq_top.2 (lTensor_surjective M topEquiv.surjective)]

namespace TensorProduct

variable {R : Type*} [CommRing R] (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (I : Ideal R)

/-- Reducing the second factor of a tensor product modulo `I` reduces the tensor product:
`M ⊗[R] (N ⧸ I • N) ≃ (M ⊗[R] N) ⧸ I • (M ⊗[R] N)`, sending `m ⊗ [n]` to `[m ⊗ n]`. -/
noncomputable def tensorQuotSMulTopEquiv :
    M ⊗[R] (N ⧸ (I • ⊤ : Submodule R N)) ≃ₗ[R] (M ⊗[R] N) ⧸ (I • ⊤ : Submodule R (M ⊗[R] N)) :=
  tensorQuotientEquiv M (I • ⊤) ≪≫ₗ
    quotEquivOfEq _ _ (LinearMap.range_lTensor_subtype_smul_top M N I)

variable {M N}

@[simp]
theorem tensorQuotSMulTopEquiv_tmul_mk (m : M) (n : N) :
    tensorQuotSMulTopEquiv M N I (m ⊗ₜ Submodule.Quotient.mk n) =
      Submodule.Quotient.mk (m ⊗ₜ n) :=
  (rfl)

@[simp]
theorem tensorQuotSMulTopEquiv_symm_mk_tmul (m : M) (n : N) :
    (tensorQuotSMulTopEquiv M N I).symm (Submodule.Quotient.mk (m ⊗ₜ n)) =
      m ⊗ₜ Submodule.Quotient.mk n :=
  (rfl)

variable {I}

/-- `tensorQuotSMulTopEquiv` is compatible with the projections `N ⧸ I • N → N ⧸ J • N`. -/
theorem factor_tensorQuotSMulTopEquiv {J : Ideal R} (h : I ≤ J)
    (t : M ⊗[R] (N ⧸ (I • ⊤ : Submodule R N))) :
    factor (smul_mono_left h) (tensorQuotSMulTopEquiv M N I t) =
      tensorQuotSMulTopEquiv M N J ((factor (smul_mono_left h)).lTensor M t) := by
  induction t with
  | tmul m n =>
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ n
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

end TensorProduct
