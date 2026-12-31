/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Image

/-!
# Reducing one factor of a tensor product modulo an ideal

For an ideal `I` of a commutative ring `R` and `R`-modules `M` and `N`, reducing the factor `N`
modulo `I` reduces the whole tensor product: `M ⊗[R] (N ⧸ I • N) ≃ (M ⊗[R] N) ⧸ I • (M ⊗[R] N)`
(`TensorProduct.tensorQuotSMulTopEquiv`), because the image of `M ⊗[R] I • N` in `M ⊗[R] N` is
`I • (M ⊗[R] N)` (`LinearMap.range_lTensor_subtype_smul_top`). For a principal ideal this is
Mathlib's `QuotSMulTop.tensorQuotSMulTopEquivQuotSMulTop`, and for `N = R` it is
`TensorProduct.tensorQuotEquivQuotSMul`. The isomorphism is compatible with the projections
`N ⧸ I • N → N ⧸ J • N` for `I ≤ J`, so it identifies the `I`-adic towers of reductions.

For an `R`-algebra `S` and `I` the kernel of `R → S`, the map `x ↦ 1 ⊗ x` from `M` to `S ⊗[R] M`
kills `I • M` (`TensorProduct.ker_smul_top_le_ker_mk_one`), so it factors through the reduction of
`M` modulo `I`.
-/

public section

open Submodule

open scoped TensorProduct

namespace TensorProduct

variable {R : Type*} [CommRing R] (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (I : Ideal R)

/-- Reducing the second factor of a tensor product modulo `I` reduces the tensor product:
`M ⊗[R] (N ⧸ I • N) ≃ (M ⊗[R] N) ⧸ I • (M ⊗[R] N)`, sending `m ⊗ [n]` to `[m ⊗ n]`. -/
noncomputable def tensorQuotSMulTopEquiv :
    M ⊗[R] (N ⧸ (I • ⊤ : Submodule R N)) ≃ₗ[R] (M ⊗[R] N) ⧸ (I • ⊤ : Submodule R (M ⊗[R] N)) :=
  tensorQuotientEquiv M (I • ⊤) ≪≫ₗ
    quotEquivOfEq _ _ (by rw [← LinearMap.lTensor_def, LinearMap.range_lTensor_subtype_smul_top])

variable {M N}

@[simp]
theorem tensorQuotSMulTopEquiv_tmul_mk (m : M) (n : N) :
    tensorQuotSMulTopEquiv M N I (m ⊗ₜ Submodule.Quotient.mk n) =
      Submodule.Quotient.mk (m ⊗ₜ n) := by
  rw [tensorQuotSMulTopEquiv, LinearEquiv.trans_apply, tensorQuotientEquiv_apply_mk_tmul,
    quotEquivOfEq_mk]

@[simp]
theorem tensorQuotSMulTopEquiv_symm_mk_tmul (m : M) (n : N) :
    (tensorQuotSMulTopEquiv M N I).symm (Submodule.Quotient.mk (m ⊗ₜ n)) =
      m ⊗ₜ Submodule.Quotient.mk n := by
  rw [LinearEquiv.symm_apply_eq, tensorQuotSMulTopEquiv_tmul_mk]

variable {I}

/-- `tensorQuotSMulTopEquiv` is compatible with the projections `N ⧸ I • N → N ⧸ J • N`. -/
theorem factor_tensorQuotSMulTopEquiv {J : Ideal R} (h : I ≤ J)
    (t : M ⊗[R] (N ⧸ (I • ⊤ : Submodule R N))) :
    factor (smul_mono_left h) (tensorQuotSMulTopEquiv M N I t) =
      tensorQuotSMulTopEquiv M N J ((factor (smul_mono_left h)).lTensor M t) := by
  induction t with
  | tmul m n =>
    obtain ⟨n, rfl⟩ := mkQ_surjective _ n
    simp only [LinearMap.lTensor_tmul, mkQ_apply, tensorQuotSMulTopEquiv_tmul_mk, factor,
      mapQ_apply, LinearMap.id_apply]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- For an `R`-algebra `S` and `I` the kernel of `R → S`, the kernel of `x ↦ 1 ⊗ x` from `M` to
`S ⊗[R] M` contains `I • M`. If `R → S` is surjective, the two are equal
(`TensorProduct.ker_mk_one_of_surjective`). -/
theorem ker_smul_top_le_ker_mk_one {S : Type*} [Semiring S] [Algebra R S] :
    RingHom.ker (algebraMap R S) • (⊤ : Submodule R M) ≤ LinearMap.ker (mk R S M 1) :=
  smul_le.2 fun i hi m _ ↦ by
    rw [LinearMap.mem_ker, mk_apply, ← smul_tmul, ← Algebra.algebraMap_eq_smul_one,
      RingHom.mem_ker.1 hi, zero_tmul]

end TensorProduct
