/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Casimir.Operator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Signed

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Casimir.HighestWeight

/-!
# The quantum Casimir operator on signed modules

Let `U = QuantizedEnvelopingAlgebra D q` with `q` generic, let `σ` be a character of `Y` with values
in `{±1}`, and let `M` be a signed `U`-module of sign `σ` on which the positive half acts locally
finitely. Let `φ : X → ℤ` satisfy `φ(λ) - φ(λ - αᵢ) = 2⟨λ, dᵢhᵢ⟩` for all `λ` and `i`. The quantum
Casimir operator `Ω` for `φ` is defined on type-1 weight modules on which the positive half acts
locally finitely. The twist of `M` by `σ` is one, and `Ω` on this twist, regarded as an operator on
`M`, is the operator `Ω^σ = Ω ∘ τ_σ`:

`Ω^σ v = q^(φ(λ)) ∑_γ τ_σ(Ω_γ) v` for `v` in the signed weight space `M_(λ,σ)`.

It commutes with `U`. On a vector of `M_(λ,σ)` killed by every `Eᵢ`, and on all of `k_σ ⊗ V(λ)`, it
is `q^(φ(λ))`, as `Ω` is on `V(λ)`. The Cartan datum is of any symmetrizable type.

## Main definitions

All names are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

* `signedCasimirOperator`: the operator `Ω^σ`, as a `U`-linear map.

## Main results

* `signedCasimirOperator_apply_of_mem`: the formula for `Ω^σ` on `M_(λ,σ)`.
* `signedCasimirOperator_apply_of_forall_e_smul_eq_zero`: `Ω^σ v = q^(φ(λ)) v` for `v` in `M_(λ,σ)`
  killed by every `Eᵢ`.
* `signedCasimirOperator_map`: `Ω^σ` commutes with `U`-linear maps between signed modules of sign
  `σ` on which the positive half acts locally finitely.
* `signedCasimirOperator_toSignTwist`: on the twist by `σ` of a type-1 weight module on which the
  positive half acts locally finitely, `Ω^σ` is `Ω`.
* `signedCasimirOperator_signTwist_irreducibleIntegrable_apply`,
  `signedCasimirOperator_tensor_irreducibleIntegrable_apply`: `Ω^σ` is `q^(φ(λ))` on
  `k_σ ⊗ V(λ)`, realized as the sign twist of `V(λ)` and as the tensor product.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197, Remark 2.2.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §6.1.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {σ : Multiplicative Y →* ℤˣ}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-! ### The operator -/

section Operator

variable (hq : IsGenericQuantumParameter q) (hM : IsSignedWeightModule D q M σ)
  (hfin : IsPositiveLocallyFinite D q M) {φ : X → ℤ} (hφ : D.IsCasimirExponent φ)

/-- The **quantum Casimir operator on a signed module** `M` of sign `σ`: the operator
`Ω^σ = Ω ∘ τ_σ`, which is the quantum Casimir operator of the twist of `M` by `σ`. -/
noncomputable def signedCasimirOperator : M →ₗ[QuantizedEnvelopingAlgebra D q] M :=
  (ofSignTwist D q σ M).conjRingEquiv <| casimirOperator hq
    ((isTypeOneWeightModule_signTwist_iff D q).mpr hM)
      (isPositiveLocallyFinite_signTwist_iff.mpr hfin) hφ

/-- In the twist of `M` by `σ`, the operator `Ω^σ` is the quantum Casimir operator. -/
theorem toSignTwist_signedCasimirOperator (m : M) :
    toSignTwist D q σ M (signedCasimirOperator hq hM hfin hφ m) =
      casimirOperator hq ((isTypeOneWeightModule_signTwist_iff D q).mpr hM)
        (isPositiveLocallyFinite_signTwist_iff.mpr hfin) hφ (toSignTwist D q σ M m) := by
  simp [signedCasimirOperator]

/-- `Ω^σ v = q^(φ(λ)) ∑_γ τ_σ(Ω_γ) v` for `v` in the signed weight space `M_(λ,σ)`. -/
theorem signedCasimirOperator_apply_of_mem {lam : X} {m : M}
    (hm : m ∈ signedWeightSpace D q M σ lam) :
    signedCasimirOperator hq hM hfin hφ m = q ^ φ lam • ∑ᶠ γ, signTwist D q σ
      (casimirComponent hq.ne_zero (hq.pow_symmetrizer_sq_ne_one (D := D)) γ) • m := by
  have hm' : toSignTwist D q σ M m ∈ weightSpace D q (SignTwist D q σ M) lam := by
    rwa [← signedWeightSpace_one, toSignTwist_mem_signedWeightSpace_iff, mul_one]
  apply (toSignTwist D q σ M).injective
  rw [toSignTwist_signedCasimirOperator, casimirOperator_apply_of_mem _ _ _ _ hm', map_smul]
  simp only [smul_toSignTwist]
  exact congrArg _ ((toSignTwist D q σ M).toAddEquiv.map_finsum _).symm

/-- On a vector of the signed weight space `M_(λ,σ)` killed by every `Eᵢ`, the operator `Ω^σ` is
`q^(φ(λ))`. -/
theorem signedCasimirOperator_apply_of_forall_e_smul_eq_zero {lam : X} {m : M}
    (hm : m ∈ signedWeightSpace D q M σ lam) (he : ∀ i, e D q i • m = 0) :
    signedCasimirOperator hq hM hfin hφ m = q ^ φ lam • m := by
  apply (toSignTwist D q σ M).injective
  rw [toSignTwist_signedCasimirOperator, map_smul]
  refine casimirOperator_apply_of_forall_e_smul_eq_zero _ _ _ _ ?_ fun i => by simp [he]
  rwa [← signedWeightSpace_one, toSignTwist_mem_signedWeightSpace_iff, mul_one]

/-- The operators `Ω^σ` for one `φ` commute with the `U`-linear maps between signed modules of sign
`σ` on which the positive half acts locally finitely. -/
theorem signedCasimirOperator_map {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    (hN : IsSignedWeightModule D q N σ) (hfinN : IsPositiveLocallyFinite D q N)
    (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) (m : M) :
    signedCasimirOperator hq hN hfinN hφ (g m) = g (signedCasimirOperator hq hM hfin hφ m) := by
  let g' := (ofSignTwist D q σ M).symm.arrowCongrAddEquiv (ofSignTwist D q σ N).symm g
  have hg (m : M) : g' (toSignTwist D q σ M m) = toSignTwist D q σ N (g m) := by simp [g']
  apply (toSignTwist D q σ N).injective
  rw [toSignTwist_signedCasimirOperator, ← hg, ← hg, toSignTwist_signedCasimirOperator]
  exact casimirOperator_map hq _ _ hφ _ _ g' _

end Operator

section TypeOne

variable (hq : IsGenericQuantumParameter q) {φ : X → ℤ} (hφ : D.IsCasimirExponent φ)

/-- On the twist by `σ` of a type-1 weight module `M`, `Ω^σ` is the quantum Casimir operator `Ω` of
`M`. The hypotheses are on the twist; those on `M` follow. -/
theorem signedCasimirOperator_toSignTwist (hM : IsSignedWeightModule D q (SignTwist D q σ M) σ)
    (hfin : IsPositiveLocallyFinite D q (SignTwist D q σ M)) (m : M) :
    signedCasimirOperator hq hM hfin hφ (toSignTwist D q σ M m) =
      toSignTwist D q σ M (casimirOperator hq ((isSignedWeightModule_signTwist_self_iff D q).mp hM)
        (isPositiveLocallyFinite_signTwist_iff.mp hfin) hφ m) := by
  -- The double twist of `M` is `M`, and `Ω` commutes with this isomorphism.
  let g := (ofSignTwist D q σ (SignTwist D q σ M)).trans (ofSignTwist D q σ M)
  have h := casimirOperator_map hq ((isTypeOneWeightModule_signTwist_iff D q).mpr hM)
    (isPositiveLocallyFinite_signTwist_iff.mpr hfin) hφ
    ((isSignedWeightModule_signTwist_self_iff D q).mp hM)
    (isPositiveLocallyFinite_signTwist_iff.mp hfin) g.toLinearMap
    (toSignTwist D q σ _ (toSignTwist D q σ M m))
  rw [← toSignTwist_signedCasimirOperator hq hM hfin hφ] at h
  apply (ofSignTwist D q σ M).injective
  simpa [g] using h.symm

variable {lam : X}

/-- **The scalar of `Ω^σ` on `k_σ ⊗ V(λ)`**: on the twist of `V(λ)` by `σ`, the operator `Ω^σ` is
`q^(φ(λ))`. If `λ` is not dominant, the module is zero. -/
@[simp]
theorem signedCasimirOperator_signTwist_irreducibleIntegrable_apply
    (hM : IsSignedWeightModule D q (SignTwist D q σ (IrreducibleIntegrable D q lam)) σ)
    (hfin : IsPositiveLocallyFinite D q (SignTwist D q σ (IrreducibleIntegrable D q lam)))
    (m : SignTwist D q σ (IrreducibleIntegrable D q lam)) :
    signedCasimirOperator hq hM hfin hφ m = q ^ φ lam • m := by
  obtain ⟨m, rfl⟩ := (toSignTwist D q σ _).surjective m
  rw [signedCasimirOperator_toSignTwist, casimirOperator_irreducibleIntegrable_apply, map_smul]

/-- On the tensor product `k_σ ⊗ V(λ)`, the operator `Ω^σ` is `q^(φ(λ))`. -/
@[simp]
theorem signedCasimirOperator_tensor_irreducibleIntegrable_apply
    (hM : IsSignedWeightModule D q (BialgebraModule.Tensor K (QuantizedEnvelopingAlgebra D q)
      (SignModule D q σ) (IrreducibleIntegrable D q lam)) σ)
    (hfin : IsPositiveLocallyFinite D q (BialgebraModule.Tensor K (QuantizedEnvelopingAlgebra D q)
      (SignModule D q σ) (IrreducibleIntegrable D q lam)))
    (m : BialgebraModule.Tensor K (QuantizedEnvelopingAlgebra D q)
      (SignModule D q σ) (IrreducibleIntegrable D q lam)) :
    signedCasimirOperator hq hM hfin hφ m = q ^ φ lam • m := by
  let g := signTwistTensorEquiv D q σ (IrreducibleIntegrable D q lam)
  apply g.injective
  have h := signedCasimirOperator_map hq hM hfin hφ
    (hM.of_surjective g.toLinearMap g.surjective) (hfin.of_surjective g.toLinearMap g.surjective)
    g.toLinearMap m
  rw [signedCasimirOperator_signTwist_irreducibleIntegrable_apply] at h
  exact h.symm.trans ((g.restrictScalars K).map_smul _ _).symm

end TypeOne

end TauCeti.QuantizedEnvelopingAlgebra
