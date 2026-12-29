/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Casimir.Operator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Signed

import TauCeti.Algebra.Ring.Int.Units.MonoidHom
import TauCeti.LinearAlgebra.Submodule.EqOn
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Casimir.HighestWeight

/-!
# The quantum Casimir operator on signed modules

Let `U = QuantizedEnvelopingAlgebra D q` with `q` generic, let `σ` be a character of `Y` with values
in `{±1}`, and let `M` be a signed `U`-module of sign `σ` on which the positive half acts locally
finitely. The quantum Casimir operator `Ω` is defined on type-1 weight modules. The twist of `M` by
`σ` is one, and `Ω` on this twist, regarded as an operator on `M`, is the operator `Ω^σ = Ω ∘ τ_σ`:

`Ω^σ v = q^(φ(λ)) ∑_γ τ_σ(Ω_γ) v` for `v` in the signed weight space `M_(λ,σ)`.

It commutes with `U`. On a vector of `M_(λ,σ)` killed by every `Eᵢ`, and on all of `k_σ ⊗ V(λ)`, it
is `q^(φ(λ))`, as `Ω` is on `V(λ)`. The Cartan datum is of any symmetrizable type.

## Main definitions

All names are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

* `signedCasimirOperator`: the operator `Ω^σ`, as a `U`-linear map.

## Main results

* `isPositiveLocallyFinite_signTwist_iff`: the sign twist preserves local finiteness of the positive
  half.
* `signedCasimirOperator_apply_of_mem`: the formula for `Ω^σ` on `M_(λ,σ)`.
* `signedCasimirOperator_apply_of_forall_e_smul_eq_zero`: `Ω^σ v = q^(φ(λ)) v` for `v` in `M_(λ,σ)`
  killed by every `Eᵢ`.
* `signedCasimirOperator_map`: `Ω^σ` commutes with `U`-linear maps between signed modules.
* `signedCasimirOperator_toSignTwist`: on the twist by `σ` of a type-1 weight module, `Ω^σ` is `Ω`.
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

/-! ### Local finiteness of the positive half -/

/-- `τ_σ` multiplies each `E`-word by a scalar. -/
private theorem exists_signTwist_list_prod_e (σ : Multiplicative Y →* ℤˣ) (w : List ι) :
    ∃ c : K, signTwist D q σ (w.map (e D q)).prod = c • (w.map (e D q)).prod := by
  induction w with
  | nil => exact ⟨1, by simp⟩
  | cons i w ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K) * c, by
      rw [List.map_cons, List.prod_cons, map_mul, signTwist_e, hc, smul_mul_smul_comm]⟩

omit [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
/-- The positive half acts locally finitely on the sign twist of a module on which it acts locally
finitely. -/
private theorem IsPositiveLocallyFinite.signTwist (σ : Multiplicative Y →* ℤˣ)
    (h : IsPositiveLocallyFinite D q M) : IsPositiveLocallyFinite D q (SignTwist D q σ M) := by
  -- `K` acts on `M` through `U`.
  let := Module.compHom M (algebraMap K (QuantizedEnvelopingAlgebra D q))
  have : IsScalarTower K (QuantizedEnvelopingAlgebra D q) M := .of_algebraMap_smul fun _ _ => rfl
  refine isPositiveLocallyFinite_iff.mpr fun m => ?_
  obtain ⟨m, rfl⟩ := (toSignTwist D q σ M).surjective m
  refine (isPositiveLocallyFinite_iff.mp h m).subset fun γ ⟨x, hx, hxm⟩ => ?_
  by_contra hγ
  refine hxm ((Submodule.mem_bot K).mp (positiveHalf_smul_mem_of_forall_words (fun w hw => ?_) hx))
  obtain ⟨c, hc⟩ := exists_signTwist_list_prod_e (D := D) (q := q) σ w
  -- The word `w` is the image of an element of `f` of degree `γ`.
  have hmem := SetLike.list_prod_map_mem_graded
    (A := halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)) w
    (fun i => Finsupp.single i 1)
    (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q))
    fun i _ => halfGenerator_mem_halfGradedPiece _ _ i
  have hp : positiveHalf D q (w.map (halfGenerator (cartanBraiding D q)
      (cartanBraiding_symm D q))).prod = (w.map (e D q)).prod := by
    simp [map_list_prod, Function.comp_def]
  have h0 : (w.map (e D q)).prod • m = 0 := by_contra fun h0 => hγ ⟨_, hw ▸ hmem, hp ▸ h0⟩
  rw [Submodule.mem_bot, smul_toSignTwist, hc, smul_assoc, h0, smul_zero, map_zero]

omit [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
/-- The positive half acts locally finitely on the sign twist of a module if and only if it does so
on the module. -/
@[simp]
theorem isPositiveLocallyFinite_signTwist_iff :
    IsPositiveLocallyFinite D q (SignTwist D q σ M) ↔ IsPositiveLocallyFinite D q M := by
  -- `K` acts on `M` through `U`.
  let := Module.compHom M (algebraMap K (QuantizedEnvelopingAlgebra D q))
  have : IsScalarTower K (QuantizedEnvelopingAlgebra D q) M := .of_algebraMap_smul fun _ _ => rfl
  refine ⟨fun h => isPositiveLocallyFinite_iff.mpr fun m => ?_, .signTwist σ⟩
  have h2 := isPositiveLocallyFinite_iff.mp (h.signTwist σ)
    (toSignTwist D q σ _ (toSignTwist D q σ M m))
  simpa [smul_toSignTwist] using h2

/-! ### The operator -/

section Operator

variable (hq : IsGenericQuantumParameter q) (hM : IsSignedWeightModule D q M σ)
  (hfin : IsPositiveLocallyFinite D q M) {φ : X → ℤ} (hφ : D.IsCasimirExponent φ)

/-- The **quantum Casimir operator on a signed module** `M` of sign `σ`: the operator
`Ω^σ = Ω ∘ τ_σ`, which is the quantum Casimir operator of the twist of `M` by `σ`. -/
noncomputable def signedCasimirOperator : M →ₗ[QuantizedEnvelopingAlgebra D q] M where
  toFun m := (toSignTwist D q σ M).symm (casimirOperator hq
    ((isTypeOneWeightModule_signTwist_iff D q).mpr hM)
      (isPositiveLocallyFinite_signTwist_iff.mpr hfin) hφ (toSignTwist D q σ M m))
  map_add' := by simp
  map_smul' u m := by
    have h (u : QuantizedEnvelopingAlgebra D q) (m : M) :
        toSignTwist D q σ M (u • m) = signTwist D q σ u • toSignTwist D q σ M m := by
      rw [smul_toSignTwist, signTwist_signTwist]
    rw [h, map_smul, LinearEquiv.symm_apply_eq, RingHom.id_apply, h, LinearEquiv.apply_symm_apply]

/-- In the twist of `M` by `σ`, the operator `Ω^σ` is the quantum Casimir operator. -/
theorem toSignTwist_signedCasimirOperator (m : M) :
    toSignTwist D q σ M (signedCasimirOperator hq hM hfin hφ m) =
      casimirOperator hq ((isTypeOneWeightModule_signTwist_iff D q).mpr hM)
        (isPositiveLocallyFinite_signTwist_iff.mpr hfin) hφ (toSignTwist D q σ M m) :=
  (toSignTwist D q σ M).apply_symm_apply _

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
  let g' : SignTwist D q σ M →ₗ[QuantizedEnvelopingAlgebra D q] SignTwist D q σ N :=
    { toFun := fun m => toSignTwist D q σ N (g ((toSignTwist D q σ M).symm m))
      map_add' := by simp
      map_smul' := fun u m => by
        obtain ⟨m, rfl⟩ := (toSignTwist D q σ M).surjective m
        simp [smul_toSignTwist] }
  have hg (m : M) : g' (toSignTwist D q σ M m) = toSignTwist D q σ N (g m) := by simp [g']
  apply (toSignTwist D q σ N).injective
  rw [toSignTwist_signedCasimirOperator, ← hg, ← hg, toSignTwist_signedCasimirOperator]
  exact casimirOperator_map hq _ _ hφ _ _ g' _

end Operator

section TypeOne

variable (hq : IsGenericQuantumParameter q) {φ : X → ℤ} (hφ : D.IsCasimirExponent φ)

/-- On the twist by `σ` of a type-1 weight module, `Ω^σ` is the quantum Casimir operator `Ω` of the
module. -/
theorem signedCasimirOperator_toSignTwist (hM : IsTypeOneWeightModule D q M)
    (hfin : IsPositiveLocallyFinite D q M) (hM' : IsSignedWeightModule D q (SignTwist D q σ M) σ)
    (hfin' : IsPositiveLocallyFinite D q (SignTwist D q σ M)) (m : M) :
    signedCasimirOperator hq hM' hfin' hφ (toSignTwist D q σ M m) =
      toSignTwist D q σ M (casimirOperator hq hM hfin hφ m) := by
  suffices h : ((signedCasimirOperator hq hM' hfin' hφ).restrictScalars K) ∘ₗ
      (toSignTwist D q σ M).toLinearMap = (toSignTwist D q σ M).toLinearMap ∘ₗ
        (casimirOperator hq hM hfin hφ).restrictScalars K from LinearMap.congr_fun h m
  refine Submodule.hom_ext_of_iSup_eq_top (isTypeOneWeightModule_iff.mp hM) fun lam m hm => ?_
  have hm' : toSignTwist D q σ M m ∈ signedWeightSpace D q (SignTwist D q σ M) σ lam := by
    rwa [toSignTwist_mem_signedWeightSpace_iff, MonoidHom.intUnits_mul_self, signedWeightSpace_one]
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap]
  rw [signedCasimirOperator_apply_of_mem _ _ _ _ hm', casimirOperator_apply_of_mem _ _ _ _ hm,
    map_smul]
  simp only [smul_toSignTwist, signTwist_signTwist]
  exact congrArg _ ((toSignTwist D q σ M).toAddEquiv.map_finsum _).symm

variable {lam : X}

/-- **The scalar of `Ω^σ` on `k_σ ⊗ V(λ)`**: on the twist of `V(λ)` by `σ`, the operator `Ω^σ` is
`q^(φ(λ))`. If `λ` is not dominant, the module is zero. -/
theorem signedCasimirOperator_signTwist_irreducibleIntegrable_apply
    (hM : IsSignedWeightModule D q (SignTwist D q σ (IrreducibleIntegrable D q lam)) σ)
    (hfin : IsPositiveLocallyFinite D q (SignTwist D q σ (IrreducibleIntegrable D q lam)))
    (m : SignTwist D q σ (IrreducibleIntegrable D q lam)) :
    signedCasimirOperator hq hM hfin hφ m = q ^ φ lam • m := by
  obtain ⟨m, rfl⟩ := (toSignTwist D q σ _).surjective m
  rw [signedCasimirOperator_toSignTwist hq hφ ((isSignedWeightModule_signTwist_self_iff D q).mp hM)
    (isPositiveLocallyFinite_signTwist_iff.mp hfin), casimirOperator_irreducibleIntegrable_apply,
    map_smul]

/-- On the tensor product `k_σ ⊗ V(λ)`, the operator `Ω^σ` is `q^(φ(λ))`. -/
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
