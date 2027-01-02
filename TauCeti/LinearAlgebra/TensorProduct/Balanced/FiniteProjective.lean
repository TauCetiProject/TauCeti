/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Finsupp
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Exact

/-!
# Finiteness and projectivity of balanced tensor products

Let `M` be an `(S, A)`-bimodule and `N` a left `A`-module. The left `S`-module `M ⊗_A N` is
finitely generated if `M` is finitely generated over `S` and `N` over `A`, and projective if `M` is
projective over `S` and `N` over `A`. So `M ⊗_A -` sends finitely generated projective `A`-modules
to finitely generated projective `S`-modules as soon as `M` is finitely generated and projective as
a left module; nothing is asked of `M` as a right module.

The outer action of `S` is `TauCeti.BalancedTensorProduct.leftModule`, which is not a global
instance; the statements install it locally.

## Main results

* `TauCeti.BalancedTensorProduct.finsuppScalarRight_smul_left`: the identification
  `M ⊗_A (P →₀ A) ≃ (P →₀ M)` is linear for the outer action on `M`.
* `TauCeti.BalancedTensorProduct.finite_left`: finiteness of `M ⊗_A N` over `S`.
* `TauCeti.BalancedTensorProduct.projective_left`: projectivity of `M ⊗_A N` over `S`.

## References

* N. Bourbaki, *Algebra I*, Chapter II, §3, No. 7, for tensor products of free and projective
  modules.
-/

public section

namespace TauCeti.BalancedTensorProduct

open MulOpposite

variable (k A S M : Type*) [CommRing k] [Ring A] [Semiring S] [AddCommGroup M] [Module k M]
  [Module Aᵐᵒᵖ M] [Module S M] [SMulCommClass S k M] [SMulCommClass S Aᵐᵒᵖ M]

attribute [local instance 100] leftModule

variable [Algebra k A] [SMulCommClass k Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]

/-- The identification `M ⊗_A (P →₀ A) ≃ (P →₀ M)` is linear for the outer action on `M`. -/
@[simp]
theorem finsuppScalarRight_smul_left (P : Type*) (s : S)
    (z : BalancedTensorProduct k A M (P →₀ A)) :
    finsuppScalarRight k A M P (s • z) = s • finsuppScalarRight k A M P z := by
  induction z using induction_on with
  | ht m g =>
    ext x
    rw [smul_tmul_left, smul_apply, finsuppScalarRight_tmul_apply, finsuppScalarRight_tmul_apply,
      smul_comm s]
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The identification `M ⊗_A (P →₀ A) ≃ (P →₀ M)` as an equivalence of left `S`-modules. -/
private noncomputable def finsuppScalarRightLeft (P : Type*) :
    BalancedTensorProduct k A M (P →₀ A) ≃ₗ[S] (P →₀ M) where
  __ := finsuppScalarRight k A M P
  map_smul' := finsuppScalarRight_smul_left k A S M P

variable (N : Type*) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- **Finiteness of `M ⊗_A N`.** If the bimodule `M` is finitely generated as a left `S`-module and
`N` is a finitely generated `A`-module, then `M ⊗_A N` is a finitely generated `S`-module: it is a
quotient of `M ⊗_A Aⁿ ≃ Mⁿ`. -/
theorem finite_left [Module.Finite S M] [Module.Finite A N] :
    Module.Finite S (BalancedTensorProduct k A M N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A N
  let g : (Fin n →₀ A) →ₗ[A] N := f ∘ₗ (Finsupp.linearEquivFunOnFinite A A (Fin n)).toLinearMap
  have hg : Function.Surjective (lTensorLeft k M S g) := by
    simpa only [Function.Surjective, lTensorLeft_apply] using
      lTensor_surjective k M (g := g) (hf.comp (LinearEquiv.surjective _))
  exact .of_surjective (lTensorLeft k M S g ∘ₗ (finsuppScalarRightLeft k A S M _).symm.toLinearMap)
    (hg.comp (LinearEquiv.surjective _))

/-- **Projectivity of `M ⊗_A N`.** If the bimodule `M` is projective as a left `S`-module and `N` is
a projective `A`-module, then `M ⊗_A N` is a projective `S`-module: it is a direct summand of
`M ⊗_A (N →₀ A) ≃ (N →₀ M)`. -/
theorem projective_left [Module.Projective S M] [Module.Projective A N] :
    Module.Projective S (BalancedTensorProduct k A M N) := by
  obtain ⟨i, hi⟩ := Module.projective_def'.mp ‹Module.Projective A N›
  let e := finsuppScalarRightLeft k A S M N
  refine .of_split (e.toLinearMap ∘ₗ lTensorLeft k M S i)
    (lTensorLeft k M S (Finsupp.linearCombination A id) ∘ₗ e.symm.toLinearMap)
    (LinearMap.ext fun z ↦ ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    lTensorLeft_apply, LinearMap.id_apply]
  rw [← LinearMap.comp_apply, ← lTensor_comp, hi, lTensor_id, LinearMap.id_apply]

end TauCeti.BalancedTensorProduct
