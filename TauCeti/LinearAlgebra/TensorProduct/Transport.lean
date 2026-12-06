/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Naturality and equivariance of base-change transport

Given a commutative `k`-algebra `K`, a `K`-linear map `J : K ⊗[k] V₁ →ₗ[K] H`, and a `k`-linear
equivalence `e : V₁ ≃ₗ[k] V₂`, Mathlib's `(e.baseChange k K V₁ V₂).congrLeft H K J` transports `J`
along `1 ⊗ e⁻¹` to a `K`-linear map `K ⊗[k] V₂ →ₗ[K] H`. This file records pointwise evaluation
(`LinearEquiv.congrLeft_baseChange_apply`), naturality along compatible linear maps
(`LinearEquiv.congrLeft_baseChange_comp_baseChange`), and `(σ, g)`-equivariance on pure tensors
(`LinearEquiv.congrLeft_baseChange_tmul_equivariant`).

## Provenance

* Inspired by the period-map transport architecture in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped TensorProduct

namespace LinearEquiv

section BaseChangeTransport

variable {k K V₁ V₂ H : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
  [AddCommMonoid H] [Module K H]

/-- Pointwise evaluation of `(e.baseChange k K V₁ V₂).congrLeft H K J`. -/
theorem congrLeft_baseChange_apply (J : K ⊗[k] V₁ →ₗ[K] H) (e : V₁ ≃ₗ[k] V₂) (t : K ⊗[k] V₂) :
    (e.baseChange k K V₁ V₂).congrLeft H K J t = J (e.symm.baseChange k K V₂ V₁ t) := by
  rw [LinearEquiv.congrLeft_apply_apply, ← LinearEquiv.baseChange_symm]

/-- Naturality of base-change transport: if `e₁, e₂` intertwine `fV : V₁ →ₗ[k] V₁'` with
`fW : V₂ →ₗ[k] V₂'` and `J₁, J₂` intertwine `1 ⊗ fV` with `fH : H →ₗ[K] H'`, then the transported
maps `(eᵢ.baseChange k K _ _).congrLeft _ K Jᵢ` intertwine `1 ⊗ fW` with `fH`. -/
theorem congrLeft_baseChange_comp_baseChange {V₁' V₂' H' : Type*}
    [AddCommMonoid V₁'] [Module k V₁'] [AddCommMonoid V₂'] [Module k V₂']
    [AddCommMonoid H'] [Module K H']
    (J₁ : K ⊗[k] V₁ →ₗ[K] H) (J₂ : K ⊗[k] V₁' →ₗ[K] H')
    (e₁ : V₁ ≃ₗ[k] V₂) (e₂ : V₁' ≃ₗ[k] V₂')
    (fV : V₁ →ₗ[k] V₁') (fW : V₂ →ₗ[k] V₂') (fH : H →ₗ[K] H')
    (he : ∀ x : V₁, e₂ (fV x) = fW (e₁ x))
    (hJ : J₂.comp (fV.baseChange K) = fH.comp J₁) :
    ((e₂.baseChange k K V₁' V₂').congrLeft H' K J₂).comp (fW.baseChange K) =
      fH.comp ((e₁.baseChange k K V₁ V₂).congrLeft H K J₁) := by
  -- `TensorProduct.AlgebraTensorModule.ext` requires `[Module k H'] [IsScalarTower k K H']`.
  let _ : Module k H' := Module.compHom H' (algebraMap k K)
  have _ : IsScalarTower k K H' := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact TensorProduct.AlgebraTensorModule.ext fun a y ↦ by
    have hsymm : e₂.symm (fW y) = fV (e₁.symm y) :=
      e₂.symm_apply_eq.mpr (by rw [he, e₁.apply_symm_apply])
    have hJ' := LinearMap.congr_fun hJ (a ⊗ₜ[k] e₁.symm y)
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, congrLeft_baseChange_apply,
      LinearEquiv.baseChange_tmul, hsymm]
    exact hJ'

/-- Equivariance of a transported map `(e.baseChange k K V₁ V₂).congrLeft H K J` under a
pure-tensor action `(a, y) ↦ σ a ⊗ gW y` and a target map `β : H → H`. -/
theorem congrLeft_baseChange_tmul_equivariant (J : K ⊗[k] V₁ →ₗ[K] H) (e : V₁ ≃ₗ[k] V₂)
    (σ : K → K) (gV : V₁ → V₁) (gW : V₂ → V₂) (β : H → H)
    (he : ∀ x : V₁, e (gV x) = gW (e x))
    (hJ : ∀ (a : K) (x : V₁), J (σ a ⊗ₜ[k] gV x) = β (J (a ⊗ₜ[k] x)))
    (a : K) (y : V₂) :
    (e.baseChange k K V₁ V₂).congrLeft H K J (σ a ⊗ₜ[k] gW y) =
      β ((e.baseChange k K V₁ V₂).congrLeft H K J (a ⊗ₜ[k] y)) := by
  have hsymm : e.symm (gW y) = gV (e.symm y) :=
    e.symm_apply_eq.mpr (by rw [he, e.apply_symm_apply])
  rw [congrLeft_baseChange_apply, congrLeft_baseChange_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.baseChange_tmul, hsymm, hJ]

end BaseChangeTransport

end LinearEquiv
