/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace.RationalVectors
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductTheta

/-!
# Factorization of theta functionals on signed spaces

Let `W` be Weil data for a CM type of a CM field `E`, and `ν` a finite adele with
`conj ν * ν = -1`. The rational vectors of the signed space
`Σ_s = TauCeti.FramedHermitianSpace.signed E ν hν s` split coordinatewise
(`TauCeti.FramedHermitianSpace.rationalVectors_signed_split`), so its theta functionals factor over
products of data, and on the Heisenberg translates `ϱ(y) vac` of the vacuum they are products of
theta functionals `θ₁ (s i)` of the rank-one signed spaces, up to a scalar of modulus one.

## Main results

* `TauCeti.WeilData.exists_norm_eq_one_apply_boxProd_signed`: theta functionals of a signed space
  factor over any splitting `n₁ ⊕ n₂ ≃ n`, with a unit-modulus constant.
* `TauCeti.WeilData.exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_signed`: a theta
  functional of `Σ_s` is a unit-modulus multiple of the product on translates of the vacuum.
* `TauCeti.WeilData.exists_isThetaFunctional_signed_apply_dataHeisenbergRep_dataVacuum`: there is a
  theta functional of `Σ_s` equal to the product on translates of the vacuum.

## Provenance

The product theta functional on a signed space is a step in the port of
`New.Space.theta_omega_rho_vacElem_eq_prod_lineTheta` from
`src/Lib/Weil/Construction/CanonicalTheta.lean` of
https://github.com/leanprover-community/riemann-hypothesis (revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Here the
rank-one theta functionals and the finite adele `ν` are explicit parameters.
-/

public section

noncomputable section

open NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {ν : 𝔸ᶠ[E]} (hν : star ν * ν = -1)

/-- **Theta functionals of a signed space factor over any splitting** `e : n₁ ⊕ n₂ ≃ n` with
`s ∘ e = Sum.elim s₁ s₂`, up to a scalar of modulus one. -/
theorem exists_norm_eq_one_apply_boxProd_signed {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}
    (e : n₁ ⊕ n₂ ≃ n) (hs : s ∘ e = Sum.elim s₁ s₂)
    {ν₁ : Measure (((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν s₁).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData s₁ →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional (FramedHermitianSpace.signed E ν hν s₁).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν s₂).rationalVectors.range)}
    [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData s₂ →L[ℂ] ℂ}
    (hθ₂ : IsThetaFunctional (FramedHermitianSpace.signed E ν hν s₂).rationalVectors ν₂ θ₂)
    {νs : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν s).rationalVectors.range)}
    [IsProbabilityMeasure νs] [νs.IsAddRightInvariant]
    {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (FramedHermitianSpace.signed E ν hν s).rationalVectors νs θ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ f₁ f₂, θ (W.boxProd hs f₁ f₂) = u * θ₁ f₁ * θ₂ f₂ :=
  hθ.exists_norm_eq_one_apply_boxProd hs
    ((Equiv.sumArrowEquivProdArrow n₁ n₂ E).symm.trans (Equiv.arrowCongr e (Equiv.refl E)))
    (FramedHermitianSpace.rationalVectors_signed_split hν e hs) hθ₁ hθ₂

/-- Every theta functional of the signed space `FramedHermitianSpace.signed E ν hν s` agrees on
Heisenberg translates of the vacuum with a unit-modulus multiple of the coordinatewise product of
rank-one theta functionals `θ₁ (s i)`. -/
theorem exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_signed
    {k : Type*} [Fintype k] [DecidableEq k] (hk : Fintype.card k = 1)
    {ν₁ : ∀ ε : ℤˣ, Measure (((k → InfiniteAdeleRing E) × (k → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν (fun _ : k ↦ ε)).rationalVectors.range)}
    [∀ ε, IsProbabilityMeasure (ν₁ ε)] [∀ ε, (ν₁ ε).IsAddRightInvariant]
    {θ₁ : ∀ ε : ℤˣ, W.spaceOfData (fun _ : k ↦ ε) →L[ℂ] ℂ}
    (hθ₁ : ∀ ε, IsThetaFunctional
      (FramedHermitianSpace.signed E ν hν (fun _ : k ↦ ε)).rationalVectors (ν₁ ε) (θ₁ ε))
    {s : n → ℤˣ}
    {νs : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν s).rationalVectors.range)}
    [IsProbabilityMeasure νs] [νs.IsAddRightInvariant]
    {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (FramedHermitianSpace.signed E ν hν s).rationalVectors νs θ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]),
      θ (W.dataHeisenbergRep s y (W.dataVacuum s)) =
        u * ∏ i : n, θ₁ (s i) (W.dataHeisenbergRep (fun _ : k ↦ s i)
          (fun _ ↦ y.1 i, fun _ ↦ y.2 i) (W.dataVacuum _)) :=
  W.exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_of_split (sgn := id)
    (S := fun t ↦ FramedHermitianSpace.signed E ν hν t)
    (S₁ := fun ε ↦ FramedHermitianSpace.signed E ν hν fun _ ↦ ε) hk
    (fun e he ↦ FramedHermitianSpace.rationalVectors_signed_split hν e he) hθ₁ (t := s) hθ

/-- **Product theta functional on a signed space**: given rank-one theta functionals `θ₁ ε` of
`FramedHermitianSpace.signed E ν hν (fun _ : k ↦ ε)` (`#k = 1`), there is a theta functional `θ`
of `FramedHermitianSpace.signed E ν hν s` whose values on Heisenberg translates of the vacuum are
the exact coordinatewise products of those of `θ₁`. -/
theorem exists_isThetaFunctional_signed_apply_dataHeisenbergRep_dataVacuum
    {k : Type*} [Fintype k] [DecidableEq k] (hk : Fintype.card k = 1)
    {ν₁ : ∀ ε : ℤˣ, Measure (((k → InfiniteAdeleRing E) × (k → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν (fun _ : k ↦ ε)).rationalVectors.range)}
    [∀ ε, IsProbabilityMeasure (ν₁ ε)] [∀ ε, (ν₁ ε).IsAddRightInvariant]
    {θ₁ : ∀ ε : ℤˣ, W.spaceOfData (fun _ : k ↦ ε) →L[ℂ] ℂ}
    (hθ₁ : ∀ ε, IsThetaFunctional
      (FramedHermitianSpace.signed E ν hν (fun _ : k ↦ ε)).rationalVectors (ν₁ ε) (θ₁ ε))
    {s : n → ℤˣ}
    {νs : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.signed E ν hν s).rationalVectors.range)}
    [IsProbabilityMeasure νs] [νs.IsAddRightInvariant] :
    ∃ θ : W.spaceOfData s →L[ℂ] ℂ,
      IsThetaFunctional (FramedHermitianSpace.signed E ν hν s).rationalVectors νs θ ∧
      ∀ y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]),
        θ (W.dataHeisenbergRep s y (W.dataVacuum s)) =
          ∏ i : n, θ₁ (s i) (W.dataHeisenbergRep (fun _ : k ↦ s i)
            (fun _ ↦ y.1 i, fun _ ↦ y.2 i) (W.dataVacuum _)) :=
  W.exists_isThetaFunctional_apply_dataHeisenbergRep_dataVacuum_of_split (sgn := id)
    (S := fun t ↦ FramedHermitianSpace.signed E ν hν t)
    (S₁ := fun ε ↦ FramedHermitianSpace.signed E ν hν fun _ ↦ ε) hk
    (fun e he ↦ FramedHermitianSpace.rationalVectors_signed_split hν e he) hθ₁ s νs

end TauCeti.WeilData
