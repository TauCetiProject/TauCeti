/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductTheta

/-!
# Factorization of theta functionals on the standard space

Let `W` be Weil data for a CM type of a CM field `E`, and let `FramedHermitianSpace.standard E n`
be the standard hermitian space of rank `#n` with signs `1 : n → ℤˣ` and trivial adelic frame.
Its rational vectors `Λ = E^n` split coordinatewise along any bijection `e : n₁ ⊕ n₂ ≃ n`, so
`TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_boxProd` shows that any theta
functional `θ` of `FramedHermitianSpace.standard E n` factors over `W.boxProd` with a
unit-modulus constant (`TauCeti.WeilData.exists_norm_eq_one_apply_boxProd_standard`).

By the product formula for coordinatewise split spaces
(`TauCeti.WeilData.exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_of_split`), `θ` agrees on
all Heisenberg translates `ϱ(y) vac` of the vacuum with a unit-modulus multiple of the
coordinatewise product of any rank-one theta functional `θ₁` of `FramedHermitianSpace.standard E k`
(`#k = 1`). Rescaling by the inverse of that unit-modulus scalar yields a theta functional of
`FramedHermitianSpace.standard E n` realizing the exact coordinatewise product.

## Main results

* `TauCeti.FramedHermitianSpace.rationalVectors_standard_split`: the rational vectors of the
  standard space split coordinatewise.
* `TauCeti.WeilData.exists_norm_eq_one_apply_boxProd_standard`,
  `TauCeti.WeilData.exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_standard_split`: theta
  functionals of the standard space factor over any splitting `n₁ ⊕ n₂ ≃ n` with a unit-modulus
  constant, both on `W.boxProd` and on Heisenberg translates of the vacuum.
* `TauCeti.WeilData.exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_standard`: every theta
  functional of `FramedHermitianSpace.standard E n` agrees on Heisenberg translates of the vacuum
  with a unit-modulus multiple of the coordinatewise product of a rank-one theta functional.
* `TauCeti.WeilData.exists_isThetaFunctional_standard_apply_dataHeisenbergRep_dataVacuum`:
  existence of a theta functional of `FramedHermitianSpace.standard E n` whose values on
  Heisenberg translates of the vacuum are the exact coordinatewise products of those of a rank-one
  theta functional.

## Provenance

Adapted from the rank-`n` product factorization of the canonical theta functional on standard
spaces in `New.Parameters.intVacuum_finVec_eq_prod` in
`grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to arbitrary rank-one index types
(`Fintype.card k = 1`) and parameterized theta functionals.
-/

public section

noncomputable section

open NumberField MeasureTheory
open scoped NumberField.AdeleRing

/-- **The rational vectors of the standard space split coordinatewise** along any bijection
`e : n₁ ⊕ n₂ ≃ n`. -/
theorem TauCeti.FramedHermitianSpace.rationalVectors_standard_split {E : Type*} [Field E]
    [NumberField E] [IsCMField E] {n n₁ n₂ : Type*} [Fintype n] [DecidableEq n] [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (e : n₁ ⊕ n₂ ≃ n)
    (p : (n₁ → E) × (n₂ → E)) :
    (standard E n).rationalVectors
        (((Equiv.sumArrowEquivProdArrow n₁ n₂ E).symm.trans (Equiv.arrowCongr e (Equiv.refl E)))
          p) =
      adelicSplitEquiv E e
        ((standard E n₁).rationalVectors p.1, (standard E n₂).rationalVectors p.2) := by
  rw [adelicSplitEquiv_apply]
  ext i <;>
    · obtain ⟨j, rfl⟩ := e.surjective i
      cases j <;> simp [rationalVectors_standard, Equiv.sumArrowEquivProdArrow]

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **Theta functionals of the standard space factor over any splitting** `e : n₁ ⊕ n₂ ≃ n`,
with a unit-modulus constant: for theta functionals `θ`, `θ₁`, `θ₂` of the standard spaces on `n`,
`n₁`, `n₂`, there is `u : ℂ` with `‖u‖ = 1` such that `θ(f₁ ⊠ f₂) = u * θ₁ f₁ * θ₂ f₂`. -/
theorem exists_norm_eq_one_apply_boxProd_standard
    {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (e : n₁ ⊕ n₂ ≃ n)
    {ν₁ : Measure (((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E n₁).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (1 : n₁ → ℤˣ) →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional (FramedHermitianSpace.standard E n₁).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E n₂).rationalVectors.range)}
    [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (1 : n₂ → ℤˣ) →L[ℂ] ℂ}
    (hθ₂ : IsThetaFunctional (FramedHermitianSpace.standard E n₂).rationalVectors ν₂ θ₂)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E n).rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (FramedHermitianSpace.standard E n).rationalVectors ν θ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ f₁ f₂,
      θ (W.boxProd (e := e) (s := 1) (s₁ := 1) (s₂ := 1) Sum.elim_one_one.symm f₁ f₂) =
        u * θ₁ f₁ * θ₂ f₂ :=
  hθ.exists_norm_eq_one_apply_boxProd Sum.elim_one_one.symm _
    (FramedHermitianSpace.rationalVectors_standard_split e) hθ₁ hθ₂

/-- **Theta functionals of the standard space factor on vacuum translates over any splitting**
`e : n₁ ⊕ n₂ ≃ n`, with a unit-modulus constant. -/
theorem exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_standard_split
    {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (e : n₁ ⊕ n₂ ≃ n)
    {ν₁ : Measure (((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E n₁).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (1 : n₁ → ℤˣ) →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional (FramedHermitianSpace.standard E n₁).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E n₂).rationalVectors.range)}
    [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (1 : n₂ → ℤˣ) →L[ℂ] ℂ}
    (hθ₂ : IsThetaFunctional (FramedHermitianSpace.standard E n₂).rationalVectors ν₂ θ₂)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E n).rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (FramedHermitianSpace.standard E n).rationalVectors ν θ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]),
      θ (W.dataHeisenbergRep 1 y (W.dataVacuum 1)) =
        u * θ₁ (W.dataHeisenbergRep 1 ((adelicSplitEquiv E e).symm y).1 (W.dataVacuum 1)) *
          θ₂ (W.dataHeisenbergRep 1 ((adelicSplitEquiv E e).symm y).2 (W.dataVacuum 1)) := by
  obtain ⟨u, hu, hbox⟩ := W.exists_norm_eq_one_apply_boxProd_standard e hθ₁ hθ₂ hθ
  refine ⟨u, hu, fun y ↦ ?_⟩
  rw [← W.boxProd_dataVacuum (e := e) (s₁ := 1) (s₂ := 1) (hs := Sum.elim_one_one.symm),
    W.dataHeisenbergRep_boxProd, hbox]

/-- Every theta functional `θ` of the standard space `FramedHermitianSpace.standard E n` agrees
on Heisenberg translates of the vacuum with a unit-modulus multiple of the coordinatewise product
of any rank-one theta functional `θ₁` of `FramedHermitianSpace.standard E k`. -/
theorem exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_standard
    {k : Type*} [Fintype k] [DecidableEq k] (hk : Fintype.card k = 1)
    {ν₁ : Measure (((k → InfiniteAdeleRing E) × (k → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E k).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (1 : k → ℤˣ) →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional (FramedHermitianSpace.standard E k).rationalVectors ν₁ θ₁)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E n).rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (FramedHermitianSpace.standard E n).rationalVectors ν θ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]),
      θ (W.dataHeisenbergRep 1 y (W.dataVacuum 1)) =
        u * ∏ i : n, θ₁ (W.dataHeisenbergRep 1 (fun _ ↦ y.1 i, fun _ ↦ y.2 i)
          (W.dataVacuum 1)) :=
  W.exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_of_split (P := Unit) (sgn := 1)
    (S := fun {m} _ _ _ ↦ FramedHermitianSpace.standard E m)
    (S₁ := fun _ ↦ FramedHermitianSpace.standard E k) hk
    (fun e _ ↦ FramedHermitianSpace.rationalVectors_standard_split e) (fun _ ↦ hθ₁)
    (t := fun _ ↦ ()) hθ

/-- **Product theta functional on the standard space**: given a rank-one theta functional `θ₁` of
`FramedHermitianSpace.standard E k` (`#k = 1`), there is a theta functional `θ` of
`FramedHermitianSpace.standard E n` whose values on Heisenberg translates of the vacuum are the
coordinatewise products of those of `θ₁`. -/
theorem exists_isThetaFunctional_standard_apply_dataHeisenbergRep_dataVacuum
    {k : Type*} [Fintype k] [DecidableEq k] (hk : Fintype.card k = 1)
    {ν₁ : Measure (((k → InfiniteAdeleRing E) × (k → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E k).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (1 : k → ℤˣ) →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional (FramedHermitianSpace.standard E k).rationalVectors ν₁ θ₁)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E n).rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] :
    ∃ θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ,
      IsThetaFunctional (FramedHermitianSpace.standard E n).rationalVectors ν θ ∧
      ∀ y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]),
        θ (W.dataHeisenbergRep 1 y (W.dataVacuum 1)) =
          ∏ i : n, θ₁ (W.dataHeisenbergRep 1 (fun _ ↦ y.1 i, fun _ ↦ y.2 i)
            (W.dataVacuum 1)) :=
  W.exists_isThetaFunctional_apply_dataHeisenbergRep_dataVacuum_of_split (P := Unit) (sgn := 1)
    (S := fun {m} _ _ _ ↦ FramedHermitianSpace.standard E m)
    (S₁ := fun _ ↦ FramedHermitianSpace.standard E k) hk
    (fun e _ ↦ FramedHermitianSpace.rationalVectors_standard_split e) (fun _ ↦ hθ₁)
    (fun _ ↦ ()) ν

end TauCeti.WeilData
