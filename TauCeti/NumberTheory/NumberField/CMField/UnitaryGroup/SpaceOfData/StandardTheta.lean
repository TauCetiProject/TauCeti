/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional

/-!
# Factorization of theta functionals on the standard space

Let `W` be Weil data for a CM type of a CM field `E`, and let `FramedHermitianSpace.standard E n`
be the standard hermitian space of rank `#n` with signs `1 : n → ℤˣ` and trivial adelic frame.
Its rational vectors `Λ = E^n` split coordinatewise along any bijection `e : n₁ ⊕ n₂ ≃ n`, so
`TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_boxProd` shows that any theta
functional `θ` of `FramedHermitianSpace.standard E n` factors over `W.boxProd` with a
unit-modulus constant (`TauCeti.WeilData.exists_norm_eq_one_apply_boxProd_standard`).

Inducting on `#n` by peeling off one coordinate at a time shows that `θ` agrees on all Heisenberg
translates `ϱ(y) vac` of the vacuum with a unit-modulus multiple of the coordinatewise product of
any rank-one theta functional `θ₁` of `FramedHermitianSpace.standard E k` (`#k = 1`). Rescaling
by the inverse of that unit-modulus scalar yields a theta functional of
`FramedHermitianSpace.standard E n` realizing the exact coordinatewise product.

## Main results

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

namespace TauCeti.WeilData

open ReproducingModel

/-- The constant signature `1 : n → ℤˣ` pulls back along any splitting `e : n₁ ⊕ n₂ ≃ n` to
`Sum.elim 1 1`. -/
theorem one_comp_eq_sumElim_one {n n₁ n₂ : Type*} (e : n₁ ⊕ n₂ ≃ n) :
    (1 : n → ℤˣ) ∘ e = Sum.elim (1 : n₁ → ℤˣ) (1 : n₂ → ℤˣ) := by
  rw [Sum.elim_one_one]; rfl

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
      θ (W.boxProd (e := e) (s := 1) (s₁ := 1) (s₂ := 1) (one_comp_eq_sumElim_one e) f₁ f₂) =
        u * θ₁ f₁ * θ₂ f₂ := by
  let ψ : (n₁ → E) × (n₂ → E) ≃ (n → E) :=
    (Equiv.sumArrowEquivProdArrow n₁ n₂ E).symm.trans (Equiv.arrowCongr e (Equiv.refl E))
  have hψ (p : (n₁ → E) × (n₂ → E)) :
      (FramedHermitianSpace.standard E n).rationalVectors (ψ p) =
        adelicSplitEquiv E e
          ((FramedHermitianSpace.standard E n₁).rationalVectors p.1,
            (FramedHermitianSpace.standard E n₂).rationalVectors p.2) := by
    rcases p with ⟨p₁, p₂⟩
    rw [adelicSplitEquiv_apply]
    ext i <;>
      · obtain ⟨j, rfl⟩ := e.surjective i
        cases j <;> simp [ψ, FramedHermitianSpace.rationalVectors_standard,
          Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  exact hθ.exists_norm_eq_one_apply_boxProd (one_comp_eq_sumElim_one e) ψ hψ hθ₁ hθ₂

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
  rw [← W.boxProd_dataVacuum (e := e) (s₁ := 1) (s₂ := 1) (hs := one_comp_eq_sumElim_one e),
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
          (W.dataVacuum 1)) := by
  generalize hm : Fintype.card n = m
  induction m generalizing n with
  | zero =>
    have : IsEmpty n := Fintype.card_eq_zero_iff.1 hm
    have hnorm : ‖θ (W.dataVacuum 1)‖ = 1 := by
      have h1 := hθ.integral_norm_sq_eq_one
      have h0 (q : ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
          (FramedHermitianSpace.standard E n).rationalVectors.range) :
          Quotient.out q = 0 := Subsingleton.elim _ _
      simp only [h0, HeisenbergDatum.Representation.zero_apply, ← dataVacuum_eq,
        integral_const, probReal_univ, one_smul] at h1
      nlinarith [norm_nonneg (θ (W.dataVacuum 1))]
    exact ⟨θ (W.dataVacuum 1), hnorm, fun y ↦ by
      simp [Subsingleton.elim y 0, dataHeisenbergRep_eq]⟩
  | succ m ih =>
    have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
    let i₀ : n := Classical.arbitrary n
    let n' := {j : n // j ≠ i₀}
    have hcard' : Fintype.card n' = m := by
      simp only [n', ne_eq, Fintype.card_subtype_compl, hm, Fintype.card_unique, Nat.add_sub_cancel]
    obtain ⟨a₀, ha₀⟩ := Fintype.card_eq_one_iff.1 hk
    let ek : k ≃ {j : n // j = i₀} :=
      { toFun := fun _ ↦ ⟨i₀, rfl⟩, invFun := fun _ ↦ a₀,
        left_inv := fun x ↦ (ha₀ x).symm, right_inv := fun x ↦ Subtype.ext x.property.symm }
    let e : k ⊕ n' ≃ n := (ek.sumCongr (Equiv.refl n')).trans (Equiv.sumCompl (· = i₀))
    let ν' : Measure (((n' → InfiniteAdeleRing E) × (n' → 𝔸ᶠ[E])) ⧸
        (FramedHermitianSpace.standard E n').rationalVectors.range) := Measure.addHaarMeasure ⊤
    have : IsProbabilityMeasure ν' := ⟨Measure.addHaarMeasure_self⟩
    obtain ⟨θ', hθ'⟩ : ∃ θ' : W.spaceOfData (1 : n' → ℤˣ) →L[ℂ] ℂ,
        IsThetaFunctional (FramedHermitianSpace.standard E n').rationalVectors ν' θ' :=
      exists_isThetaFunctional
        (W.isSelfDualLattice_rationalVectors (FramedHermitianSpace.standard E n'))
    obtain ⟨u₁, hu₁, hsplit⟩ :=
      W.exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_standard_split e hθ₁ hθ' hθ
    obtain ⟨u₂, hu₂, hprod'⟩ := ih hθ' hcard'
    refine ⟨u₁ * u₂, by rw [norm_mul, hu₁, hu₂, one_mul], fun y ↦ ?_⟩
    have he_inl (a : k) : e (Sum.inl a) = i₀ := by
      simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, ek, Equiv.coe_fn_mk]
      exact Equiv.sumCompl_apply_inl (p := (· = i₀)) ⟨i₀, rfl⟩
    have he_inr (j : n') : e (Sum.inr j) = j.val := by
      simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
      exact Equiv.sumCompl_apply_inr (p := (· = i₀)) j
    have h1 : ((adelicSplitEquiv E e).symm y).1 = (fun _ ↦ y.1 i₀, fun _ ↦ y.2 i₀) := by
      rw [adelicSplitEquiv_symm_apply]
      ext <;> simp [he_inl]
    have h2 : ((adelicSplitEquiv E e).symm y).2 = (fun j ↦ y.1 j.val, fun j ↦ y.2 j.val) := by
      rw [adelicSplitEquiv_symm_apply]
      ext <;> simp [he_inr]
    rw [hsplit y, h1, h2, hprod', Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
    ring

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
            (W.dataVacuum 1)) := by
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ,
      IsThetaFunctional (FramedHermitianSpace.standard E n).rationalVectors ν θ₀ :=
    exists_isThetaFunctional
      (W.isSelfDualLattice_rationalVectors (FramedHermitianSpace.standard E n))
  obtain ⟨u, hu, hprod⟩ :=
    W.exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_standard hk hθ₁ hθ₀
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
  refine ⟨u⁻¹ • θ₀, hθ₀.smul (by rw [norm_inv, hu, inv_one]), fun y ↦ ?_⟩
  simp only [_root_.smul_apply, smul_eq_mul, hprod, inv_mul_cancel_left₀ hu_ne]

end TauCeti.WeilData
