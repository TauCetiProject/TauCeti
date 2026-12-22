/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Stages

/-!
# Real zero terms along another frame and in stages

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀`, let `T_ξ` have the
mixed law of `D` with `T_0 ≠ 0`, and let `g` be adapted to `D`. The value at `0` in the real mixed
model of `g` (`TauCeti.IsotropicSplitting.IsAdapted.mixedModel`) is the real zero term: it is the
real part of `T_0`, in the sense that `T_0(ω(g)(v ⊗ f)) = v[0] ⊗ T_0(ω(g) pr_∞ f)`. This equation
determines it, so identities between the maps `T_0` give identities between the real zero terms.

This file deduces that the real zero term depends only on `T_0`, and that it is multiplicative in
`T_0`. For the zero terms on `Hom(V, U)` induced by base-adapted splittings of `V`, the real zero
term depends only on the core embedding and on the span of the isotropic frame, and the real zero
term along a composite splitting is the composite of the real zero terms. In particular hyperbolic
planes can be removed from `V` one at a time or all at once.

## Main results

* `TauCeti.IsotropicSplitting.IsAdapted.mixedModel_slice_zero_eq_of_apply_zero_eq`: families with
  the same value at `0` have the same real zero term.
* `TauCeti.IsotropicSplitting.IsAdapted.mixedModel_slice_zero_eq_comp`: if `T₃_0 = T₂_0 ∘ T_0`, the
  real zero term of `T₃` is that of `T` followed by that of `T₂`.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.mixedModel_homSource_slice_zero_eq`: base-adapted
  splittings of `V` over `V₀` with the same core embedding and `k'ᴴ J k = 0` have the same real zero
  term on `Hom(V, U)`.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.mixedModel_homSource_comp_slice_zero`: the real zero
  term on `Hom(V, U)` along a composite splitting, in stages.

## References

Adapted from `New.Exchange.realSlice_zero_congr` and `New.Exchange.realSlice_zero_comp` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). The source
states them for the canonical theta functionals on spaces of maps, and the first for a frame that
consists of columns of the other one; here they follow from two statements about any families with
the mixed law.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n₁ n' p q r : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype r]
  [DecidableEq r] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s₁ : n₁ → ℤˣ} {s' : n' → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀} {V₁ : FramedHermitianSpace E s₁}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) [DecidableEq (InfinitePlace E)]

/-! ### Families with the mixed law -/

section MixedLaw

variable {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}

/-- **The real zero term depends only on the value at `0`**: let `g` be adapted to splittings `D`
and `D'` of `V` over `V₀`, and let `T` and `T'` be families with the mixed laws of `D` and `D'`. If
`T'_0 = T_0 ≠ 0`, the values at `0` in the two real mixed models of `g` are equal. -/
theorem IsAdapted.mixedModel_slice_zero_eq_of_apply_zero_eq
    {D' : IsotropicSplitting V.gram V₀.gram q} {t' : GL q (InfiniteAdeleRing E) × GL q 𝔸ᶠ[E]}
    {T' : ((q → InfiniteAdeleRing E) × (q → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) (hT' : D'.IsMixedLaw W T')
    (hg' : D'.IsAdapted g t') (hT'0 : T' 0 ≠ 0) (h : T' 0 = T 0) :
    (hg'.mixedModel W h₄ h₇ hT' hT'0).slice 0 = (hg.mixedModel W h₄ h₇ hT hT0).slice 0 := by
  ext1 v
  refine hg.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal W h₄ h₇ hT hT0 ?_
  rw [← hg.apply_zero_dataWeilRep_realIntegrated W h₄ h₇ hT hT0, ← h,
    ← hg'.apply_zero_dataWeilRep_realIntegrated W h₄ h₇ hT' hT'0]

/-- **Real zero terms in stages**: let `D` split `V` over `V₀`, `D₂` split `V₀` over `V₁` and `D₃`
split `V` over `V₁`, with families `T`, `T₂`, `T₃` that have the mixed laws and are nonzero at `0`.
Let `g` be adapted to `D` and `D₃`, and `1` to `D₂`. If `T₃_0 = T₂_0 ∘ T_0`, the value at `0` in the
real mixed model of `D₃` is the value at `0` in that of `D` followed by the value at `0` in that
of `D₂`. -/
theorem IsAdapted.mixedModel_slice_zero_eq_comp {D₂ : IsotropicSplitting V₀.gram V₁.gram q}
    {D₃ : IsotropicSplitting V.gram V₁.gram r} {t₂ : GL q (InfiniteAdeleRing E) × GL q 𝔸ᶠ[E]}
    {t₃ : GL r (InfiniteAdeleRing E) × GL r 𝔸ᶠ[E]}
    {T₂ : ((q → InfiniteAdeleRing E) × (q → 𝔸ᶠ[E])) → W.spaceOfData s₀ →L[ℂ] W.spaceOfData s₁}
    {T₃ : ((r → InfiniteAdeleRing E) × (r → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₁}
    (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) (hT₂ : D₂.IsMixedLaw W T₂)
    (hg₂ : D₂.IsAdapted 1 t₂) (hT₂0 : T₂ 0 ≠ 0) (hT₃ : D₃.IsMixedLaw W T₃)
    (hg₃ : D₃.IsAdapted g t₃) (hT₃0 : T₃ 0 ≠ 0) (h : T₃ 0 = T₂ 0 ∘L T 0) :
    (hg₃.mixedModel W h₄ h₇ hT₃ hT₃0).slice 0 =
      (hg₂.mixedModel W h₄ h₇ hT₂ hT₂0).slice 0 ∘L (hg.mixedModel W h₄ h₇ hT hT0).slice 0 := by
  ext1 v
  refine hg₃.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal W h₄ h₇ hT₃ hT₃0 ?_
  -- `T_0(ω(g) pr_∞ e)` is a real projection, and `ω(1)` is the identity on `𝒮(V₀)`.
  have h_proj := hg.projReal_apply_dataWeilRep_projReal W h₄ h₇ hT hT0 0 (W.dataVacuum s)
  have h₂ := hg₂.apply_zero_dataWeilRep_realIntegrated W h₄ h₇ hT₂ hT₂0
    ((hg.mixedModel W h₄ h₇ hT hT0).slice 0 v)
    (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s (W.dataVacuum s))))
  rw [Prod.mk_zero_zero, map_zero] at h_proj
  simp only [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, h_proj] at h₂
  rw [← hg₃.apply_zero_dataWeilRep_realIntegrated W h₄ h₇ hT₃ hT₃0, h,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hg.apply_zero_dataWeilRep_realIntegrated W h₄ h₇ hT hT0, h₂]

end MixedLaw

/-! ### Spaces of maps -/

section Hom

variable (U : FramedHermitianSpace E s')
  {μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)}
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {μ' : Measure (((n' × q → InfiniteAdeleRing E) × (n' × q → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × q)).rationalVectors.range)}
  [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  {θ₁ : W.spaceOfData (pairSigns s' s₁) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom U).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom U).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom U).rationalVectors ν₀ θ₀)

/-- **The real zero term on a space of maps depends only on `ι` and the span of `k`**: let `D` and
`D'` be base-adapted splittings of `V` over `V₀` with the same core embedding and `k'ᴴ J k = 0`, for
instance with the columns of `k'` among those of `k`. Then the induced splittings of `Hom(V, U)`
over `Hom(V₀, U)` have the same value at `0` in their real mixed models. -/
theorem IsBaseAdapted.mixedModel_homSource_slice_zero_eq (hD : IsBaseAdapted V V₀ D)
    {D' : IsotropicSplitting V.gram V₀.gram q} (hD' : IsBaseAdapted V V₀ D') (hι : D'.ι = D.ι)
    (hk : D'.kᴴ * V.gram * D.k = 0) (hT0 : (D.homSource U).slice W μ θ θ₀ 0 ≠ 0)
    (hT'0 : (D'.homSource U).slice W μ' θ θ₀ 0 ≠ 0) :
    ((isAdapted_homSource D' U hD').mixedModel W h₄ h₇
        ((D'.homSource U).isMixedLaw_slice W μ' hθ hθ₀) hT'0).slice 0 =
      ((isAdapted_homSource D U hD).mixedModel W h₄ h₇
        ((D.homSource U).isMixedLaw_slice W μ hθ hθ₀) hT0).slice 0 := by
  refine (isAdapted_homSource D U hD).mixedModel_slice_zero_eq_of_apply_zero_eq W h₄ h₇ _ _ _
    (isAdapted_homSource D' U hD') _ ?_
  rw [slice_zero, slice_zero, D.zeroTerm_homSource_eq_of_ι_eq U W μ μ' h₄ h₇ hθ hθ₀ hι hk]

/-- **Real zero terms on a space of maps in stages**: let `D` be a base-adapted splitting of `V`
over `V₀` and `D'` one of `V₀` over `V₁`. The value at `0` in the real mixed model of the splitting
of `Hom(V, U)` over `Hom(V₁, U)` induced by `D ∘ D'` is the value at `0` in that of the one induced
by `D`, followed by the value at `0` in that of the one induced by `D'`. -/
theorem IsBaseAdapted.mixedModel_homSource_comp_slice_zero (hD : IsBaseAdapted V V₀ D)
    {D' : IsotropicSplitting V₀.gram V₁.gram q} (hD' : IsBaseAdapted V₀ V₁ D')
    {μ'' : Measure (((n' × (p ⊕ q) → InfiniteAdeleRing E) × (n' × (p ⊕ q) → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × (p ⊕ q))).rationalVectors.range)}
    [IsProbabilityMeasure μ''] [μ''.IsAddRightInvariant]
    {ν₁ : Measure (((n' × n₁ → InfiniteAdeleRing E) × (n' × n₁ → 𝔸ᶠ[E])) ⧸
      (V₁.hom U).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    (hθ₁ : IsThetaFunctional (V₁.hom U).rationalVectors ν₁ θ₁)
    (hT0 : (D.homSource U).slice W μ θ θ₀ 0 ≠ 0) (hT'0 : (D'.homSource U).slice W μ' θ₀ θ₁ 0 ≠ 0)
    (hT''0 : ((D.comp D').homSource U).slice W μ'' θ θ₁ 0 ≠ 0) :
    ((isAdapted_homSource (D.comp D') U (hD.comp hD')).mixedModel W h₄ h₇
        (((D.comp D').homSource U).isMixedLaw_slice W μ'' hθ hθ₁) hT''0).slice 0 =
      ((isAdapted_homSource D' U hD').mixedModel W h₄ h₇
          ((D'.homSource U).isMixedLaw_slice W μ' hθ₀.isLatticeInvariant hθ₁) hT'0).slice 0 ∘L
        ((isAdapted_homSource D U hD).mixedModel W h₄ h₇
          ((D.homSource U).isMixedLaw_slice W μ hθ hθ₀) hT0).slice 0 := by
  refine (isAdapted_homSource D U hD).mixedModel_slice_zero_eq_comp W h₄ h₇ _ _ _
    (isAdapted_homSource D' U hD') _ _ (isAdapted_homSource (D.comp D') U (hD.comp hD')) _ ?_
  rw [slice_zero, slice_zero, slice_zero,
    D.zeroTerm_homSource_comp U W μ μ' h₄ h₇ hθ hθ₀ D' μ'' hθ₁]

end Hom

end IsotropicSplitting

end TauCeti
