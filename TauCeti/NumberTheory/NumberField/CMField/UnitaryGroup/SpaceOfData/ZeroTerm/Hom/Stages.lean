/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Stages

/-!
# Zero terms of spaces of maps in stages and along another frame

Let `D = (k, l, ι)` be an isotropic splitting of a framed hermitian space `V` over `V₀`, and let
`T` be a framed hermitian space. The zero term of the splitting of `Hom(V, T)` over `Hom(V₀, T)`
induced by `D` (`TauCeti.IsotropicSplitting.homSource`) is a mean over adelic translations along the
maps that factor through the span of `k`. So it depends only on this span and on `ι`, and for a
splitting `D'` of `V₀` over `V₁` the zero term of the composite `D ∘ D'` is the zero term for `D`
followed by the one for `D'`.

For base-adapted splittings the same holds for the real zero terms, the values at `0` in the real
mixed models of the induced splittings (`TauCeti.IsotropicSplitting.IsAdapted.mixedModel`), since
these are determined by the zero terms. In particular hyperbolic planes can be removed from `V` one
at a time or all at once.

## Main results

* `TauCeti.IsotropicSplitting.zeroTerm_homSource_eq_of_ι_eq`: two splittings of `V` over `V₀` with
  the same core embedding and `kᴴ J k' = 0` induce the same zero term.
* `TauCeti.IsotropicSplitting.zeroTerm_homSource_comp`: the zero term induced by a composite
  splitting is the composite of the zero terms.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.mixedModel_homSource_slice_zero_eq_of_ι_eq`,
  `TauCeti.IsotropicSplitting.IsBaseAdapted.mixedModel_homSource_slice_zero_eq_comp`: the same for
  the real zero terms of base-adapted splittings.

## References

Ported from `New.Space.Splitting.zeroTerm_homSource_congr` and
`New.Space.Splitting.zeroTerm_homSource_comp` in `src/Lib/Weil/DualPair/MixedModel.lean`, and
`New.Exchange.realSlice_zero_congr` and `New.Exchange.realSlice_zero_comp` in
`src/New/Determinant/Exchange/RemovingPlanes.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). The source
fixes `θ` and `θ₀` to be the canonical theta functionals; here `θ` is any lattice invariant form,
and the forms on the cores are any theta functionals. The source of the real statements asks the
columns of `k'` to be among those of `k`; here `k'ᴴ J k = 0` suffices.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n₁ n' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {s₁ : n₁ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {V₁ : FramedHermitianSpace E s₁}
  (D : IsotropicSplitting V.gram V₀.gram p) (T : FramedHermitianSpace E s')
  {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  (μ' : Measure (((n' × q → InfiniteAdeleRing E) × (n' × q → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × q)).rationalVectors.range))
  [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  {θ₁ : W.spaceOfData (pairSigns s' s₁) →L[ℂ] ℂ} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include h₄ h₇ hθ hθ₀ in
/-- **The induced zero term depends only on `ι` and the span of `k`**: let `D'` be a splitting of
`V` over `V₀` along `q` with the same core embedding as `D` and `k'ᴴ J k = 0`. Then `D` and `D'`
induce the same zero term on `Hom(V, T)`. Here `E` contains primitive fourth and seventh roots of
unity, `θ` is invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of
`Hom(V₀, T)`, and the means are taken against right-invariant probability measures. -/
theorem zeroTerm_homSource_eq_of_ι_eq {D' : IsotropicSplitting V.gram V₀.gram q}
    (hι : D'.ι = D.ι) (hk : D'.kᴴ * V.gram * D.k = 0) :
    (D'.homSource T).zeroTerm W μ' θ θ₀ = (D.homSource T).zeroTerm W μ θ θ₀ := by
  refine (D.homSource T).zeroTerm_eq_of_ι_eq W μ μ' hθ h₄ h₇ hθ₀ ?_ ?_
  · simp only [homSource_ι, ιCoord_def, hι]
  · -- The product of the frames is `J_T⁻¹ ⊗ (k'ᴴ J k)ᵀ`.
    have hk' : D'.lCoord * D.k = 0 := by rwa [lCoord_def]
    rw [← lCoord_def]
    simp only [homSource_lCoord, homSource_k, ← mul_kronecker_mul, ← transpose_mul, hk',
      transpose_zero, kronecker_zero]

include h₄ h₇ hθ hθ₀ in
/-- **Induced zero terms in stages**: for splittings `D` of `V` over `V₀` along `p` and `D'` of `V₀`
over `V₁` along `q`, the zero term on `Hom(V, T)` induced by `D ∘ D'` is the zero term induced by
`D` followed by the zero term induced by `D'`. Here `E` contains primitive fourth and seventh roots
of unity, `θ` is invariant under the rational vectors of `Hom(V, T)`, `θ₀` and `θ₁` are theta
functionals of `Hom(V₀, T)` and `Hom(V₁, T)`, and the means are taken against right-invariant
probability measures. -/
theorem zeroTerm_homSource_comp (D' : IsotropicSplitting V₀.gram V₁.gram q)
    (μ'' : Measure (((n' × (p ⊕ q) → InfiniteAdeleRing E) × (n' × (p ⊕ q) → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × (p ⊕ q))).rationalVectors.range))
    [IsProbabilityMeasure μ''] [μ''.IsAddRightInvariant]
    {ν₁ : Measure (((n' × n₁ → InfiniteAdeleRing E) × (n' × n₁ → 𝔸ᶠ[E])) ⧸
      (V₁.hom T).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    (hθ₁ : IsThetaFunctional (V₁.hom T).rationalVectors ν₁ θ₁) :
    ((D.comp D').homSource T).zeroTerm W μ'' θ θ₁ =
      (D'.homSource T).zeroTerm W μ' θ₀ θ₁ ∘L (D.homSource T).zeroTerm W μ θ θ₀ := by
  -- The two induced splittings compose to a splitting along `n' × p ⊕ n' × q`.
  let μC : Measure (((n' × p ⊕ n' × q → InfiniteAdeleRing E) × (n' × p ⊕ n' × q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × p ⊕ n' × q)).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μC := ⟨Measure.addHaarMeasure_self⟩
  rw [← zeroTerm_comp W μ μ' hθ h₄ h₇ hθ₀ hθ₁ (D.homSource T) (D'.homSource T) μC]
  refine zeroTerm_eq_of_ι_eq W μC μ'' hθ h₄ h₇ hθ₁ _ ?_ ?_
  · simp only [comp_ι, homSource_ι, ιCoord_comp, ← mul_kronecker_mul, Matrix.one_mul,
      transpose_mul]
  · -- The frame of the composite of the induced splittings is orthogonal to that of `D ∘ D'`.
    rw [← lCoord_def]
    simp [lCoord_comp, fromRows_mul, ← mul_kronecker_mul, ← transpose_mul, Matrix.mul_assoc]

/-! ### Real zero terms -/

section Real

variable {D μ μ'} [DecidableEq (InfinitePlace E)]

/-- **The real zero term on a space of maps depends only on `ι` and the span of `k`**: let `D` and
`D'` be base-adapted splittings of `V` over `V₀` with the same core embedding and `k'ᴴ J k = 0`, for
instance with the columns of `k'` among those of `k`. Then the induced splittings of `Hom(V, T)`
over `Hom(V₀, T)` have the same value at `0` in their real mixed models. -/
theorem IsBaseAdapted.mixedModel_homSource_slice_zero_eq_of_ι_eq (hD : IsBaseAdapted V V₀ D)
    {D' : IsotropicSplitting V.gram V₀.gram q} (hD' : IsBaseAdapted V V₀ D') (hι : D'.ι = D.ι)
    (hk : D'.kᴴ * V.gram * D.k = 0) (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0)
    (hT'0 : (D'.homSource T).slice W μ' θ θ₀ 0 ≠ 0) :
    ((isAdapted_homSource D' T hD').mixedModel W h₄ h₇
        ((D'.homSource T).isMixedLaw_slice W μ' hθ hθ₀) hT'0).slice 0 =
      ((isAdapted_homSource D T hD).mixedModel W h₄ h₇
        ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0).slice 0 := by
  refine (isAdapted_homSource D T hD).mixedModel_slice_zero_eq_of_apply_zero_eq W h₄ h₇ _ _ _
    (isAdapted_homSource D' T hD') _ ?_
  rw [slice_zero, slice_zero, D.zeroTerm_homSource_eq_of_ι_eq T W μ μ' h₄ h₇ hθ hθ₀ hι hk]

/-- **Real zero terms on a space of maps in stages**: let `D` be a base-adapted splitting of `V`
over `V₀` and `D'` one of `V₀` over `V₁`. The value at `0` in the real mixed model of the splitting
of `Hom(V, T)` over `Hom(V₁, T)` induced by `D ∘ D'` is the value at `0` in that of the one induced
by `D`, followed by the value at `0` in that of the one induced by `D'`. -/
theorem IsBaseAdapted.mixedModel_homSource_slice_zero_eq_comp (hD : IsBaseAdapted V V₀ D)
    {D' : IsotropicSplitting V₀.gram V₁.gram q} (hD' : IsBaseAdapted V₀ V₁ D')
    {μ'' : Measure (((n' × (p ⊕ q) → InfiniteAdeleRing E) × (n' × (p ⊕ q) → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × (p ⊕ q))).rationalVectors.range)}
    [IsProbabilityMeasure μ''] [μ''.IsAddRightInvariant]
    {ν₁ : Measure (((n' × n₁ → InfiniteAdeleRing E) × (n' × n₁ → 𝔸ᶠ[E])) ⧸
      (V₁.hom T).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    (hθ₁ : IsThetaFunctional (V₁.hom T).rationalVectors ν₁ θ₁)
    (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0) (hT'0 : (D'.homSource T).slice W μ' θ₀ θ₁ 0 ≠ 0)
    (hT''0 : ((D.comp D').homSource T).slice W μ'' θ θ₁ 0 ≠ 0) :
    ((isAdapted_homSource (D.comp D') T (hD.comp hD')).mixedModel W h₄ h₇
        (((D.comp D').homSource T).isMixedLaw_slice W μ'' hθ hθ₁) hT''0).slice 0 =
      ((isAdapted_homSource D' T hD').mixedModel W h₄ h₇
          ((D'.homSource T).isMixedLaw_slice W μ' hθ₀.isLatticeInvariant hθ₁) hT'0).slice 0 ∘L
        ((isAdapted_homSource D T hD).mixedModel W h₄ h₇
          ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0).slice 0 := by
  refine (isAdapted_homSource D T hD).mixedModel_slice_zero_eq_comp W h₄ h₇ _ _ _
    (isAdapted_homSource D' T hD') _ _ (isAdapted_homSource (D.comp D') T (hD.comp hD')) _ ?_
  rw [slice_zero, slice_zero, slice_zero,
    D.zeroTerm_homSource_comp T W μ μ' h₄ h₇ hθ hθ₀ D' μ'' hθ₁]

end Real

end IsotropicSplitting

end TauCeti
