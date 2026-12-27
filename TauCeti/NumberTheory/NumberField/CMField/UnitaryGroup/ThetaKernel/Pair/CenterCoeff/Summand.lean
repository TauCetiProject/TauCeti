/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.CenterCoeff
import TauCeti.LinearAlgebra.Matrix.Block.Congruence
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.RationalFrameStabilizer

/-!
# Fourier coefficients of theta lifts at the Gram matrix of a summand

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀`. The Fourier coefficient
along the centre of the unipotent radical of `D`, at `j ξ* J_T ξ`, of a theta lift from `G(T)` is an
integral of the term of the rational matrix `ξ` over `Stab(ξ)(E) \ G(T)`
(`TauCeti.IsotropicSplitting.centerCoeff_eq_integral_rationalFrameStabilizer`). This file
specializes this formula in two cases where the stabilizer is known:

* `T = V₁ ⊕ V₂` and `ξ = (1; 0)`, with Gram matrix that of `V₁`: the stabilizer is the group of
  rational points of `V₂`
  (`TauCeti.FramedHermitianSpace.rationalFrameStabilizer_fromRows_one_zero`);
* `ξ` has a right inverse: the stabilizer is trivial
  (`TauCeti.FramedHermitianSpace.rationalFrameStabilizer_eq_bot_of_mul_eq_one`), and the integral is
  over all of `G(T)`.

For `ξ = 1` and `T = V₁` the second coefficient has the same index `j J₁` as the first, so the two
formulas express the coefficients of the theta lifts from `G(V₁ ⊕ V₂)` and from `G(V₁)` at a common
index.

## Main results

* `TauCeti.IsotropicSplitting.centerCoeff_sum_eq_integral`: the coefficient at the Gram matrix of a
  summand.
* `TauCeti.IsotropicSplitting.centerCoeff_eq_integral_of_mul_eq_one`: the coefficient at the Gram
  matrix of `ξ`, for `ξ` with a right inverse.

## References

Adapted from the unfolding step of `New.Exchange.exists_centreCoeff_eq_mul_of_isPeriodIdentity` in
`src/New/Determinant/Exchange/LargeTriple.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There the
theta lifts are those of constant functions on standard data.
-/

public section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' n₁ n₂ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype n₁]
  [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {Φ : CMType E} (W : WeilData Φ)
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Fourier coefficients at the Gram matrix of a summand.** The coefficient at `j J₁` of the
theta lift from an orthogonal sum `V₁ ⊕ V₂`, for the Gram matrix `J₁` of `V₁`, is the integral over
`Γ₂ \ G(V₁ ⊕ V₂)` of the term at the first columns `(1; 0)`, where `Γ₂` is the group of rational
points of `V₂`. The hypotheses are those of
`TauCeti.IsotropicSplitting.centerCoeff_eq_integral_rationalFrameStabilizer`. -/
theorem centerCoeff_sum_eq_integral (D : IsotropicSplitting V.gram V₀.gram n₁)
    (V₁ : FramedHermitianSpace E s₁) (V₂ : FramedHermitianSpace E s₂)
    (μ : Measure ((((n₁ ⊕ n₂) × n₁ → InfiniteAdeleRing E) × ((n₁ ⊕ n₂) × n₁ → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E ((n₁ ⊕ n₂) × n₁)).rationalVectors.range))
    [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns (Sum.elim s₁ s₂) s) →L[ℂ] ℂ}
    {θ₀ : W.spaceOfData (pairSigns (Sum.elim s₁ s₂) s₀) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (V.hom (V₁.sum V₂)).rationalVectors θ)
    {ν₀ : Measure ((((n₁ ⊕ n₂) × n₀ → InfiniteAdeleRing E) × ((n₁ ⊕ n₂) × n₀ → 𝔸ᶠ[E])) ⧸
      (V₀.hom (V₁.sum V₂)).rationalVectors.range)}
    [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
    (hθ₀ : IsThetaFunctional (V₀.hom (V₁.sum V₂)).rationalVectors ν₀ θ₀)
    {ν : Measure (adelicUnitaryGroup E (Sum.elim s₁ s₂))} [ν.IsHaarMeasure]
    {f : W.spaceOfData (pairSigns (Sum.elim s₁ s₂) s)} {g : adelicUnitaryGroup E s}
    {y : adelicUnitaryGroup E (Sum.elim s₁ s₂) → ℂ}
    (hf : D.HasIntegrableTerms (V₁.sum V₂) W μ θ θ₀ a b h₄ h₇
      ((V₁.sum V₂).rationalPoints.cutoffMeasure ν) f g y)
    (hy : Measurable y) (hΓ : ∀ γ ∈ (V₁.sum V₂).rationalPoints, ∀ h, y (γ * h) = y h) :
    let Γ₂ := V₂.rationalPoints.map ((adelicUnitaryGroup.sumHom E s₁ s₂).comp (MonoidHom.inr _ _))
    Integrable (fun h ↦ D.thetaTerm (V₁.sum V₂) W μ θ θ₀ a b h₄ h₇ f g (fromRows 1 0) h * y h)
        (Γ₂.cutoffMeasure ν) ∧
      D.centerCoeff (W.j • V₁.gram)
          (fun k ↦ ∫ h, θ (W.pairWeilRep s (Sum.elim s₁ s₂) a b h₄ h₇ (k, h) f) * y h
            ∂(V₁.sum V₂).rationalPoints.cutoffMeasure ν) g =
        ∫ h, D.thetaTerm (V₁.sum V₂) W μ θ θ₀ a b h₄ h₇ f g (fromRows 1 0) h * y h
          ∂Γ₂.cutoffMeasure ν := by
  have h_gram : (fromRows 1 0 : Matrix (n₁ ⊕ n₂) n₁ E)ᴴ * (V₁.sum V₂).gram * fromRows 1 0 =
      V₁.gram := by
    simp [gram_sum, conjTranspose_fromRows_mul_fromBlocks_mul_fromRows]
  have h := D.centerCoeff_eq_integral_rationalFrameStabilizer (V₁.sum V₂) W μ a b h₄ h₇ hθ hθ₀ hf hy
    hΓ (ξ := fromRows 1 0) (by rw [h_gram]; exact V₁.isUnit_gram)
  rwa [h_gram, rationalFrameStabilizer_fromRows_one_zero] at h

/-- **Fourier coefficients at invertible matrices.** If the rational matrix `ξ` has a right inverse,
its rational stabilizer is trivial, and the Fourier coefficient at `j ξ* J_T ξ` of the theta lift is
the integral of the term of `ξ` over the whole group `G(s′)`. The other hypotheses are those of
`TauCeti.IsotropicSplitting.centerCoeff_eq_integral_rationalFrameStabilizer`. -/
theorem centerCoeff_eq_integral_of_mul_eq_one (D : IsotropicSplitting V.gram V₀.gram p)
    (T : FramedHermitianSpace E s')
    (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
    [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
    {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
      (V₀.hom T).rationalVectors.range)}
    [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
    (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
    {ν : Measure (adelicUnitaryGroup E s')} [ν.IsHaarMeasure]
    {f : W.spaceOfData (pairSigns s' s)} {g : adelicUnitaryGroup E s}
    {y : adelicUnitaryGroup E s' → ℂ}
    (hf : D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ (T.rationalPoints.cutoffMeasure ν) f g y)
    (hy : Measurable y) (hΓ : ∀ γ ∈ T.rationalPoints, ∀ h, y (γ * h) = y h) {ξ : Matrix n' p E}
    (hξ : IsUnit (ξᴴ * T.gram * ξ)) {η : Matrix p n' E} (hη : ξ * η = 1) :
    Integrable (fun h ↦ D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h) ν ∧
      D.centerCoeff (W.j • (ξᴴ * T.gram * ξ))
          (fun k ↦ ∫ h, θ (W.pairWeilRep s s' a b h₄ h₇ (k, h) f) * y h
            ∂T.rationalPoints.cutoffMeasure ν) g =
        ∫ h, D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h ∂ν := by
  have h := D.centerCoeff_eq_integral_rationalFrameStabilizer T W μ a b h₄ h₇ hθ hθ₀ hf hy hΓ hξ
  rwa [T.rationalFrameStabilizer_eq_bot_of_mul_eq_one hη, Subgroup.cutoffMeasure,
    Measure.cutoffMeasure_count_of_subsingleton] at h

end IsotropicSplitting

end TauCeti
