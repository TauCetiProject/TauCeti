/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Circle
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex

/-!
# Forms on the Morse chains of the circle

On the circle `S¹ = ℝ ⧸ 2πℤ`, let `f = δ cos (2 (θ - r))` with `δ > 0` (`TauCeti.circleCosTwo`),
with an arbitrary adapted pseudo-gradient and orientation data, and let `[S¹]` be the fundamental
chain for an orientation of the circle. This file shows that a linear form `α` of degree one on
the Morse chains with coefficients in a commutative ring `R` that vanishes on `[S¹]` is a
coboundary `η ∘ ∂` with `η` of degree zero
(`TauCeti.IsAdaptedPseudoGradient.exists_eq_comp_signedMorseBoundary_circleCosTwo`). The two
maxima `p₀`, `p₁` are joined to the minimum `q₀` by trajectories whose signs `c₀`, `c₁` satisfy
`σ₀ c₀ + σ₁ c₁ = 0`, the coefficient of `q₀` in `∂ [S¹] = 0`, where `σⱼ` are the fundamental signs
(`TauCeti.IsAdaptedPseudoGradient.fundamentalSign_mul_signedMorseBoundaryCoeff_add_circleCosTwo`);
so `η` can be taken to be a multiple of the dual form of `q₀`.

In degree zero, a linear form `η` vanishing on boundaries, `η ∘ ∂ = 0`, is a multiple of the
augmentation `ε`
(`TauCeti.IsAdaptedPseudoGradient.eq_smul_signedMorseAugmentation_circleCosTwo`), which is
`H⁰(S¹; R) = R` at the level of forms: the boundary coefficients of `p₀` at the two minima,
weighted by their augmentation signs `aᵢ`, are opposite signs, so `η ∘ ∂ = 0` at `p₀` forces
`η(q₁) a₁ = η(q₀) a₀`.

It also provides a linear form of degree one, and an integral Morse cochain of degree one, taking
the value `1` on `[S¹]`: the dual form of the maximum `p₀` weighted by its fundamental sign.

## Main results

* `TauCeti.lapply_circleCosTwoMaxCrit_single_eq_zero`: the dual form of a maximum has degree one.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_eq_comp_signedMorseBoundary_circleCosTwo`: a form of degree one vanishing on `[S¹]` is a
  coboundary.
* `eq_smul_signedMorseAugmentation_circleCosTwo`: a form of degree zero vanishing on boundaries is
  a multiple of the augmentation.
* `exists_apply_signedMorseFundamentalChain_eq_one_circleCosTwo`,
  `exists_signedMorseCochainExtension_apply_eq_one_circleCosTwo`: a form, and an integral cochain,
  of degree one taking the value `1` on `[S¹]`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (Morse cohomology).
-/

public section

open Module
open scoped Manifold ContDiff Real

namespace TauCeti

local instance morseCircleCohomologyTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {δ r : ℝ} {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}

/-- The dual form of a maximum of the circle has degree one. -/
theorem lapply_circleCosTwoMaxCrit_single_eq_zero (hδ : 0 < δ) {R : Type*} [CommRing R]
    (i : Fin 2) {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)}
    (hp : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 1) :
    Finsupp.lapply (R := R) (M := R) (circleCosTwoMaxCrit δ r i) (Finsupp.single p 1) = 0 := by
  have hne : circleCosTwoMaxCrit δ r i ≠ p := by
    rintro rfl
    exact hp (manifoldMorseIndex_circleCosTwoMaxCrit hδ r i)
  simp [hne.symm]

namespace IsAdaptedPseudoGradient

/-- **Forms of degree one vanishing on the fundamental chain are coboundaries on the circle.** For
`δ > 0`, every adapted pseudo-gradient of `θ ↦ δ cos (2 (θ - r))`, all orientation data and every
orientation `oS` of the circle, a linear form `α` of degree one on the Morse chains with
coefficients in a commutative ring `R`, vanishing on the fundamental chain `[S¹]`, is the
coboundary `η ∘ ∂` of a linear form `η` of degree zero. -/
theorem exists_eq_comp_signedMorseBoundary_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) {R : Type*} [CommRing R]
    {α : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R}
    (hα : ∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 1 → α (Finsupp.single p 1) = 0)
    (hα₀ : α (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 0) :
    ∃ η : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R,
      (∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 0 → η (Finsupp.single p 1) = 0) ∧
      α = η ∘ₗ hX.signedMorseBoundary 𝔬 hf R := by
  classical
  set q₀ := circleCosTwoMinCrit δ r 0
  set σ : Fin 2 → R := fun j ↦ (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r j) : R)
  set c : Fin 2 → R := fun j ↦ (hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) q₀ : R)
  set a : Fin 2 → R := fun j ↦ α (Finsupp.single (circleCosTwoMaxCrit δ r j) 1)
  have hσ (j : Fin 2) : σ j * σ j = 1 :=
    fundamentalSign_mul_self (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r j)
  have hc (j : Fin 2) : c j * c j = 1 := signedMorseBoundaryCoeff_mul_self_circleCosTwo hδ hX 𝔬 0 j
  have hS := signedMorseFundamentalChain_circleCosTwo hδ hX 𝔬 oS hf R
  -- Since `[S¹]` is a cycle, `σ₀ c₀ + σ₁ c₁ = 0`.
  have hcyc : σ 0 * c 0 + σ 1 * c 1 = 0 :=
    fundamentalSign_mul_signedMorseBoundaryCoeff_add_circleCosTwo hδ hX 𝔬 oS hf R
  have hlin (p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)) (s : R) :
      α (Finsupp.single p s) = s * α (Finsupp.single p 1) := by
    have h := map_smul α s (Finsupp.single p 1)
    rwa [Finsupp.smul_single_one, smul_eq_mul] at h
  have hα₀' : σ 0 * a 0 + σ 1 * a 1 = 0 := by
    rwa [hS, map_add, hlin _ (σ 0), hlin _ (σ 1)] at hα₀
  refine ⟨(a 1 * c 1) • Finsupp.lapply q₀, fun p hp ↦ ?_, Finsupp.lhom_ext fun x b ↦ ?_⟩
  · have hpq : p ≠ q₀ := by
      rintro rfl
      exact hp (manifoldMorseIndex_circleCosTwoMinCrit hδ r 0)
    simp [hpq]
  obtain ⟨j, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r x
  · rw [hlin]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lapply_apply,
      signedMorseBoundary_single_apply, smul_eq_mul]
    -- The values at `p₀` and `p₁`, with `σ₀ a₀ + σ₁ a₁ = 0` and `σ₀ c₀ + σ₁ c₁ = 0`; `change`
    -- folds the values into the local abbreviations `a` and `c`.
    match j with
    | 0 =>
      change b * a 0 = a 1 * c 1 * (b * c 0)
      linear_combination b * (σ 0 * hα₀' - a 1 * σ 0 * c 1 * hcyc + a 1 * σ 0 * σ 1 * hc 1 +
        a 1 * c 0 * c 1 * hσ 0 - a 0 * hσ 0)
    | 1 =>
      change b * a 1 = a 1 * c 1 * (b * c 1)
      linear_combination -(b * a 1 * hc 1)
  · have hx : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) (circleCosTwoMinCrit δ r j) = 0 :=
      manifoldMorseIndex_circleCosTwoMinCrit hδ r j
    have hcoeff : hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMinCrit δ r j) q₀ = 0 :=
      signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (by
        rw [hx, manifoldMorseIndex_circleCosTwoMinCrit hδ]; exact zero_ne_one)
    rw [hlin, hα _ (by rw [hx]; exact zero_ne_one)]
    simp [hcoeff]

/-- **Forms of degree zero vanishing on boundaries are multiples of the augmentation on the
circle.** For `δ > 0`, every adapted pseudo-gradient of `θ ↦ δ cos (2 (θ - r))` and all
orientation data, a linear form `η` of degree zero on the Morse chains with coefficients in a
commutative ring `R` with `η ∘ ∂ = 0` is the multiple `η(q₀) a₀ • ε` of the augmentation `ε`, where
`a₀ = ±1` is the augmentation sign of the minimum `q₀`. This is `H⁰(S¹; R) = R`, at the level of
forms. -/
theorem eq_smul_signedMorseAugmentation_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r))
    {R : Type*} [CommRing R] {η : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R}
    (hη : ∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 0 → η (Finsupp.single p 1) = 0)
    (hη₀ : η ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0) :
    η = (η (Finsupp.single (circleCosTwoMinCrit δ r 0) 1) *
        𝔬.augmentationSign (circleCosTwoMinCrit δ r 0)) • 𝔬.signedMorseAugmentation R := by
  classical
  set q := circleCosTwoMinCrit δ r
  set a : Fin 2 → R := fun i ↦ (𝔬.augmentationSign (q i) : R)
  set c : Fin 2 → R := fun i ↦ (hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r 0) (q i) : R)
  set b : Fin 2 → R := fun i ↦ η (Finsupp.single (q i) 1)
  have hlin (x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)) (s : R) :
      η (Finsupp.single x s) = s * η (Finsupp.single x 1) := by
    have h := map_smul η s (Finsupp.single x 1)
    rwa [Finsupp.smul_single_one, smul_eq_mul] at h
  have hmax (j : Fin 2) : η (Finsupp.single (circleCosTwoMaxCrit δ r j) 1) = 0 :=
    hη _ (by rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ]; exact one_ne_zero)
  have ha (i : Fin 2) : a i * a i = 1 :=
    𝔬.augmentationSign_mul_self (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
  -- The weighted boundary coefficients of `p₀` at `q₀` and `q₁` are `ε` and `-ε`, for `ε = ±1`.
  obtain ⟨ε, hε, hεc⟩ :=
    hX.exists_augmentationSign_mul_signedMorseBoundaryCoeff_circleCosTwo_eq hδ 𝔬
  have hε₂ : (ε 0 : R) * ε 0 = 1 := by rcases hε 0 with h | h <;> simp [h]
  have hc₀ : a 0 * c 0 = ε 0 := by simpa [a, c] using congrArg (Int.cast : ℤ → R) (hεc 0 0)
  have hc₁ : a 1 * c 1 = -ε 0 := by simpa [a, c] using congrArg (Int.cast : ℤ → R) (hεc 1 0)
  -- `η ∘ ∂` vanishes at `p₀`: `b₀ c₀ + b₁ c₁ = 0`.
  have hcyc : b 0 * c 0 + b 1 * c 1 = 0 := by
    have hdec : η = ∑ i : Fin 2, b i • Finsupp.lapply (q i) := by
      refine Finsupp.lhom_ext fun x s ↦ ?_
      obtain ⟨j, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r x
      · rw [hlin, hmax]
        fin_cases j <;> simp [q]
      · rw [hlin]
        fin_cases j <;> simp [q, b, mul_comm]
    have h := LinearMap.congr_fun hη₀ (Finsupp.single (circleCosTwoMaxCrit δ r 0) 1)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at h
    conv_lhs at h => rw [hdec]
    simpa [Fin.sum_univ_two, signedMorseBoundary_single_apply, c, mul_comm] using h
  -- The key relation `η(q₁) a₁ = η(q₀) a₀`: as `aᵢ² = ε² = 1`, `c₀ = a₀ ε` and `c₁ = -a₁ ε`, so
  -- `hcyc` reads `ε (b₀ a₀ - b₁ a₁) = 0`.
  have hkey : b 1 * a 1 = b 0 * a 0 := by
    linear_combination -(ε 0 : R) * hcyc + ε 0 * b 0 * (a 0 * hc₀ - c 0 * ha 0) +
      ε 0 * b 1 * (a 1 * hc₁ - c 1 * ha 1) + (b 0 * a 0 - b 1 * a 1) * hε₂
  refine Finsupp.lhom_ext fun x s ↦ ?_
  obtain ⟨j, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r x
  · rw [hlin, hmax, LinearMap.smul_apply, MorseOrientation.signedMorseAugmentation_single,
      𝔬.augmentationSign_of_morseIndex_ne_zero (q := circleCosTwoMaxCrit δ r j) (by
        rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ]; exact one_ne_zero)]
    simp
  · rw [hlin, LinearMap.smul_apply, MorseOrientation.signedMorseAugmentation_single, smul_eq_mul]
    -- `change` folds the values into the local abbreviations `a` and `b`, for each label.
    fin_cases j
    · change s * b 0 = b 0 * a 0 * (s * a 0)
      linear_combination -(s * b 0) * ha 0
    · change s * b 1 = b 0 * a 0 * (s * a 1)
      linear_combination s * a 1 * hkey - s * b 1 * ha 1


/-- The circle carries a linear form of degree one taking the value `1` on the fundamental chain:
the dual of the maximum `p₀` weighted by its fundamental sign. -/
theorem exists_apply_signedMorseFundamentalChain_eq_one_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (R : Type*) [CommRing R] :
    ∃ u : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R,
      (∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 1 → u (Finsupp.single p 1) = 0) ∧
      u (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1 := by
  refine ⟨(hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 0) : R) •
    Finsupp.lapply (circleCosTwoMaxCrit δ r 0), fun p hp ↦ ?_, ?_⟩
  · rw [LinearMap.smul_apply, lapply_circleCosTwoMaxCrit_single_eq_zero hδ 0 hp, smul_zero]
  · simp [fundamentalSign_mul_self (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r 0)]

/-- The circle carries an integral Morse cochain of degree one whose extension takes the value `1`
on the fundamental chain. -/
theorem exists_signedMorseCochainExtension_apply_eq_one_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (R : Type*) [CommRing R] :
    ∃ a : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] R,
      signedMorseCochainExtension _ R 1 a (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1 := by
  obtain ⟨u, hu, hu₁⟩ :=
    exists_apply_signedMorseFundamentalChain_eq_one_circleCosTwo hδ hX 𝔬 oS hf R
  exact ⟨signedMorseCochainRestriction _ R 1 u, by
    rw [signedMorseCochainExtension_signedMorseCochainRestriction 1 hu, hu₁]⟩

end IsAdaptedPseudoGradient

end TauCeti
