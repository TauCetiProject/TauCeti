/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Circle
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex

/-!
# Forms of top degree on the Morse chains of the circle

On the circle `S¹ = ℝ ⧸ 2πℤ`, let `f = δ cos (2 (θ - r))` with `δ > 0` (`TauCeti.circleCosTwo`),
with an arbitrary adapted pseudo-gradient and orientation data, and let `[S¹]` be the fundamental
chain for an orientation of the circle. This file shows that a linear form `α` of degree one on
the Morse chains with coefficients in a commutative ring `R` that vanishes on `[S¹]` is a
coboundary `η ∘ ∂` with `η` of degree zero
(`TauCeti.IsAdaptedPseudoGradient.exists_eq_comp_signedMorseBoundary_circleCosTwo`). The two
maxima `p₀`, `p₁` are joined to the minimum `q₀` by trajectories whose signs `c₀`, `c₁` satisfy
`σ₀ c₀ + σ₁ c₁ = 0`, the coefficient of `q₀` in `∂ [S¹] = 0`, where `σⱼ` are the fundamental signs;
so `η` can be taken to be a multiple of the dual form of `q₀`.

It also provides a linear form of degree one, and an integral Morse cochain of degree one, taking
the value `1` on `[S¹]`: the dual form of the maximum `p₀` weighted by its fundamental sign.

## Main results

* `TauCeti.lapply_circleCosTwoMaxCrit_single_eq_zero`: the dual form of a maximum has degree one.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_eq_comp_signedMorseBoundary_circleCosTwo`: a form of degree one vanishing on `[S¹]` is a
  coboundary.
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

/-- The fundamental chain of the circle is `σ₀ p₀ + σ₁ p₁`, for the fundamental signs `σⱼ` of the
two maxima `pⱼ`: the minima have index `0`. -/
private theorem signedMorseFundamentalChain_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (R : Type*) [Ring R] :
    hX.signedMorseFundamentalChain 𝔬 oS hf R =
      Finsupp.single (circleCosTwoMaxCrit δ r 0)
          (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 0) : R) +
        Finsupp.single (circleCosTwoMaxCrit δ r 1)
          (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 1) : R) := by
  ext x
  obtain ⟨j, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r x
  · fin_cases j <;> simp
  · rw [signedMorseFundamentalChain_apply, fundamentalSign_of_morseIndex_ne (by
      rw [manifoldMorseIndex_circleCosTwoMinCrit hδ, finrank_self]; exact zero_ne_one)]
    simp

/-- The boundary coefficients from the two maxima of the circle to a minimum are signs. -/
private theorem signedMorseBoundaryCoeff_mul_self_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) {R : Type*} [CommRing R] (i j : Fin 2) :
    (hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i) : R) *
      hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i) =
        1 := by
  have hε := fundamentalSign_mul_self (R := R) (hX := hX) (𝔬 := 𝔬)
    (oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
    (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r j)
  have hη := 𝔬.augmentationSign_mul_self (R := R) (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
  rw [signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬 i j]
  split_ifs <;> push_cast <;>
    linear_combination hη + (𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R) ^ 2 * hε

/-- The boundary coefficients `cⱼ` from the two maxima `pⱼ` of the circle to the minimum `q₀`
satisfy `σ₀ c₀ + σ₁ c₁ = 0`, for the fundamental signs `σⱼ`: this is the coefficient of `q₀` in
the boundary of the fundamental cycle. -/
private theorem fundamentalSign_mul_signedMorseBoundaryCoeff_add_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (R : Type*) [Ring R] :
    (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 0) : R) *
        hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r 0) (circleCosTwoMinCrit δ r 0) +
      (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 1) : R) *
        hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r 1) (circleCosTwoMinCrit δ r 0) =
      0 := by
  have h := congrArg (· (circleCosTwoMinCrit δ r 0))
    (IsMorseSmale.signedMorseBoundary_signedMorseFundamentalChain (𝔬 := 𝔬) (oM := oS) hf (R := R)
      (hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)))
  simpa [signedMorseFundamentalChain_circleCosTwo hδ hX 𝔬 oS hf R,
    signedMorseBoundary_single_apply] using h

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
