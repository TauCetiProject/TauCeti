/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Circle
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex

/-!
# Forms of degree zero and one on the Morse chains of the circle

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

It also provides a linear form of degree one, and an integral Morse cochain of degree one, taking
the value `1` on `[S¹]`: the dual form of the maximum `p₀` weighted by its fundamental sign.

For integral Morse cochains, a cochain `b` of degree one is a coboundary `a ∘ ∂` exactly when its
value `σ₀ b(p₀) + σ₁ b(p₁)` on `[S¹]` vanishes
(`IsAdaptedPseudoGradient.exists_eq_comp_signedMorseBoundaryAt_iff_sum_eq_zero_circleCosTwo`).

In degree zero, a linear form `η` of degree zero with `η ∘ ∂ = 0` is a multiple of the
augmentation, `(ε(q₀) η(q₀)) • ε`
(`TauCeti.IsAdaptedPseudoGradient.eq_smul_signedMorseAugmentation_circleCosTwo`): the boundary of
the maximum `p₀` is a combination of both minima
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_single_circleCosTwoMaxCrit` in
`TauCeti.Geometry.Manifold.Morse.Boundary.Circle`), with signs making the augmentation vanish on
it.

## Main results

* `TauCeti.lapply_circleCosTwoMaxCrit_single_eq_zero`: the dual form of a maximum has degree one.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_eq_comp_signedMorseBoundary_circleCosTwo`: a form of degree one vanishing on `[S¹]` is a
  coboundary.
* `eq_smul_signedMorseAugmentation_circleCosTwo`: a form of degree zero killing boundaries is a
  multiple of the augmentation.
* `exists_apply_signedMorseFundamentalChain_eq_one_circleCosTwo`,
  `exists_signedMorseCochainExtension_apply_eq_one_circleCosTwo`: a form, and an integral cochain,
  of degree one taking the value `1` on `[S¹]`.
* `exists_eq_comp_signedMorseBoundaryAt_iff_sum_eq_zero_circleCosTwo`: an integral cochain of
  degree one is a coboundary exactly when its value on `[S¹]` vanishes.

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
    FunLike.evalLinearMap R (_ →₀ R) (circleCosTwoMaxCrit δ r i) (Finsupp.single p 1) = 0 := by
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
  refine ⟨(a 1 * c 1) • FunLike.evalLinearMap R (_ →₀ R) q₀, fun p hp ↦ ?_,
    Finsupp.lhom_ext fun x b ↦ ?_⟩
  · have hpq : p ≠ q₀ := by
      rintro rfl
      exact hp (manifoldMorseIndex_circleCosTwoMinCrit hδ r 0)
    simp [hpq]
  obtain ⟨j, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r x
  · rw [hlin]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, FunLike.evalLinearMap_apply,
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


/-- **Forms of degree zero killing boundaries are multiples of the augmentation on the circle.**
For `δ > 0`, every adapted pseudo-gradient of `θ ↦ δ cos (2 (θ - r))` and all orientation data, a
linear form `η` of degree zero on the Morse chains with coefficients in a commutative ring `R` and
with `η ∘ ∂ = 0` is the multiple `(ε(q₀) η(q₀)) • ε` of the augmentation `ε`, where `ε(q₀) = ±1` is
the augmentation sign of the minimum `q₀`: the two minima are joined to the maximum `p₀`. -/
theorem eq_smul_signedMorseAugmentation_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r))
    {R : Type*} [CommRing R] {η : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R}
    (hη : ∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 0 → η (Finsupp.single p 1) = 0)
    (hη₀ : η ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0) :
    η = ((𝔬.augmentationSign (circleCosTwoMinCrit δ r 0) : R) *
      η (Finsupp.single (circleCosTwoMinCrit δ r 0) 1)) • 𝔬.signedMorseAugmentation R := by
  set oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  set a : Fin 2 → R := fun i ↦ (𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R)
  set e : Fin 2 → R := fun i ↦ η (Finsupp.single (circleCosTwoMinCrit δ r i) 1)
  set ε := (hX.fundamentalSign 𝔬 oM (circleCosTwoMaxCrit δ r 0) : R)
  have ha (i : Fin 2) : a i * a i = 1 :=
    𝔬.augmentationSign_mul_self (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
  have hε : ε * ε = 1 :=
    fundamentalSign_mul_self (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r 0)
  have hlin (p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)) (s : R) :
      η (Finsupp.single p s) = s * η (Finsupp.single p 1) := by
    have h := map_smul η s (Finsupp.single p 1)
    rwa [Finsupp.smul_single_one, smul_eq_mul] at h
  -- `η ∘ ∂` vanishes at the maximum `p₀`, joined to both minima.
  have h : -(ε * a 0 * e 0) + ε * a 1 * e 1 = 0 := by
    have h := LinearMap.congr_fun hη₀ (Finsupp.single (circleCosTwoMaxCrit δ r 0) 1)
    rw [LinearMap.comp_apply, signedMorseBoundary_single_circleCosTwoMaxCrit hδ hX 𝔬 hf R 0,
      map_add, hlin, hlin (circleCosTwoMinCrit δ r 1),
      signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬,
      signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬] at h
    simpa [a, e, ε, oM] using h
  refine Finsupp.lhom_ext fun x b ↦ ?_
  obtain ⟨j, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r x
  · have hj : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) (circleCosTwoMaxCrit δ r j) ≠ 0 := by
      rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ]; exact one_ne_zero
    rw [hlin (circleCosTwoMaxCrit δ r j) b, hη _ hj, LinearMap.smul_apply,
      MorseOrientation.signedMorseAugmentation_single, 𝔬.augmentationSign_of_morseIndex_ne_zero hj]
    simp
  · rw [hlin (circleCosTwoMinCrit δ r j) b, LinearMap.smul_apply,
      MorseOrientation.signedMorseAugmentation_single, smul_eq_mul]
    -- `change` folds the values into the local abbreviations `a` and `e`.
    match j with
    | 0 =>
      change b * e 0 = a 0 * e 0 * (b * a 0)
      linear_combination (-(b * e 0)) * ha 0
    | 1 =>
      change b * e 1 = a 0 * e 0 * (b * a 1)
      linear_combination b * a 1 * ε * h + (a 0 * a 1 * b * e 0 - b * e 1) * hε -
        b * e 1 * ε * ε * ha 1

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
    FunLike.evalLinearMap R (_ →₀ R) (circleCosTwoMaxCrit δ r 0), fun p hp ↦ ?_, ?_⟩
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

/-- **Coboundaries of degree one on the circle.** For `δ > 0`, every adapted pseudo-gradient of
`θ ↦ δ cos (2 (θ - r))`, all orientation data, every orientation `oS` of the circle and every
commutative ring `R`, an integral Morse cochain `b` of degree one is a coboundary `a ∘ ∂` exactly
when `σ₀ b(p₀) + σ₁ b(p₁) = 0`, its value on the fundamental cycle, where `σⱼ` is the fundamental
sign of the maximum `p_j` for `oS`. -/
theorem exists_eq_comp_signedMorseBoundaryAt_iff_sum_eq_zero_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) {R : Type*} [CommRing R]
    (b : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] R) :
    (∃ a, b = a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0) ↔
      ∑ j : Fin 2, (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r j) : R) *
        b (Finsupp.single (circleCosTwoMaxEquiv hδ r j) 1) = 0 := by
  -- The sum is the value of the extension of `b` on the fundamental chain `[S¹]`.
  have hS : signedMorseCochainExtension _ R 1 b (hX.signedMorseFundamentalChain 𝔬 oS hf R) =
      ∑ j : Fin 2, (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r j) : R) *
        b (Finsupp.single (circleCosTwoMaxEquiv hδ r j) 1) := by
    rw [signedMorseFundamentalChain_circleCosTwo hδ hX 𝔬 oS hf R, map_add,
      signedMorseCochainExtension_single_of_eq _ _ (manifoldMorseIndex_circleCosTwoMaxCrit hδ r 0),
      signedMorseCochainExtension_single_of_eq _ _ (manifoldMorseIndex_circleCosTwoMaxCrit hδ r 1),
      Fin.sum_univ_two, circleCosTwoMaxEquiv_apply, circleCosTwoMaxEquiv_apply]
  rw [← hS]
  constructor
  · rintro ⟨a, rfl⟩
    rw [signedMorseCochainExtension_comp_signedMorseBoundaryAt, LinearMap.comp_apply,
      (isMorseSmale_circleCosTwo hδ.ne' hX).signedMorseBoundary_signedMorseFundamentalChain,
      map_zero]
  · intro hb
    obtain ⟨η, -, hη⟩ := exists_eq_comp_signedMorseBoundary_circleCosTwo hδ hX 𝔬 oS hf
      (fun p hp ↦ signedMorseCochainExtension_single_of_ne _ _ hp _) hb
    refine ⟨signedMorseCochainRestriction _ R 0 η, ?_⟩
    rw [signedMorseCochainRestriction_comp_signedMorseBoundaryAt, ← hη,
      signedMorseCochainRestriction_signedMorseCochainExtension]

end IsAdaptedPseudoGradient

end TauCeti
