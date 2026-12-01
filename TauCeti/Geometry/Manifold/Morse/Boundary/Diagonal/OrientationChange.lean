/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.SignedCohomology

/-!
# The integral Morse cup product under a change of orientations

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with
pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them. The integral Morse diagonal
`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap`, the cup product
`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct` and its unit depend on orientation data
`𝔬ᵢ : TauCeti.MorseOrientation fᵢ Xᵢ` orienting the unstable manifolds. This file shows that the
cup product on integral Morse cohomology does not: the orientation-change isomorphisms of the Morse
cochain complexes (`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplexOrientationIso`)
carry the cup product and the unit class for one choice of orientation data to those for any
other. It makes no orientability assumption on `M`.

* **The diagonal.** The signed counts of Y-flow lines do not depend on the Morse charts once the
  orientations are transported along the changes of negative coordinates
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalCoeff_transport`), and reversing an
  orientation at the root or at a leaf reverses the sign. So for orientation data `𝔬ᵢ` and `𝔬ᵢ'`
  the coefficient of `q ⊗ r` in the image of `p` changes by one sign for each of `p`, `q` and `r`
  in the corresponding reversal set
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalCoeff_reversalSet`), and the diagonal for
  `𝔬ᵢ'` is that for `𝔬ᵢ` conjugated by the sign reversals `Finsupp.signReversal` of the chains on
  the reversal sets (`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_eq_signReversal_comp`),
  and similarly for the cup product of linear forms
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_eq_signReversal_comp`). The sign
  reversals commute with the Koszul sign, so whether the diagonal is a chain map, the hypothesis
  under which the cup product descends to cohomology, does not depend on the orientation data
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_eq_iff_eq`).
* **Cochains and cohomology.** On integral Morse cochains the orientation-change isomorphisms
  compose with the sign reversals, and they intertwine the two cup products
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainCupProduct_comp_signReversal`). Hence the
  maps they induce on cohomology carry the cup product for `𝔬₀`, `𝔬₁` and `𝔬₂` to that for `𝔬₀'`,
  `𝔬₁'` and `𝔬₂'`
  (`TauCeti.IsAdaptedPseudoGradient.homologyMap_signedMorseCohomologyCupProduct`).
* **The unit.** The augmentation for `𝔬'` is that for `𝔬` composed with the sign reversal on the
  reversal set (`TauCeti.MorseOrientation.signedMorseAugmentation_eq_comp_signReversal`), so the
  orientation-change isomorphism sends the unit cocycle for `𝔬` to that for `𝔬'`
  (`TauCeti.MorseOrientation.signedMorseCochainUnit_comp_signReversal`) and the unit class for `𝔬`
  to that for `𝔬'`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.homologyMap_signedMorseCohomologyUnit`).

That the diagonal is a chain map, which needs the oriented ends of the one-dimensional spaces of
Y-flow lines, remains a hypothesis, as in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.SignedCohomology`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedMorseDiagonalCoeff_reversalSet`, `signedMorseDiagonalMap_eq_signReversal_comp`,
  `signedMorseCupProduct_eq_signReversal_comp`: the diagonal and the cup product for two choices
  of orientation data.
* `signedMorseDiagonalMap_comp_signedMorseBoundary_eq_iff_eq`: whether the diagonal is a chain map
  does not depend on the orientation data.
* `homologyMap_signedMorseCohomologyCupProduct`: the orientation-change isomorphisms carry the cup
  product on cohomology for one choice of orientation data to that for another.
* `IsMorseSmale.homologyMap_signedMorseCohomologyUnit`: they carry the unit class to the unit
  class.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations and signed counts) and §3 (Morse
  cohomology).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (the cup product on Morse
  cohomology induced by the Y-shaped flow trees, and its unit).
-/

public section

noncomputable section

universe u v

open CategoryTheory
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The integral Morse diagonal and cup product -/

section Diagonal

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {𝔬₀ 𝔬₀' : MorseOrientation f₀ X₀}
  {𝔬₁ 𝔬₁' : MorseOrientation f₁ X₁} {𝔬₂ 𝔬₂' : MorseOrientation f₂ X₂}
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
include hf₀

/-- **Transporting orientation data keeps the coefficients of the integral Morse diagonal**: the
signed counts of Y-flow lines do not depend on the Morse charts, once the orientations are carried
along the changes of negative coordinates. -/
@[simp]
theorem signedMorseDiagonalCoeff_transport (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂) :
    hX₀.signedMorseDiagonalCoeff hX₁ hX₂ (𝔬₀.transport 𝔬₀') (𝔬₁.transport 𝔬₁')
        (𝔬₂.transport 𝔬₂') p q r =
      hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r := by
  by_cases hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r
  · rw [signedMorseDiagonalCoeff_eq_signedMorseYCount hpqr,
      signedMorseDiagonalCoeff_eq_signedMorseYCount hpqr]
    exact signedMorseYCount_map_negativeChange (𝔬₀.coord_mfderiv_chart p)
      (𝔬₀'.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q) (𝔬₁'.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) (𝔬₂'.coord_mfderiv_chart r) hf₀ _ _ _ hpqr
  · simp [hpqr]

/-- **Changing the orientation data changes the signs of the coefficients of the integral Morse
diagonal.** For orientation data `𝔬ᵢ` and `𝔬ᵢ'` of `(fᵢ, Xᵢ)`, the coefficient of `q ⊗ r` in the
image of `p` for `𝔬₀'`, `𝔬₁'` and `𝔬₂'` is the coefficient for `𝔬₀`, `𝔬₁` and `𝔬₂` multiplied by
`-1` for each of `p`, `q` and `r` in the corresponding reversal set. -/
theorem signedMorseDiagonalCoeff_reversalSet [DecidablePred (· ∈ 𝔬₀.reversalSet 𝔬₀')]
    [DecidablePred (· ∈ 𝔬₁.reversalSet 𝔬₁')] [DecidablePred (· ∈ 𝔬₂.reversalSet 𝔬₂')]
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (r : criticalPoints 𝓘(ℝ, E) f₂) :
    hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀' 𝔬₁' 𝔬₂' p q r =
      (if p ∈ 𝔬₀.reversalSet 𝔬₀' then -1 else 1) *
          ((if q ∈ 𝔬₁.reversalSet 𝔬₁' then -1 else 1) *
            (if r ∈ 𝔬₂.reversalSet 𝔬₂' then -1 else 1)) *
        hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r := by
  have h := signedMorseDiagonalCoeff_reverse (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂)
    (𝔬₀ := 𝔬₀.transport 𝔬₀') (𝔬₁ := 𝔬₁.transport 𝔬₁') (𝔬₂ := 𝔬₂.transport 𝔬₂')
    (𝔬₀.reversalSet 𝔬₀') (𝔬₁.reversalSet 𝔬₁') (𝔬₂.reversalSet 𝔬₂') p q r
  rwa [MorseOrientation.transport_reverse_reversalSet,
    MorseOrientation.transport_reverse_reversalSet, MorseOrientation.transport_reverse_reversalSet,
    signedMorseDiagonalCoeff_transport hf₀] at h

variable (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (R : Type*) [CommRing R]

/-- **Transporting orientation data keeps the integral Morse diagonal.** -/
@[simp]
theorem signedMorseDiagonalMap_transport :
    hX₀.signedMorseDiagonalMap hX₁ hX₂ (𝔬₀.transport 𝔬₀') (𝔬₁.transport 𝔬₁')
        (𝔬₂.transport 𝔬₂') hf₁ hf₂ R =
      hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R :=
  Finsupp.lhom_ext fun p a ↦
    (finsuppTensorFinsupp' R _ _).injective <| Finsupp.ext fun ⟨q, r⟩ ↦ by
      rw [finsuppTensorFinsupp'_signedMorseDiagonalMap_single_apply,
        finsuppTensorFinsupp'_signedMorseDiagonalMap_single_apply,
        signedMorseDiagonalCoeff_transport hf₀]

/-- **Changing the orientation data conjugates the integral Morse diagonal.** For orientation data
`𝔬ᵢ` and `𝔬ᵢ'` of `(fᵢ, Xᵢ)`, the integral Morse diagonal for `𝔬₀'`, `𝔬₁'` and `𝔬₂'` is the
diagonal for `𝔬₀`, `𝔬₁` and `𝔬₂` composed with the involution `Finsupp.signReversal` on the
reversal set of `𝔬₀` and `𝔬₀'` before it, and with the tensor product of the involutions on the
reversal sets of `𝔬₁` and `𝔬₁'` and of `𝔬₂` and `𝔬₂'` after it. -/
theorem signedMorseDiagonalMap_eq_signReversal_comp [DecidablePred (· ∈ 𝔬₀.reversalSet 𝔬₀')]
    [DecidablePred (· ∈ 𝔬₁.reversalSet 𝔬₁')] [DecidablePred (· ∈ 𝔬₂.reversalSet 𝔬₂')] :
    hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀' 𝔬₁' 𝔬₂' hf₁ hf₂ R =
      TensorProduct.map (Finsupp.signReversal R (𝔬₁.reversalSet 𝔬₁')).toLinearMap
          (Finsupp.signReversal R (𝔬₂.reversalSet 𝔬₂')).toLinearMap ∘ₗ
        hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
          (Finsupp.signReversal R (𝔬₀.reversalSet 𝔬₀')).toLinearMap := by
  have h := signedMorseDiagonalMap_reverse (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂)
    (𝔬₀ := 𝔬₀.transport 𝔬₀') (𝔬₁ := 𝔬₁.transport 𝔬₁') (𝔬₂ := 𝔬₂.transport 𝔬₂') (R := R) hf₁ hf₂
    (𝔬₀.reversalSet 𝔬₀') (𝔬₁.reversalSet 𝔬₁') (𝔬₂.reversalSet 𝔬₂')
  rwa [MorseOrientation.transport_reverse_reversalSet,
    MorseOrientation.transport_reverse_reversalSet, MorseOrientation.transport_reverse_reversalSet,
    signedMorseDiagonalMap_transport hf₀] at h

/-- **Changing the orientation data changes the cup product by sign reversals.** For orientation
data `𝔬ᵢ` and `𝔬ᵢ'` of `(fᵢ, Xᵢ)`, the cup product of `a` and `b` for `𝔬₀'`, `𝔬₁'` and `𝔬₂'` is the
cup product, for `𝔬₀`, `𝔬₁` and `𝔬₂`, of `a` and `b` composed with the involutions
`Finsupp.signReversal` on the reversal sets of `𝔬₁` and `𝔬₁'` and of `𝔬₂` and `𝔬₂'`, composed with
the involution on the reversal set of `𝔬₀` and `𝔬₀'`. -/
theorem signedMorseCupProduct_eq_signReversal_comp [DecidablePred (· ∈ 𝔬₀.reversalSet 𝔬₀')]
    [DecidablePred (· ∈ 𝔬₁.reversalSet 𝔬₁')] [DecidablePred (· ∈ 𝔬₂.reversalSet 𝔬₂')]
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀' 𝔬₁' 𝔬₂' hf₁ hf₂ R a b =
      hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
          (a ∘ₗ (Finsupp.signReversal R (𝔬₁.reversalSet 𝔬₁')).toLinearMap)
          (b ∘ₗ (Finsupp.signReversal R (𝔬₂.reversalSet 𝔬₂')).toLinearMap) ∘ₗ
        (Finsupp.signReversal R (𝔬₀.reversalSet 𝔬₀')).toLinearMap := by
  rw [signedMorseCupProduct_apply, signedMorseCupProduct_apply,
    signedMorseDiagonalMap_eq_signReversal_comp (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) hf₀,
    TensorProduct.map_comp]
  simp only [LinearMap.comp_assoc]

/-- **Whether the integral Morse diagonal is a chain map does not depend on the orientation data.**
For orientation data `𝔬ᵢ` and `𝔬ᵢ'` of `(fᵢ, Xᵢ)`, the diagonal for `𝔬₀'`, `𝔬₁'` and `𝔬₂'`
satisfies `Δ ∘ ∂₀ = (∂₁ ⊗ 1 + ε₁ ⊗ ∂₂) ∘ Δ`, for the Koszul sign `ε₁ : q ↦ (-1) ^ ind q • q`,
exactly when the diagonal for `𝔬₀`, `𝔬₁` and `𝔬₂` does. -/
theorem signedMorseDiagonalMap_comp_signedMorseBoundary_eq_iff_eq :
    hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀' 𝔬₁' 𝔬₂' hf₁ hf₂ R ∘ₗ
          hX₀.signedMorseBoundary 𝔬₀' hf₀ R =
        ((hX₁.signedMorseBoundary 𝔬₁' hf₁ R).rTensor _ + TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hX₂.signedMorseBoundary 𝔬₂' hf₂ R)) ∘ₗ
          hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀' 𝔬₁' 𝔬₂' hf₁ hf₂ R ↔
      hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
          hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
        ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ + TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
          hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R := by
  classical
  set σ₀ := (Finsupp.signReversal (A := R) R (𝔬₀.reversalSet 𝔬₀')).toLinearMap with hσ₀_def
  set T := TensorProduct.map (Finsupp.signReversal (A := R) R (𝔬₁.reversalSet 𝔬₁')).toLinearMap
    (Finsupp.signReversal (A := R) R (𝔬₂.reversalSet 𝔬₂')).toLinearMap with hT_def
  set ε := (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
    (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
  have hσ₀ : σ₀ ∘ₗ σ₀ = LinearMap.id := LinearMap.ext fun c ↦ by simp [σ₀]
  have hT : T ∘ₗ T = LinearMap.id := TensorProduct.ext' fun x y ↦ by simp [T]
  -- The sign reversals commute with the Koszul sign and conjugate the boundaries for `𝔬ᵢ` into
  -- those for `𝔬ᵢ'`, so the Koszul differential for `𝔬₁'` and `𝔬₂'` is conjugate by `T` to that
  -- for `𝔬₁` and `𝔬₂`.
  have hD : ((hX₁.signedMorseBoundary 𝔬₁' hf₁ R).rTensor _ +
      TensorProduct.map ε (hX₂.signedMorseBoundary 𝔬₂' hf₂ R)) ∘ₗ T =
        T ∘ₗ ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
          TensorProduct.map ε (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) := by
    refine TensorProduct.ext' fun x y ↦ ?_
    have hε : ε (Finsupp.signReversal R (𝔬₁.reversalSet 𝔬₁') x) =
        Finsupp.signReversal R (𝔬₁.reversalSet 𝔬₁') (ε x) :=
      Finsupp.ext fun q ↦ by
        simp only [ε, LinearEquiv.coe_coe, Finsupp.signEquiv_apply, Finsupp.signReversal_apply]
        split_ifs <;> simp
    simp [T, signedMorseBoundary_eq_signReversal_comp 𝔬₁ 𝔬₁' hf₁,
      signedMorseBoundary_eq_signReversal_comp 𝔬₂ 𝔬₂' hf₂, hε]
  -- Conjugation by the involutions `T` and `σ₀` is injective.
  have hcancel : ∀ A B : (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R]
      (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) ⊗[R] (criticalPoints 𝓘(ℝ, E) f₂ →₀ R),
      T ∘ₗ A ∘ₗ σ₀ = T ∘ₗ B ∘ₗ σ₀ ↔ A = B := fun A B ↦ ⟨fun h ↦ by
    have hT' : ∀ C : (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R]
        (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) ⊗[R] (criticalPoints 𝓘(ℝ, E) f₂ →₀ R),
        T ∘ₗ T ∘ₗ C = C := fun C ↦ by rw [← LinearMap.comp_assoc, hT, LinearMap.id_comp]
    simpa [LinearMap.comp_assoc, hT', hσ₀] using congrArg (fun C ↦ T ∘ₗ C ∘ₗ σ₀) h,
    fun h ↦ h ▸ rfl⟩
  rw [signedMorseDiagonalMap_eq_signReversal_comp (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) hf₀,
    signedMorseBoundary_eq_signReversal_comp 𝔬₀ 𝔬₀' hf₀, ← hT_def, ← hσ₀_def,
    ← hcancel (hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
      hX₀.signedMorseBoundary 𝔬₀ hf₀ R)]
  simp only [LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc _ T, hD, ← LinearMap.comp_assoc _ σ₀ σ₀, hσ₀, LinearMap.id_comp]
  simp only [LinearMap.comp_assoc]

end Diagonal

/-! ### The cup product on cohomology -/

section CupProduct

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {𝔬₀ 𝔬₀' : MorseOrientation f₀ X₀}
  {𝔬₁ 𝔬₁' : MorseOrientation f₁ X₁} {𝔬₂ 𝔬₂' : MorseOrientation f₂ X₂}
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  {R : Type v} [CommRing R] [DecidablePred (· ∈ 𝔬₀.reversalSet 𝔬₀')]
  [DecidablePred (· ∈ 𝔬₁.reversalSet 𝔬₁')] [DecidablePred (· ∈ 𝔬₂.reversalSet 𝔬₂')]

include hf₀ in
/-- **Changing the orientation data changes the cup product of cochains by sign reversals.** For
orientation data `𝔬ᵢ` and `𝔬ᵢ'` of `(fᵢ, Xᵢ)`, the cup product for `𝔬₀'`, `𝔬₁'` and `𝔬₂'` of
integral cochains `a` and `b` composed with the sign reversals of the integral chains on the
reversal sets of `𝔬₁` and `𝔬₁'` and of `𝔬₂` and `𝔬₂'` is the cup product of `a` and `b` for `𝔬₀`,
`𝔬₁` and `𝔬₂`, composed with the sign reversal on the reversal set of `𝔬₀` and `𝔬₀'`. -/
theorem signedMorseCochainCupProduct_comp_signReversal {i j n : ℕ} (hn : i + j = n)
    (a : ({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j} →₀ ℤ) →ₗ[ℤ] R) :
    hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀' 𝔬₁' 𝔬₂' hf₁ hf₂ R i j n hn
        (a ∘ₗ (Finsupp.signReversal ℤ
          {q : {q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i} |
            ↑q ∈ 𝔬₁.reversalSet 𝔬₁'}).toLinearMap)
        (b ∘ₗ (Finsupp.signReversal ℤ
          {r : {r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j} |
            ↑r ∈ 𝔬₂.reversalSet 𝔬₂'}).toLinearMap) =
      hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i j n hn a b ∘ₗ
        (Finsupp.signReversal ℤ
          {p : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} |
            ↑p ∈ 𝔬₀.reversalSet 𝔬₀'}).toLinearMap := by
  rw [signedMorseCochainCupProduct_apply, signedMorseCochainCupProduct_apply,
    signedMorseCochainExtension_comp_signReversal, signedMorseCochainExtension_comp_signReversal,
    signedMorseCupProduct_eq_signReversal_comp (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) hf₀,
    LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearEquiv.coe_trans, ← LinearEquiv.coe_trans,
    Finsupp.signReversal_trans_self, Finsupp.signReversal_trans_self, LinearEquiv.refl_toLinearMap,
    LinearEquiv.refl_toLinearMap, LinearMap.comp_id, LinearMap.comp_id,
    signedMorseCochainRestriction_comp_signReversal]

variable
  (hΔ : hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
      hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
    ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
      hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
  (hΔ' : hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀' 𝔬₁' 𝔬₂' hf₁ hf₂ R ∘ₗ
      hX₀.signedMorseBoundary 𝔬₀' hf₀ R =
    ((hX₁.signedMorseBoundary 𝔬₁' hf₁ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hX₂.signedMorseBoundary 𝔬₂' hf₂ R)) ∘ₗ
      hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀' 𝔬₁' 𝔬₂' hf₁ hf₂ R)
  (hsq₀ : hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ = 0)
  (hsq₁ : hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ = 0)
  (hsq₂ : hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ = 0)
  (hsq₀' : hX₀.signedMorseBoundary 𝔬₀' hf₀ ℤ ∘ₗ hX₀.signedMorseBoundary 𝔬₀' hf₀ ℤ = 0)
  (hsq₁' : hX₁.signedMorseBoundary 𝔬₁' hf₁ ℤ ∘ₗ hX₁.signedMorseBoundary 𝔬₁' hf₁ ℤ = 0)
  (hsq₂' : hX₂.signedMorseBoundary 𝔬₂' hf₂ ℤ ∘ₗ hX₂.signedMorseBoundary 𝔬₂' hf₂ ℤ = 0)

/-- **The integral Morse cup product on cohomology does not depend on the orientation data.** The
orientation-change isomorphisms of the integral Morse cochain complexes
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplexOrientationIso`) induce on cohomology
maps that carry the cup product for `𝔬₀`, `𝔬₁` and `𝔬₂` to the cup product for `𝔬₀'`, `𝔬₁'` and
`𝔬₂'`. -/
theorem homologyMap_signedMorseCohomologyCupProduct {i j n : ℕ} (hn : i + j = n)
    (α : (hX₁.signedMorseCochainComplex 𝔬₁ hf₁ R hsq₁).homology i)
    (β : (hX₂.signedMorseCochainComplex 𝔬₂ hf₂ R hsq₂).homology j) :
    (HomologicalComplex.homologyMap
        (hX₀.signedMorseCochainComplexOrientationIso R hsq₀ hsq₀').hom n).hom
        (signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R hΔ hsq₀ hsq₁ hsq₂
          i j n hn α β) =
      signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀' 𝔬₁' 𝔬₂' hf₀ hf₁ hf₂ R hΔ' hsq₀' hsq₁' hsq₂'
        i j n hn
        ((HomologicalComplex.homologyMap
          (hX₁.signedMorseCochainComplexOrientationIso R hsq₁ hsq₁').hom i).hom α)
        ((HomologicalComplex.homologyMap
          (hX₂.signedMorseCochainComplexOrientationIso R hsq₂ hsq₂').hom j).hom β) := by
  rw [signedMorseCohomologyCupProduct_def, signedMorseCohomologyCupProduct_def]
  exact CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _ _ _ _ _
    (fun _ _ _ hn a b ↦
      (signedMorseCochainComplexOrientationIso_hom_f_apply hsq₀ hsq₀' _ _).trans <|
      (signedMorseCochainCupProduct_comp_signReversal hf₀ hf₁ hf₂ hn a b).symm.trans <|
        congrArg₂ (hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀' 𝔬₁' 𝔬₂' hf₁ hf₂ R _ _ _ hn · ·)
          (signedMorseCochainComplexOrientationIso_hom_f_apply hsq₁ hsq₁' _ a).symm
          (signedMorseCochainComplexOrientationIso_hom_f_apply hsq₂ hsq₂' _ b).symm)
    i j n hn α β

end CupProduct

end IsAdaptedPseudoGradient

/-! ### The unit -/

namespace MorseOrientation

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (𝔬 𝔬' : MorseOrientation f X)
  (R : Type v) [CommRing R] [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **Changing the orientation data changes the unit cocycle by the sign reversal** of the integral
chains of index `0` on the reversal set. -/
theorem signedMorseCochainUnit_comp_signReversal :
    𝔬.signedMorseCochainUnit R ∘ₗ (Finsupp.signReversal ℤ
        {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 0} |
          ↑p ∈ 𝔬.reversalSet 𝔬'}).toLinearMap =
      𝔬'.signedMorseCochainUnit R := by
  rw [signedMorseCochainUnit_def, signedMorseCochainUnit_def,
    ← signedMorseCochainRestriction_comp_signReversal,
    ← signedMorseAugmentation_eq_comp_signReversal]

end MorseOrientation

namespace IsAdaptedPseudoGradient.IsMorseSmale

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  (h : hX.IsMorseSmale) {𝔬 𝔬' : MorseOrientation f X} {hf : IsMorse 𝓘(ℝ, E) f}
  {R : Type v} [CommRing R] [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')]
  (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0)
  (hsq' : hX.signedMorseBoundary 𝔬' hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬' hf ℤ = 0)

/-- **The unit class does not depend on the orientation data**: the map induced on cohomology by
the orientation-change isomorphism of the integral Morse cochain complexes sends the unit class
for `𝔬` to the unit class for `𝔬'`. -/
@[simp]
theorem homologyMap_signedMorseCohomologyUnit :
    (HomologicalComplex.homologyMap (hX.signedMorseCochainComplexOrientationIso R hsq hsq').hom
        0).hom (h.signedMorseCohomologyUnit 𝔬 hf R hsq) =
      h.signedMorseCohomologyUnit 𝔬' hf R hsq' := by
  rw [signedMorseCohomologyUnit_def, signedMorseCohomologyUnit_def,
    HomologicalComplex.moduleCat_homologyMap_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  -- The unit cocycles are elements of the terms of the complexes only by definition, so the
  -- underlying elements of the cycles are rewritten through `congrArg` rather than `rw`.
  have h₀ := HomologicalComplex.iCycles_moduleCatCyclesMk
    (hX.signedMorseCochainComplex 𝔬 hf R hsq) 0 (𝔬.signedMorseCochainUnit R) 1 (by simp)
    (h.signedMorseCochainComplex_d_signedMorseCochainUnit 𝔬 hf R hsq)
  have h₁ := HomologicalComplex.iCycles_moduleCatCyclesMk
    (hX.signedMorseCochainComplex 𝔬' hf R hsq') 0 (𝔬'.signedMorseCochainUnit R) 1 (by simp)
    (h.signedMorseCochainComplex_d_signedMorseCochainUnit 𝔬' hf R hsq')
  exact (congrArg (ConcreteCategory.hom
    ((hX.signedMorseCochainComplexOrientationIso R hsq hsq').hom.f 0)) h₀).trans
      (((signedMorseCochainComplexOrientationIso_hom_f_apply hsq hsq' 0 _).trans
        (𝔬.signedMorseCochainUnit_comp_signReversal 𝔬' R)).trans h₁.symm)

end IsAdaptedPseudoGradient.IsMorseSmale

end TauCeti
