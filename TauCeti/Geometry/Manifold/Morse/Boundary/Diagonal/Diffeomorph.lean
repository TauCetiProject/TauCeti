/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.CupProduct
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diffeomorph
import TauCeti.LinearAlgebra.DirectSum.Finsupp
import TauCeti.LinearAlgebra.TensorProduct.Dual

/-!
# Naturality of the Morse diagonal and the Morse cup product under diffeomorphisms

Let `σ : M → M'` be a diffeomorphism between compact boundaryless manifolds. For `i = 0, 1, 2` let
`fᵢ` be a Morse function on `M` with an adapted pseudo-gradient `Xᵢ`, and `fᵢ'` one on `M'` with an
adapted pseudo-gradient `Xᵢ'`, such that `fᵢ' ∘ σ = fᵢ` and `σ` intertwines the fields,
`dσ (Xᵢ y) = Xᵢ' (σ y)`. This file shows that `σ` carries the Y-shaped flow lines of the three
fields `Xᵢ` to those of the `Xᵢ'`, with their signs, so that the bijections between the critical
points of `fᵢ` and of `fᵢ'` given by `σ` (`TauCeti.criticalPointsEquivOfComp`) intertwine the
Morse diagonals and the Morse cup products, mod two and over every commutative ring. This is the
naturality of the cup product under diffeomorphisms of the Morse data, the analogue for the
diagonal of the naturality of the integral Morse boundary
(`TauCeti.IsAdaptedPseudoGradient.domLCongr_comp_signedMorseBoundary_pullback`).

* **Y-slices.** `σ` conjugates the flows, so it carries stable and unstable manifolds to stable
  and unstable manifolds, and the Y-slice `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` onto the Y-slice
  of `(X₀', X₁', X₂')` from `σ p` to `σ q` and `σ r`
  (`TauCeti.IsAdaptedPseudoGradient.image_morseYSlice_diffeomorph`). So the two Y-slices have the
  same number of points, and the mod-two Morse diagonal of the `Xᵢ` is that of the `Xᵢ'` read
  through `σ` (`TauCeti.IsAdaptedPseudoGradient.map_domLCongr_comp_morseDiagonalMap_diffeomorph`).
* **Signs.** Pulling back Morse charts `φp`, `φq` and `φr` of the `fᵢ'` at `σ p`, `σ q` and `σ r`
  along `σ` gives Morse charts of the `fᵢ` at `p`, `q` and `r` with the same coordinates. In these
  charts the unstable frame of `W^u_{X₀}(p)` is carried by `dσ` to that of `W^u_{X₀'}(σ p)`, and the
  normal coordinates of the stable manifolds are those at the image point, so the comparison maps of
  the Y-flow lines agree
  (`TauCeti.IsAdaptedPseudoGradient.morseYComparison_pullback`). Hence a Y-flow line through `y`
  and its image through `σ y` have the same sign, for the orientations transported along `σ`
  (`TauCeti.IsAdaptedPseudoGradient.morseYSign_pullback`), and the signed counts agree.
* **The integral diagonal and the cup product.** For orientation data `𝔬ᵢ'` of the `Xᵢ'` and their
  pullbacks along `σ` (`TauCeti.MorseOrientation.pullback`), the bijections of critical points
  intertwine the integral Morse diagonals
  (`TauCeti.IsAdaptedPseudoGradient.map_domLCongr_comp_signedMorseDiagonalMap_pullback`). Dually,
  the cup product of two linear forms pulled back along `σ` is the pullback of their cup product
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_domLCongr_pullback`, and
  `TauCeti.IsAdaptedPseudoGradient.morseCupProduct_comp_domLCongr_diffeomorph` mod two).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `preimage_morseYSlice_diffeomorph`, `image_morseYSlice_diffeomorph`: `σ` carries the Y-slices
  of the `Xᵢ` onto those of the `Xᵢ'`.
* `morseDiagonalCoeff_morseYSlice_diffeomorph`,
  `map_domLCongr_comp_morseDiagonalMap_diffeomorph`, `morseCupProduct_comp_domLCongr_diffeomorph`:
  naturality of the mod-two Morse diagonal and cup product.
* `morseYComparison_pullback`, `morseYSign_pullback`, `signedMorseYCount_pullback`: the comparison
  maps, the signs and the signed counts of the Y-flow lines pull back.
* `signedMorseDiagonalCoeff_pullback`, `map_domLCongr_comp_signedMorseDiagonalMap_pullback`,
  `signedMorseCupProduct_comp_domLCongr_pullback`: naturality of the integral Morse diagonal and
  cup product.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 and Appendix A (Y-flow lines, their orientations and the cup product).
-/

public section

open Function Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M']
  [CompactSpace M'] [T2Space M']
  {σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M'}
  {f₀ f₁ f₂ : M → ℝ} {f₀' f₁' f₂' : M' → ℝ}
  {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {X₀' X₁' X₂' : (x : M') → TangentSpace 𝓘(ℝ, E) x}
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₀' : IsAdaptedPseudoGradient f₀' X₀')
  (hX₁' : IsAdaptedPseudoGradient f₁' X₁') (hX₂' : IsAdaptedPseudoGradient f₂' X₂')
  (hσX₀ : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X₀ y) = X₀' (σ y))
  (hσX₁ : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X₁ y) = X₁' (σ y))
  (hσX₂ : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X₂ y) = X₂' (σ y))

/-! ### Y-slices -/

section YSlice

include hσX₀ hσX₁ hσX₂

/-- **`σ` carries Y-flow lines to Y-flow lines**: the Y-slice of `(X₀, X₁, X₂)` from `p` to `q`
and `r` is the preimage of the Y-slice of `(X₀', X₁', X₂')` from `σ p` to `σ q` and `σ r`. -/
theorem preimage_morseYSlice_diffeomorph (p q r : M) :
    σ ⁻¹' hX₀'.morseYSlice hX₁' hX₂' (σ p) (σ q) (σ r) = hX₀.morseYSlice hX₁ hX₂ p q r := by
  rw [morseYSlice_def, morseYSlice_def, preimage_inter, preimage_inter,
    preimage_unstableSet_diffeomorph hX₀ hX₀' hσX₀, preimage_stableSet_diffeomorph hX₁ hX₁' hσX₁,
    preimage_stableSet_diffeomorph hX₂ hX₂' hσX₂]

/-- The Y-slice of `(X₀', X₁', X₂')` from `σ p` to `σ q` and `σ r` is the image under `σ` of the
Y-slice of `(X₀, X₁, X₂)` from `p` to `q` and `r`. -/
theorem image_morseYSlice_diffeomorph (p q r : M) :
    σ '' hX₀.morseYSlice hX₁ hX₂ p q r = hX₀'.morseYSlice hX₁' hX₂' (σ p) (σ q) (σ r) := by
  rw [← preimage_morseYSlice_diffeomorph hX₀ hX₁ hX₂ hX₀' hX₁' hX₂' hσX₀ hσX₁ hσX₂]
  exact σ.surjective.image_preimage _

end YSlice

/-! ### The mod-two Morse diagonal and cup product -/

section ModTwo

variable (hσf₀ : f₀' ∘ σ = f₀) (hσf₁ : f₁' ∘ σ = f₁) (hσf₂ : f₂' ∘ σ = f₂)

include hσX₀ hσX₁ hσX₂

/-- **The coefficients of the mod-two Morse diagonal are natural.** The coefficient of `q ⊗ r` in
the mod-two Morse diagonal of `p` for the Y-slices of `(X₀', X₁', X₂')`, at the critical points
matched by `σ` with `p`, `q` and `r`, is that for the Y-slices of `(X₀, X₁, X₂)`. -/
theorem morseDiagonalCoeff_morseYSlice_diffeomorph (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂) :
    morseDiagonalCoeff f₀' f₁' f₂' (hX₀'.morseYSlice hX₁' hX₂') (criticalPointsEquivOfComp hσf₀ p)
        (criticalPointsEquivOfComp hσf₁ q) (criticalPointsEquivOfComp hσf₂ r) =
      morseDiagonalCoeff f₀ f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) p q r := by
  have h₀ := manifoldMorseIndex_criticalPointsEquivOfComp hX₀' hσf₀ p
  have h₁ := manifoldMorseIndex_criticalPointsEquivOfComp hX₁' hσf₁ q
  have h₂ := manifoldMorseIndex_criticalPointsEquivOfComp hX₂' hσf₂ r
  by_cases hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r
  · rw [morseDiagonalCoeff_eq_ncard hpqr, morseDiagonalCoeff_eq_ncard (by rw [h₀, h₁, h₂, hpqr]),
      coe_criticalPointsEquivOfComp_apply, coe_criticalPointsEquivOfComp_apply,
      coe_criticalPointsEquivOfComp_apply,
      ← image_morseYSlice_diffeomorph hX₀ hX₁ hX₂ hX₀' hX₁' hX₂' hσX₀ hσX₁ hσX₂,
      ncard_image_of_injective (f := ⇑σ) _ σ.injective]
  · rw [morseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne hpqr,
      morseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (by rwa [h₀, h₁, h₂])]

variable (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₁' : IsMorse 𝓘(ℝ, E) f₁')
  (hf₂' : IsMorse 𝓘(ℝ, E) f₂')

/-- **Naturality of the mod-two Morse diagonal.** The bijections between the critical points of
the `fᵢ` and of the `fᵢ'` given by `σ` intertwine the mod-two Morse diagonals of the Y-slices of
`(X₀, X₁, X₂)` and of `(X₀', X₁', X₂')`. -/
theorem map_domLCongr_comp_morseDiagonalMap_diffeomorph :
    TensorProduct.map (Finsupp.domLCongr (criticalPointsEquivOfComp hσf₁)).toLinearMap
        (Finsupp.domLCongr (criticalPointsEquivOfComp hσf₂)).toLinearMap ∘ₗ
      morseDiagonalMap f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂) =
    morseDiagonalMap f₀' hf₁' hf₂' (hX₀'.morseYSlice hX₁' hX₂') ∘ₗ
      (Finsupp.domLCongr (criticalPointsEquivOfComp hσf₀)).toLinearMap := by
  refine Finsupp.lhom_ext fun p a ↦
    (finsuppTensorFinsupp' (ZMod 2) _ _).injective <| Finsupp.ext fun x ↦ ?_
  obtain ⟨q, r⟩ := x
  obtain ⟨q, rfl⟩ := (criticalPointsEquivOfComp hσf₁).surjective q
  obtain ⟨r, rfl⟩ := (criticalPointsEquivOfComp hσf₂).surjective r
  rw [LinearMap.comp_apply, LinearMap.comp_apply, finsuppTensorFinsupp'_map_domLCongr_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    finsuppTensorFinsupp'_morseDiagonalMap_single_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.domLCongr_single, finsuppTensorFinsupp'_morseDiagonalMap_single_apply,
    morseDiagonalCoeff_morseYSlice_diffeomorph hX₀ hX₁ hX₂ hX₀' hX₁' hX₂' hσX₀ hσX₁ hσX₂]

/-- **Naturality of the mod-two Morse cup product.** The mod-two cup product, for the Y-slices of
`(X₀, X₁, X₂)`, of two linear forms pulled back along the bijections of critical points given by
`σ` is the pullback of their cup product for the Y-slices of `(X₀', X₁', X₂')`. -/
theorem morseCupProduct_comp_domLCongr_diffeomorph
    (a : (criticalPoints 𝓘(ℝ, E) f₁' →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (b : (criticalPoints 𝓘(ℝ, E) f₂' →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    morseCupProduct f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂)
        (a ∘ₗ (Finsupp.domLCongr (criticalPointsEquivOfComp hσf₁)).toLinearMap)
        (b ∘ₗ (Finsupp.domLCongr (criticalPointsEquivOfComp hσf₂)).toLinearMap) =
      morseCupProduct f₀' hf₁' hf₂' (hX₀'.morseYSlice hX₁' hX₂') a b ∘ₗ
        (Finsupp.domLCongr (criticalPointsEquivOfComp hσf₀)).toLinearMap := by
  rw [morseCupProduct_apply, morseCupProduct_apply, ← LinearMap.cupProduct_apply,
    ← LinearMap.cupProduct_apply]
  exact LinearMap.cupProduct_comp_comp
    (map_domLCongr_comp_morseDiagonalMap_diffeomorph hX₀ hX₁ hX₂ hX₀' hX₁' hX₂' hσX₀ hσX₁ hσX₂
      hσf₀ hσf₁ hσf₂ hf₁ hf₂ hf₁' hf₂') a b

end ModTwo

/-! ### Signs of Y-flow lines -/

section Sign

variable (hσf₀ : f₀' ∘ σ = f₀) (hσf₁ : f₁' ∘ σ = f₁) (hσf₂ : f₂' ∘ σ = f₂)
  {p q r : M} {φp : MorseChart E f₀' (σ p)} {φq : MorseChart E f₁' (σ q)}
  {φr : MorseChart E f₂' (σ r)}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀' y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁' y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂' y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))

include hσX₀ hσX₁ hσX₂ hφp hφq hφr

/-- **The comparison maps of Y-flow lines pull back.** At a point `y` of the Y-slice of
`(X₀, X₁, X₂)` from `p` to `q` and `r`, the comparison map in the pullbacks of Morse charts `φp`,
`φq` and `φr` at `σ p`, `σ q` and `σ r` is the comparison map of `(X₀', X₁', X₂')` in `φp`, `φq`
and `φr` at `σ y`. -/
theorem morseYComparison_pullback (hf₀' : IsMorse 𝓘(ℝ, E) f₀') {y : M}
    (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ p q r) :
    hX₀.morseYComparison hX₁ hX₂ (φp.pullback hσf₀) (φq.pullback hσf₁) (φr.pullback hσf₂) y =
      hX₀'.morseYComparison hX₁' hX₂' φp φq φr (σ y) := by
  rw [mem_morseYSlice] at hy
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [morseYComparison_apply, morseYComparison_apply,
    stableNormal_pullback_apply hσf₁ hX₁ hX₁' hσX₁ hφq hy.2.1,
    stableNormal_pullback_apply hσf₂ hX₂ hX₂' hσX₂ hφr hy.2.2,
    mfderiv_unstableFrame_pullback hσf₀ hX₀ hX₀' hσX₀ hφp hf₀' hy.1]

variable
  (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀' (σ p))))
  (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁' (σ q))))
  (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂' (σ r))))
  (hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
    manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)

/-- **Signs of Y-flow lines pull back.** The sign of the Y-flow line of `(X₀, X₁, X₂)` through
`y`, for the pullbacks of the Morse charts `φp`, `φq` and `φr` and the orientations `o₀`, `o₁` and
`o₂` transported to them, is the sign of the Y-flow line of `(X₀', X₁', X₂')` through `σ y`. -/
theorem morseYSign_pullback (hf₀' : IsMorse 𝓘(ℝ, E) f₀') {y : M}
    (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ p q r) :
    hX₀.morseYSign hX₁ hX₂ (φp.pullback hσf₀) (φq.pullback hσf₁) (φr.pullback hσf₂)
        (Orientation.reindex ℝ _ (finCongr (φp.manifoldMorseIndex_eq_of_comp hσf₀).symm) o₀)
        (Orientation.reindex ℝ _ (finCongr (φq.manifoldMorseIndex_eq_of_comp hσf₁).symm) o₁)
        (Orientation.reindex ℝ _ (finCongr (φr.manifoldMorseIndex_eq_of_comp hσf₂).symm) o₂) hpqr
        y =
      hX₀'.morseYSign hX₁' hX₂' φp φq φr o₀ o₁ o₂
        (by rw [← φp.manifoldMorseIndex_eq_of_comp hσf₀, ← φq.manifoldMorseIndex_eq_of_comp hσf₁,
          ← φr.manifoldMorseIndex_eq_of_comp hσf₂, hpqr]) (σ y) := by
  rw [morseYSign_def, morseYSign_def,
    morseYComparison_pullback hX₀ hX₁ hX₂ hX₀' hX₁' hX₂' hσX₀ hσX₁ hσX₂ hσf₀ hσf₁ hσf₂ hφp hφq hφr
      hf₀' hy,
    Orientation.prod_reindex_finCongr, Orientation.reindex_finCongr_reindex_finCongr,
    ← Orientation.linearMapSign_reindex (finCongr (φp.manifoldMorseIndex_eq_of_comp hσf₀).symm)
      (o := o₀), Orientation.reindex_finCongr_reindex_finCongr]

/-- **Signed counts of Y-flow lines pull back.** The number of Y-flow lines of `(X₀, X₁, X₂)` from
`p` to `q` and `r` counted with their signs, in the pullbacks of the Morse charts `φp`, `φq` and
`φr` and for the orientations `o₀`, `o₁` and `o₂` transported to them, is the signed count of the
Y-flow lines of `(X₀', X₁', X₂')` from `σ p` to `σ q` and `σ r`. -/
theorem signedMorseYCount_pullback (hf₀' : IsMorse 𝓘(ℝ, E) f₀') :
    hX₀.signedMorseYCount hX₁ hX₂ (φp.pullback hσf₀) (φq.pullback hσf₁) (φr.pullback hσf₂)
        (Orientation.reindex ℝ _ (finCongr (φp.manifoldMorseIndex_eq_of_comp hσf₀).symm) o₀)
        (Orientation.reindex ℝ _ (finCongr (φq.manifoldMorseIndex_eq_of_comp hσf₁).symm) o₁)
        (Orientation.reindex ℝ _ (finCongr (φr.manifoldMorseIndex_eq_of_comp hσf₂).symm) o₂) hpqr =
      hX₀'.signedMorseYCount hX₁' hX₂' φp φq φr o₀ o₁ o₂
        (by rw [← φp.manifoldMorseIndex_eq_of_comp hσf₀, ← φq.manifoldMorseIndex_eq_of_comp hσf₁,
          ← φr.manifoldMorseIndex_eq_of_comp hσf₂, hpqr]) := by
  rw [signedMorseYCount_def, signedMorseYCount_def,
    ← image_morseYSlice_diffeomorph hX₀ hX₁ hX₂ hX₀' hX₁' hX₂' hσX₀ hσX₁ hσX₂,
    finsum_mem_image (g := ⇑σ) σ.injective.injOn]
  exact finsum_mem_congr rfl fun y hy ↦
    morseYSign_pullback hX₀ hX₁ hX₂ hX₀' hX₁' hX₂' hσX₀ hσX₁ hσX₂ hσf₀ hσf₁ hσf₂ hφp hφq hφr o₀ o₁
      o₂ hpqr hf₀' hy

end Sign

/-! ### The integral Morse diagonal and cup product -/

section Integral

variable (hσf₀ : f₀' ∘ σ = f₀) (hσf₁ : f₁' ∘ σ = f₁) (hσf₂ : f₂' ∘ σ = f₂)
  (𝔬₀' : MorseOrientation f₀' X₀') (𝔬₁' : MorseOrientation f₁' X₁')
  (𝔬₂' : MorseOrientation f₂' X₂') (hf₀' : IsMorse 𝓘(ℝ, E) f₀')

include hf₀'

/-- **The coefficients of the integral Morse diagonal pull back.** The coefficient of `q ⊗ r` in
the integral Morse diagonal of `p`, for the orientation data pulled back from `𝔬₀'`, `𝔬₁'` and
`𝔬₂'`, is the coefficient of `σ q ⊗ σ r` in the integral Morse diagonal of `σ p` for `𝔬₀'`, `𝔬₁'`
and `𝔬₂'`. -/
theorem signedMorseDiagonalCoeff_pullback (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂) :
    hX₀.signedMorseDiagonalCoeff hX₁ hX₂ (𝔬₀'.pullback hσf₀ hσX₀) (𝔬₁'.pullback hσf₁ hσX₁)
        (𝔬₂'.pullback hσf₂ hσX₂) p q r =
      hX₀'.signedMorseDiagonalCoeff hX₁' hX₂' 𝔬₀' 𝔬₁' 𝔬₂' (criticalPointsEquivOfComp hσf₀ p)
        (criticalPointsEquivOfComp hσf₁ q) (criticalPointsEquivOfComp hσf₂ r) := by
  have h₀ := manifoldMorseIndex_criticalPointsEquivOfComp hX₀' hσf₀ p
  have h₁ := manifoldMorseIndex_criticalPointsEquivOfComp hX₁' hσf₁ q
  have h₂ := manifoldMorseIndex_criticalPointsEquivOfComp hX₂' hσf₂ r
  by_cases hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r
  · rw [signedMorseDiagonalCoeff_eq_signedMorseYCount hpqr,
      signedMorseDiagonalCoeff_eq_signedMorseYCount (by rw [h₀, h₁, h₂, hpqr])]
    exact signedMorseYCount_pullback hX₀ hX₁ hX₂ hX₀' hX₁' hX₂' hσX₀ hσX₁ hσX₂ hσf₀ hσf₁ hσf₂
      (𝔬₀'.coord_mfderiv_chart _) (𝔬₁'.coord_mfderiv_chart _) (𝔬₂'.coord_mfderiv_chart _) _ _ _
      hpqr hf₀'
  · rw [signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne hpqr,
      signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (by rwa [h₀, h₁, h₂])]

variable (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₁' : IsMorse 𝓘(ℝ, E) f₁')
  (hf₂' : IsMorse 𝓘(ℝ, E) f₂') (R : Type*) [CommRing R]

/-- **Naturality of the integral Morse diagonal.** The bijections between the critical points of
the `fᵢ` and of the `fᵢ'` given by `σ` intertwine the integral Morse diagonal of `(X₀, X₁, X₂)`,
for the orientation data pulled back from `𝔬₀'`, `𝔬₁'` and `𝔬₂'`, with that of `(X₀', X₁', X₂')`
for `𝔬₀'`, `𝔬₁'` and `𝔬₂'`, over every commutative ring of coefficients. -/
theorem map_domLCongr_comp_signedMorseDiagonalMap_pullback :
    TensorProduct.map (Finsupp.domLCongr (criticalPointsEquivOfComp hσf₁)).toLinearMap
        (Finsupp.domLCongr (criticalPointsEquivOfComp hσf₂)).toLinearMap ∘ₗ
      hX₀.signedMorseDiagonalMap hX₁ hX₂ (𝔬₀'.pullback hσf₀ hσX₀) (𝔬₁'.pullback hσf₁ hσX₁)
        (𝔬₂'.pullback hσf₂ hσX₂) hf₁ hf₂ R =
    hX₀'.signedMorseDiagonalMap hX₁' hX₂' 𝔬₀' 𝔬₁' 𝔬₂' hf₁' hf₂' R ∘ₗ
      (Finsupp.domLCongr (criticalPointsEquivOfComp hσf₀)).toLinearMap := by
  refine Finsupp.lhom_ext fun p a ↦
    (finsuppTensorFinsupp' R _ _).injective <| Finsupp.ext fun x ↦ ?_
  obtain ⟨q, r⟩ := x
  obtain ⟨q, rfl⟩ := (criticalPointsEquivOfComp hσf₁).surjective q
  obtain ⟨r, rfl⟩ := (criticalPointsEquivOfComp hσf₂).surjective r
  rw [LinearMap.comp_apply, LinearMap.comp_apply, finsuppTensorFinsupp'_map_domLCongr_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    finsuppTensorFinsupp'_signedMorseDiagonalMap_single_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.domLCongr_single, finsuppTensorFinsupp'_signedMorseDiagonalMap_single_apply,
    signedMorseDiagonalCoeff_pullback hX₀ hX₁ hX₂ hX₀' hX₁' hX₂' hσX₀ hσX₁ hσX₂ hσf₀ hσf₁ hσf₂ 𝔬₀'
      𝔬₁' 𝔬₂' hf₀']

/-- **Naturality of the integral Morse cup product.** The cup product with coefficients in `R`, for
`(X₀, X₁, X₂)` and the orientation data pulled back from `𝔬₀'`, `𝔬₁'` and `𝔬₂'`, of two linear
forms pulled back along the bijections of critical points given by `σ` is the pullback of their cup
product for `(X₀', X₁', X₂')` and `𝔬₀'`, `𝔬₁'` and `𝔬₂'`. -/
theorem signedMorseCupProduct_comp_domLCongr_pullback
    (a : (criticalPoints 𝓘(ℝ, E) f₁' →₀ R) →ₗ[R] R)
    (b : (criticalPoints 𝓘(ℝ, E) f₂' →₀ R) →ₗ[R] R) :
    hX₀.signedMorseCupProduct hX₁ hX₂ (𝔬₀'.pullback hσf₀ hσX₀) (𝔬₁'.pullback hσf₁ hσX₁)
        (𝔬₂'.pullback hσf₂ hσX₂) hf₁ hf₂ R
        (a ∘ₗ (Finsupp.domLCongr (criticalPointsEquivOfComp hσf₁)).toLinearMap)
        (b ∘ₗ (Finsupp.domLCongr (criticalPointsEquivOfComp hσf₂)).toLinearMap) =
      hX₀'.signedMorseCupProduct hX₁' hX₂' 𝔬₀' 𝔬₁' 𝔬₂' hf₁' hf₂' R a b ∘ₗ
        (Finsupp.domLCongr (criticalPointsEquivOfComp hσf₀)).toLinearMap := by
  rw [signedMorseCupProduct_apply, signedMorseCupProduct_apply, ← LinearMap.cupProduct_apply,
    ← LinearMap.cupProduct_apply]
  exact LinearMap.cupProduct_comp_comp
    (map_domLCongr_comp_signedMorseDiagonalMap_pullback hX₀ hX₁ hX₂ hX₀' hX₁' hX₂' hσX₀ hσX₁ hσX₂
      hσf₀ hσf₁ hσf₂ 𝔬₀' 𝔬₁' 𝔬₂' hf₀' hf₁ hf₂ hf₁' hf₂' R) a b

end Integral

end IsAdaptedPseudoGradient

end TauCeti
