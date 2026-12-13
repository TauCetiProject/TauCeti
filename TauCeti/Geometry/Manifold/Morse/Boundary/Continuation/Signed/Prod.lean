/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Prod
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Prod
public import TauCeti.Geometry.Manifold.Morse.Boundary.Prod.Integral
public import TauCeti.Geometry.Manifold.Morse.Diffeomorph
import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Endpoints

/-!
# Integral continuation maps of a product manifold

Let `M` and `N` be compact boundaryless manifolds. On `M`, let `f₀` and `f₁` be Morse functions
with pseudo-gradients `X₀` and `X₁` adapted to them and orientation data `𝔬₀` and `𝔬₁`, and let
`Φ` be a diffeomorphism of `M`; on `N`, likewise `g₀`, `g₁`, `Y₀`, `Y₁`, `𝔬₀'`, `𝔬₁'` and `Ψ`. On
`M × N` the separated sums `fᵢ ∘ Prod.fst + gᵢ ∘ Prod.snd` carry the product fields `(Xᵢ, Yᵢ)`
(`TauCeti.IsAdaptedPseudoGradient.prod`) and the product orientation data
(`TauCeti.MorseOrientation.prod`), and `Φ × Ψ` is a diffeomorphism of `M × N`
(`Diffeomorph.prodCongrChartedSpaceProd`). This file computes the integral continuation map along
`Φ × Ψ` (`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap`) from the continuation maps along
`Φ` and along `Ψ`: it is their tensor product.

**Pulling back product orientation data.** The integral continuation map along `Φ × Ψ` is the signed
pair map of `(X₀, Y₀)` and the pulled-back field `(Φ × Ψ)^* (X₁, Y₁)`, for the product orientation
data of `𝔬₁` and `𝔬₁'` pulled back along `Φ × Ψ` (`TauCeti.MorseOrientation.pullback`). The
pulled-back field is the product `(Φ^* X₁, Ψ^* Y₁)`
(`Diffeomorph.mpullback_prodCongrChartedSpaceProd_prodVectorField`), and the pulled-back product
chart is the product of the pulled-back charts (`TauCeti.MorseChart.pullback_prod`). The
orientations differ only in how the coordinates of negative weight of the product chart are
indexed, and they agree once these are matched
(`TauCeti.MorseChart.map_negativeChange_pullback_prodOrientation`), so the pulled-back product
orientation data and the product of the pulled-back orientation data give the same signed counts
(`TauCeti.IsAdaptedPseudoGradient.signedPairCoeff_pullback_prod`).

**The product formula.** By the product formula for signed pair counts
(`TauCeti.IsAdaptedPseudoGradient.signedPairCoeff_prod`), the coefficient of `(q₁, q₂)` in the image
of `(p₁, p₂)` under the continuation map along `Φ × Ψ` is the product of the coefficients of `q₁`
in the image of `p₁` along `Φ` and of `q₂` in the image of `p₂` along `Ψ`
(`TauCeti.IsAdaptedPseudoGradient.signedContinuationCoeff_prod`). Under the identification of the
Morse chains of a separated sum with the tensor product of the chains of the summands
(`TauCeti.morseChainProdEquiv`), the continuation map along `Φ × Ψ` is therefore `Φ_* ⊗ Ψ_*`, over
every commutative ring
(`TauCeti.IsAdaptedPseudoGradient.morseChainProdEquiv_comp_signedContinuationMap`).
In particular, along a flow map of a Morse–Smale pseudo-gradient that one factor keeps at both ends,
that factor contributes the identity
(`IsMorseSmale.morseChainProdEquiv_comp_signedContinuationMap_prod_self_left` and `_right`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`): this compares, for instance, the separated sums
`f ∘ Prod.fst + g₀ ∘ Prod.snd` and `f ∘ Prod.fst + g₁ ∘ Prod.snd` through a continuation of `g₀`
to `g₁` alone.

**Chain maps.** For Morse–Smale pseudo-gradients, the integral Morse boundary of a product is
`∂ ⊗ 1 + ε ⊗ ∂` with the Koszul signs `ε p = (-1) ^ ind p`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseChainProdEquiv_comp_signedMorseBoundary`). The
continuation maps preserve the index, so they commute with these signs
(`TauCeti.IsAdaptedPseudoGradient.signEquiv_comp_signedContinuationMap`), and the continuation map
along `Φ × Ψ` commutes with the integral Morse boundaries of the products whenever those along `Φ`
and along `Ψ` commute with the boundaries of the factors
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signedContinuationMap_prod`).

## Main results

* `TauCeti.MorseChart.map_negativeChange_pullback_prodOrientation`: the pulled-back product
  orientation is the product of the pulled-back orientations, up to the change of indexing of the
  coordinates of negative weight.
* `TauCeti.IsAdaptedPseudoGradient.signedPairCoeff_pullback_prod`: the pulled-back product
  orientation data and the product of the pulled-back orientation data give the same signed counts.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedContinuationCoeff_prod`: the coefficients of the continuation map along `Φ × Ψ`.
* `morseChainProdEquiv_comp_signedContinuationMap`,
  `signedContinuationMap_morseChainProdEquiv_symm_tmul`: the continuation map along `Φ × Ψ` is the
  tensor product of the continuation maps along `Φ` and along `Ψ`.
* `IsMorseSmale.morseChainProdEquiv_comp_signedContinuationMap_prod_self_left`,
  `IsMorseSmale.morseChainProdEquiv_comp_signedContinuationMap_prod_self_right`: a factor carried
  along a flow map of a single Morse–Smale pseudo-gradient contributes the identity.
* `signedMorseBoundary_comp_signedContinuationMap_prod`: the continuation map along `Φ × Ψ` is a
  chain map when those along `Φ` and along `Ψ` are.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 2 (the Morse complex of a product) and §4.1
  (continuation maps over `ℤ`).
-/

public section

open Function Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M N M' N' : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E' N] [TopologicalSpace M'] [ChartedSpace E M']
  [TopologicalSpace N'] [ChartedSpace E' N']

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-! ### Pulled-back product orientations -/

namespace MorseChart

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [IsManifold 𝓘(ℝ, E) ∞ M']
  [IsManifold 𝓘(ℝ, E') ∞ N'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  {Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M'} {Ψ : N ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E')⟯ N'}
  {f : M → ℝ} {g : N → ℝ} {f' : M' → ℝ} {g' : N' → ℝ} (hf : f' ∘ Φ = f) (hg : g' ∘ Ψ = g)
  (hfg : (f' ∘ Prod.fst + g' ∘ Prod.snd) ∘ Φ.prodCongrChartedSpaceProd Ψ =
    f ∘ Prod.fst + g ∘ Prod.snd)
  {z : M × N} (φ : MorseChart E f' (Φ z.1)) (ψ : MorseChart E' g' (Ψ z.2))

/-- **The pulled-back product orientation is the product of the pulled-back orientations.** Pulling
the product orientation of `o` and `o'` back along `Φ × Ψ`, in the pulled-back product chart,
and transporting it to the product of the pulled-back charts (`TauCeti.MorseChart.pullback_prod`)
gives the product orientation of the pulled-back orientations of `o` and of `o'`. -/
theorem map_negativeChange_pullback_prodOrientation
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f' (Φ z.1))))
    (o' : Orientation ℝ ({j // ψ.weight j < 0} → ℝ)
      (Fin (manifoldMorseIndex 𝓘(ℝ, E') g' (Ψ z.2)))) :
    Orientation.map _
        (((φ.prod ψ).pullback hfg).negativeChange ((φ.pullback hf).prod (ψ.pullback hg)))
        (Orientation.reindex ℝ _ (finCongr ((φ.prod ψ).manifoldMorseIndex_eq_of_comp hfg).symm)
          (φ.prodOrientation ψ o o')) =
      (φ.pullback hf).prodOrientation (ψ.pullback hg)
        (Orientation.reindex ℝ _ (finCongr (φ.manifoldMorseIndex_eq_of_comp hf).symm) o)
        (Orientation.reindex ℝ _ (finCongr (ψ.manifoldMorseIndex_eq_of_comp hg).symm) o') := by
  -- Read both sides in the pairs of coordinates of negative weight of the two factors.
  apply (Orientation.map _ ((φ.pullback hf).prodNegativeEquiv (ψ.pullback hg))).injective
  have hL := map_prodNegativeEquiv_prodOrientation (φ := φ) (ψ := ψ) (op := o) (oq := o')
  rw [map_prodNegativeEquiv_prodOrientation, Orientation.prod_reindex_finCongr_left,
    Orientation.prod_reindex_finCongr_right, Orientation.reindex_finCongr_reindex_finCongr,
    ← (Orientation.map _ (φ.prodNegativeEquiv ψ)).symm_apply_eq.2 hL.symm]
  simp only [Orientation.map_symm, Orientation.map_reindex, ← Orientation.map_trans,
    Orientation.reindex_finCongr_reindex_finCongr]
  -- The coordinates of negative weight of the pulled-back product chart and of the product of the
  -- pulled-back charts form equal but different types, so `simp` does not combine these steps.
  erw [Orientation.reindex_finCongr_reindex_finCongr, Orientation.map_reindex,
    ← Orientation.map_trans]
  -- The coordinates of negative weight of the two product charts are matched index by index.
  have hw (k : Fin (Module.finrank ℝ (E × E'))) (h : (φ.prod ψ).weight k < 0)
      (h' : ((φ.pullback hf).prod (ψ.pullback hg)).weight k < 0) :
      φ.prodNegativeWeightEquiv ψ ⟨k, h⟩ =
        (φ.pullback hf).prodNegativeWeightEquiv (ψ.pullback hg) ⟨k, h'⟩ :=
    (Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩) <|
      (sumMap_val_prodNegativeWeightEquiv φ ψ _).trans
        (sumMap_val_prodNegativeWeightEquiv (φ.pullback hf) (ψ.pullback hg) ⟨k, h'⟩).symm
  have he : (φ.prodNegativeEquiv ψ).symm ≪≫ₗ
      (((φ.prod ψ).pullback hfg).negativeChange ((φ.pullback hf).prod (ψ.pullback hg)) ≪≫ₗ
        (φ.pullback hf).prodNegativeEquiv (ψ.pullback hg)) = LinearEquiv.refl ℝ _ := by
    ext ⟨a, b⟩ : 1
    set e := (φ.pullback hf).prodNegativeWeightEquiv (ψ.pullback hg)
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
      simp only [LinearEquiv.trans_apply, prodNegativeEquiv_apply,
        negativeChange_apply_of_eq (pullback_prod hf hg hfg φ ψ), prodNegativeEquiv_symm_apply,
        LinearEquiv.refl_apply]
    · exact (congrArg (Sum.elim a b) (hw _ _ (e.symm (Sum.inl j)).property)).trans (by simp)
    · exact (congrArg (Sum.elim a b) (hw _ _ (e.symm (Sum.inr j)).property)).trans (by simp)
  rw [he, Orientation.map_refl, Equiv.refl_apply]

end MorseChart

namespace IsAdaptedPseudoGradient

/-! ### Signed counts for pulled-back product orientation data -/

section PairCoeff

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [IsManifold 𝓘(ℝ, E) ∞ M']
  [IsManifold 𝓘(ℝ, E') ∞ N'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [CompactSpace M]
  [T2Space M] [CompactSpace N] [T2Space N]
  {Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M'} {Ψ : N ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E')⟯ N'}
  {f : M → ℝ} {g : N → ℝ} {f' : M' → ℝ} {g' : N' → ℝ}
  {X : (z : M) → TangentSpace 𝓘(ℝ, E) z} {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z}
  {X' : (z : M') → TangentSpace 𝓘(ℝ, E) z} {Y' : (z : N') → TangentSpace 𝓘(ℝ, E') z}
  {F : M × N → ℝ} {W : (z : M × N) → TangentSpace 𝓘(ℝ, E × E') z}
  (hW : IsAdaptedPseudoGradient F W)
  (hXY : IsAdaptedPseudoGradient (f ∘ Prod.fst + g ∘ Prod.snd) (Manifold.prodVectorField X Y))
  (𝔬 : MorseOrientation F W) (𝔬' : MorseOrientation f' X') (𝔬'' : MorseOrientation g' Y')
  (hf' : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f') (hg' : MDifferentiable 𝓘(ℝ, E') 𝓘(ℝ) g')
  (hfd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f) (hgd : MDifferentiable 𝓘(ℝ, E') 𝓘(ℝ) g)
  (hf : f' ∘ Φ = f) (hg : g' ∘ Ψ = g)
  (hfg : (f' ∘ Prod.fst + g' ∘ Prod.snd) ∘ Φ.prodCongrChartedSpaceProd Ψ =
    f ∘ Prod.fst + g ∘ Prod.snd)
  (hΦ : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ y (X y) = X' (Φ y))
  (hΨ : ∀ y, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') Ψ y (Y y) = Y' (Ψ y))
  (hσ : ∀ y, mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E × E') (Φ.prodCongrChartedSpaceProd Ψ) y
    (Manifold.prodVectorField X Y y) =
      Manifold.prodVectorField X' Y' (Φ.prodCongrChartedSpaceProd Ψ y))

/-- **Pulled-back product orientation data give the signed counts of the product of the
pulled-back orientation data.** If `Φ × Ψ` carries `(X, Y)` to `(X', Y')`, the product orientation
data of `𝔬'` and `𝔬''` pulled back along `Φ × Ψ` and the product of the orientation data `𝔬'`
pulled back along `Φ` and `𝔬''` pulled back along `Ψ` give the same coefficients of the signed
pair map from any pseudo-gradient `W` of `M × N` to `(X, Y)`. -/
theorem signedPairCoeff_pullback_prod (hF : IsMorse 𝓘(ℝ, E × E') F)
    (P : criticalPoints 𝓘(ℝ, E × E') F)
    (Q : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)) :
    hW.signedPairCoeff hXY 𝔬 ((𝔬'.prod 𝔬'' hf' hg').pullback hfg hσ) P Q =
      hW.signedPairCoeff hXY 𝔬 ((𝔬'.pullback hf hΦ).prod (𝔬''.pullback hg hΨ) hfd hgd) P Q := by
  obtain ⟨⟨q₁, q₂⟩, rfl⟩ := (criticalPointsCompFstAddCompSndEquiv f g hfd hgd).symm.surjective Q
  set Q := (criticalPointsCompFstAddCompSndEquiv f g hfd hgd).symm (q₁, q₂)
  by_cases hPQ : manifoldMorseIndex 𝓘(ℝ, E × E') F P =
    manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (Q : M × N)
  swap
  · exact (signedPairCoeff_eq_zero_of_morseIndex_ne hPQ).trans
      (signedPairCoeff_eq_zero_of_morseIndex_ne hPQ).symm
  -- The product field has its tangent spaces for the model `𝓘(ℝ, E).prod 𝓘(ℝ, E')`, so `rw`
  -- cannot rewrite the coefficients of the product; `Eq.trans` chains the formulas.
  refine (signedPairCoeff_of_morseIndex_eq hPQ).trans
    (Eq.trans ?_ (signedPairCoeff_of_morseIndex_eq hPQ).symm)
  set L := (𝔬'.prod 𝔬'' hf' hg').pullback hfg hσ
  set R := (𝔬'.pullback hf hΦ).prod (𝔬''.pullback hg hΨ) hfd hgd
  -- The charts and orientations of `L` and `R` at `Q` are, by definition, those of
  -- `TauCeti.MorseChart.map_negativeChange_pullback_prodOrientation`.
  have hC : Orientation.map _ ((L.chart Q).negativeChange (R.chart Q)) (L.orientation Q) =
      R.orientation Q :=
    MorseChart.map_negativeChange_pullback_prodOrientation hf hg hfg (z := ((q₁ : M), (q₂ : N)))
      (𝔬'.chart (criticalPointsEquivOfComp hf q₁)) (𝔬''.chart (criticalPointsEquivOfComp hg q₂))
      _ _
  have h := signedPairCount_map_negativeChange (hX₀ := hW) (hX₁ := hXY)
    (𝔬.coord_mfderiv_chart P) (𝔬.coord_mfderiv_chart P) (L.coord_mfderiv_chart Q)
    (R.coord_mfderiv_chart Q) hF (𝔬.orientation P) (L.orientation Q) hPQ
  rw [MorseChart.negativeChange_self, Orientation.map_refl, Equiv.refl_apply, hC] at h
  exact h.symm

end PairCoeff

/-! ### The continuation map along a product of diffeomorphisms -/

section Continuation

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f₀ f₁ : M → ℝ} {g₀ g₁ : N → ℝ} {X₀ X₁ : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y₀ Y₁ : (z : N) → TangentSpace 𝓘(ℝ, E') z} (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hY₀ : IsAdaptedPseudoGradient g₀ Y₀)
  (hY₁ : IsAdaptedPseudoGradient g₁ Y₁) (𝔬₀ : MorseOrientation f₀ X₀)
  (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₀' : MorseOrientation g₀ Y₀) (𝔬₁' : MorseOrientation g₁ Y₁)
  (Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (Ψ : N ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E')⟯ N)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg₀ : IsMorse 𝓘(ℝ, E') g₀)

include hf₀ hg₀ in
/-- **The coefficients of the continuation map along a product of diffeomorphisms.** For the
product orientation data, the coefficient of `(q₁, q₂)` in the image of `(p₁, p₂)` under the
integral continuation map along `Φ × Ψ` is the product of the coefficients of `q₁` in the image of
`p₁` under the continuation map along `Φ` and of `q₂` in the image of `p₂` under the continuation
map along `Ψ`. -/
theorem signedContinuationCoeff_prod (p₁ : criticalPoints 𝓘(ℝ, E) f₀)
    (q₁ : criticalPoints 𝓘(ℝ, E) f₁) (p₂ : criticalPoints 𝓘(ℝ, E') g₀)
    (q₂ : criticalPoints 𝓘(ℝ, E') g₁) :
    (hX₀.prod hY₀).signedContinuationCoeff (hX₁.prod hY₁)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable) (Φ.prodCongrChartedSpaceProd Ψ)
        ((criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable hY₀.mdifferentiable).symm
          (p₁, p₂))
        ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
          (q₁, q₂)) =
      hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p₁ q₁ *
        hY₀.signedContinuationCoeff hY₁ 𝔬₀' 𝔬₁' Ψ p₂ q₂ := by
  have hX₁Φ := hX₁.mpullback Φ
  have hY₁Ψ := hY₁.mpullback Ψ
  -- The continuation map is the signed pair map to the pulled-back product field, which is the
  -- product of the pulled-back fields. That field is generalized, so that it can be replaced.
  have key : ∀ (Z : (z : M × N) → TangentSpace 𝓘(ℝ, E × E') z)
      (hZ : IsAdaptedPseudoGradient
        ((f₁ ∘ Prod.fst + g₁ ∘ Prod.snd) ∘ Φ.prodCongrChartedSpaceProd Ψ) Z)
      (hσZ : ∀ y, mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E × E') (Φ.prodCongrChartedSpaceProd Ψ) y (Z y) =
        Manifold.prodVectorField X₁ Y₁ (Φ.prodCongrChartedSpaceProd Ψ y)),
      Z = Manifold.prodVectorField (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Φ X₁)
          (VectorField.mpullback 𝓘(ℝ, E') 𝓘(ℝ, E') Ψ Y₁) →
      (hX₀.prod hY₀).signedPairCoeff hZ (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
          ((𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable).pullback rfl hσZ)
          ((criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable
            hY₀.mdifferentiable).symm (p₁, p₂))
          ((criticalPointsEquivOfComp (σ := Φ.prodCongrChartedSpaceProd Ψ) rfl).symm
            ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable
              hY₁.mdifferentiable).symm (q₁, q₂))) =
        hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p₁ q₁ *
          hY₀.signedContinuationCoeff hY₁ 𝔬₀' 𝔬₁' Ψ p₂ q₂ := by
    rintro Z hZ hσZ rfl
    -- The critical point `(Φ × Ψ)⁻¹ (q₁, q₂)` is `(Φ⁻¹ q₁, Ψ⁻¹ q₂)` by definition.
    refine (signedPairCoeff_pullback_prod (hX₀.prod hY₀) (hX₁Φ.prod hY₁Ψ) _ 𝔬₁ 𝔬₁'
      hX₁.mdifferentiable hY₁.mdifferentiable hX₁Φ.mdifferentiable hY₁Ψ.mdifferentiable rfl rfl rfl
      (Φ.mfderiv_apply_mpullback (by simp) X₁) (Ψ.mfderiv_apply_mpullback (by simp) Y₁) hσZ
      (hf₀.comp_fst_add_comp_snd_chartedSpaceProd hg₀) _ _).trans ?_
    exact (signedPairCoeff_prod hX₀ hX₁Φ hY₀ hY₁Ψ hf₀ hg₀ 𝔬₀
      (𝔬₁.pullback rfl (Φ.mfderiv_apply_mpullback (by simp) X₁)) 𝔬₀'
      (𝔬₁'.pullback rfl (Ψ.mfderiv_apply_mpullback (by simp) Y₁)) p₁
      ((criticalPointsEquivOfComp (σ := Φ) (f' := f₁) rfl).symm q₁) p₂
      ((criticalPointsEquivOfComp (σ := Ψ) (f' := g₁) rfl).symm q₂)).trans
      (congrArg₂ (· * ·) (signedContinuationCoeff_def ..).symm
        (signedContinuationCoeff_def ..).symm)
  exact (signedContinuationCoeff_def ..).trans
    (key _ _ _ (Φ.mpullback_prodCongrChartedSpaceProd_prodVectorField Ψ (by simp) X₁ Y₁))

variable (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hg₁ : IsMorse 𝓘(ℝ, E') g₁) (R : Type*) [CommRing R]

include hf₀ hg₀ in
/-- **The continuation map along a product of diffeomorphisms is the tensor product of the
continuation maps.** For the product orientation data and any commutative ring `R`, under the
identifications of the Morse chains of the separated sums with the tensor products of the chains
of the summands, the integral continuation map along `Φ × Ψ` is `Φ_* ⊗ Ψ_*`, the tensor product of
the integral continuation maps along `Φ` and along `Ψ`. -/
theorem morseChainProdEquiv_comp_signedContinuationMap :
    (morseChainProdEquiv f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable).toLinearMap ∘ₗ
        (hX₀.prod hY₀).signedContinuationMap (hX₁.prod hY₁)
          (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
          (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable) (Φ.prodCongrChartedSpaceProd Ψ)
          (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁) R =
      TensorProduct.map (hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R)
          (hY₀.signedContinuationMap hY₁ 𝔬₀' 𝔬₁' Ψ hg₁ R) ∘ₗ
        (morseChainProdEquiv f₀ g₀ R hX₀.mdifferentiable hY₀.mdifferentiable).toLinearMap := by
  -- Compare both sides on the basis vectors, coefficient by coefficient after returning to the
  -- chains of the separated sum.
  refine Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_
  obtain ⟨⟨p₁, p₂⟩, rfl⟩ := (criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable
    hY₀.mdifferentiable).symm.surjective P
  refine (morseChainProdEquiv f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable).symm.injective
    (Finsupp.ext fun Q ↦ ?_)
  obtain ⟨⟨q₁, q₂⟩, rfl⟩ := (criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable
    hY₁.mdifferentiable).symm.surjective Q
  -- As for the coefficients, the continuation map of the product is evaluated through `Eq.trans`
  -- rather than `rw`.
  refine (congrArg (fun c ↦ c
      ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
        (q₁, q₂)))
    ((morseChainProdEquiv f₁ g₁ R _ _).symm_apply_apply _)).trans <|
    (signedContinuationMap_single_apply (hX₀.prod hY₀) (hX₁.prod hY₁) _ _ _
      (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁) _ _ _).trans ?_
  rw [one_mul, signedContinuationCoeff_prod hX₀ hX₁ hY₀ hY₁ 𝔬₀ 𝔬₁ 𝔬₀' 𝔬₁' Φ Ψ hf₀ hg₀]
  simp [morseChainProdEquiv_def, finsuppTensorFinsupp'_symm_single_eq_tmul_single_one,
    finsuppTensorFinsupp'_apply_apply]

include hf₀ hg₀ in
/-- **The continuation map along a product of diffeomorphisms on a cross product of chains.** For
the product orientation data and any commutative ring `R`, the integral continuation map along
`Φ × Ψ` sends the chain corresponding to `c ⊗ d` to the chain corresponding to `Φ_* c ⊗ Ψ_* d`. -/
theorem signedContinuationMap_morseChainProdEquiv_symm_tmul (c : criticalPoints 𝓘(ℝ, E) f₀ →₀ R)
    (d : criticalPoints 𝓘(ℝ, E') g₀ →₀ R) :
    (hX₀.prod hY₀).signedContinuationMap (hX₁.prod hY₁)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable) (Φ.prodCongrChartedSpaceProd Ψ)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁) R
        ((morseChainProdEquiv f₀ g₀ R hX₀.mdifferentiable hY₀.mdifferentiable).symm (c ⊗ₜ d)) =
      (morseChainProdEquiv f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable).symm
        (hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R c ⊗ₜ
          hY₀.signedContinuationMap hY₁ 𝔬₀' 𝔬₁' Ψ hg₁ R d) := by
  rw [LinearEquiv.eq_symm_apply]
  simpa using LinearMap.congr_fun
    (morseChainProdEquiv_comp_signedContinuationMap hX₀ hX₁ hY₀ hY₁ 𝔬₀ 𝔬₁ 𝔬₀' 𝔬₁' Φ Ψ hf₀ hg₀
      hf₁ hg₁ R)
    ((morseChainProdEquiv f₀ g₀ R hX₀.mdifferentiable hY₀.mdifferentiable).symm (c ⊗ₜ d))

include hf₀ hg₀ in
/-- **The continuation map along a product of diffeomorphisms is a chain map** when the
continuation maps of the factors are. For Morse–Smale pseudo-gradients, the product orientation
data and any commutative ring `R`, if the integral continuation maps along `Φ` and along `Ψ` commute
with the integral Morse boundaries of the factors, then the integral continuation map along `Φ × Ψ`
commutes with those of the products: both boundaries are `∂ ⊗ 1 + ε ⊗ ∂` with the Koszul signs
`ε p = (-1) ^ ind p`, which the continuation map along `Φ` preserves. -/
theorem signedMorseBoundary_comp_signedContinuationMap_prod (hX₀s : hX₀.IsMorseSmale)
    (hX₁s : hX₁.IsMorseSmale) (hY₀s : hY₀.IsMorseSmale) (hY₁s : hY₁.IsMorseSmale)
    (hΦ : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (hΨ : hY₁.signedMorseBoundary 𝔬₁' hg₁ R ∘ₗ hY₀.signedContinuationMap hY₁ 𝔬₀' 𝔬₁' Ψ hg₁ R =
      hY₀.signedContinuationMap hY₁ 𝔬₀' 𝔬₁' Ψ hg₁ R ∘ₗ hY₀.signedMorseBoundary 𝔬₀' hg₀ R) :
    (hX₁.prod hY₁).signedMorseBoundary (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁) R ∘ₗ
        (hX₀.prod hY₀).signedContinuationMap (hX₁.prod hY₁)
          (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
          (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable) (Φ.prodCongrChartedSpaceProd Ψ)
          (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁) R =
      (hX₀.prod hY₀).signedContinuationMap (hX₁.prod hY₁)
          (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
          (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable) (Φ.prodCongrChartedSpaceProd Ψ)
          (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁) R ∘ₗ
        (hX₀.prod hY₀).signedMorseBoundary (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
          (hf₀.comp_fst_add_comp_snd_chartedSpaceProd hg₀) R := by
  -- Through the identifications of the chains with tensor products, both boundaries become
  -- `∂ ⊗ 1 + ε ⊗ ∂` and the continuation map becomes `Φ_* ⊗ Ψ_*`, and these commute.
  have hB₀ := hX₀s.morseChainProdEquiv_comp_signedMorseBoundary hf₀ hg₀ 𝔬₀ 𝔬₀' hY₀s R
  have hB₁ := hX₁s.morseChainProdEquiv_comp_signedMorseBoundary hf₁ hg₁ 𝔬₁ 𝔬₁' hY₁s R
  have hC := morseChainProdEquiv_comp_signedContinuationMap hX₀ hX₁ hY₀ hY₁ 𝔬₀ 𝔬₁ 𝔬₀' 𝔬₁' Φ Ψ hf₀
    hg₀ hf₁ hg₁ R
  have hT : ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor (criticalPoints 𝓘(ℝ, E') g₁ →₀ R) +
        TensorProduct.map (Finsupp.signEquiv (A := R) R fun p : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ p).toLinearMap
          (hY₁.signedMorseBoundary 𝔬₁' hg₁ R)) ∘ₗ
        TensorProduct.map (hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R)
          (hY₀.signedContinuationMap hY₁ 𝔬₀' 𝔬₁' Ψ hg₁ R) =
      TensorProduct.map (hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R)
          (hY₀.signedContinuationMap hY₁ 𝔬₀' 𝔬₁' Ψ hg₁ R) ∘ₗ
        ((hX₀.signedMorseBoundary 𝔬₀ hf₀ R).rTensor (criticalPoints 𝓘(ℝ, E') g₀ →₀ R) +
          TensorProduct.map (Finsupp.signEquiv (A := R) R fun p : criticalPoints 𝓘(ℝ, E) f₀ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₀ p).toLinearMap
            (hY₀.signedMorseBoundary 𝔬₀' hg₀ R)) := by
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.rTensor, LinearMap.rTensor,
      ← TensorProduct.map_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, hΦ, hΨ, LinearMap.id_comp, LinearMap.comp_id,
      signEquiv_comp_signedContinuationMap hX₀ hX₁ 𝔬₀ 𝔬₁ Φ hf₁ fun n ↦ (-1) ^ n]
  -- The maps of the product carry their tangent spaces for the model `𝓘(ℝ, E).prod 𝓘(ℝ, E')`, so
  -- `rw` cannot rewrite them; `Eq.trans` chains the conjugations.
  refine (LinearMap.cancel_left
    (morseChainProdEquiv f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable).injective).1 ?_
  exact (LinearMap.comp_assoc _ _ _).symm.trans <| (congrArg (· ∘ₗ _) hB₁).trans <|
    (LinearMap.comp_assoc _ _ _).trans <| (congrArg (_ ∘ₗ ·) hC).trans <|
    (LinearMap.comp_assoc _ _ _).symm.trans <| (congrArg (· ∘ₗ _) hT).trans <|
    (LinearMap.comp_assoc _ _ _).trans <| (congrArg (_ ∘ₗ ·) hB₀.symm).trans <|
    (LinearMap.comp_assoc _ _ _).symm.trans <| (congrArg (· ∘ₗ _) hC.symm).trans <|
    LinearMap.comp_assoc _ _ _

end Continuation

/-! ### A factor carried along a flow map -/

section Self

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f f₀ f₁ : M → ℝ} {g g₀ g₁ : N → ℝ} {X X₀ X₁ : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y Y₀ Y₁ : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX : IsAdaptedPseudoGradient f X}
  {hY : IsAdaptedPseudoGradient g Y} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hY₀ : IsAdaptedPseudoGradient g₀ Y₀}
  {hY₁ : IsAdaptedPseudoGradient g₁ Y₁} (R : Type*) [CommRing R]

/-- **A first factor carried along a flow map contributes the identity.** For a Morse–Smale
pseudo-gradient `X` with orientation data `𝔬` and a diffeomorphism `Φ` which is a flow map of `X`,
the integral continuation map along `Φ × Ψ` from the product field `(X, Y₀)` to `(X, Y₁)`, for the
product orientation data, is `1 ⊗ Ψ_*` under the identifications of the Morse chains with tensor
products, where `Ψ_*` is the integral continuation map along `Ψ`. -/
theorem IsMorseSmale.morseChainProdEquiv_comp_signedContinuationMap_prod_self_left
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (hg₀ : IsMorse 𝓘(ℝ, E') g₀)
    (hg₁ : IsMorse 𝓘(ℝ, E') g₁) (𝔬 : MorseOrientation f X) (𝔬₀' : MorseOrientation g₀ Y₀)
    (𝔬₁' : MorseOrientation g₁ Y₁) {Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {t : ℝ}
    (hΦ : ⇑Φ = hX.flow t) (Ψ : N ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E')⟯ N) :
    (morseChainProdEquiv f g₁ R hX.mdifferentiable hY₁.mdifferentiable).toLinearMap ∘ₗ
        (hX.prod hY₀).signedContinuationMap (hX.prod hY₁)
          (𝔬.prod 𝔬₀' hX.mdifferentiable hY₀.mdifferentiable)
          (𝔬.prod 𝔬₁' hX.mdifferentiable hY₁.mdifferentiable) (Φ.prodCongrChartedSpaceProd Ψ)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg₁) R =
      (hY₀.signedContinuationMap hY₁ 𝔬₀' 𝔬₁' Ψ hg₁ R).lTensor _ ∘ₗ
        (morseChainProdEquiv f g₀ R hX.mdifferentiable hY₀.mdifferentiable).toLinearMap := by
  rw [morseChainProdEquiv_comp_signedContinuationMap hX hX hY₀ hY₁ 𝔬 𝔬 𝔬₀' 𝔬₁' Φ Ψ hf hg₀ hf hg₁,
    h.signedContinuationMap_eq_id_of_coe_eq_flow hf 𝔬 hΦ, LinearMap.lTensor_def]

/-- **A second factor carried along a flow map contributes the identity.** For a Morse–Smale
pseudo-gradient `Y` with orientation data `𝔬'` and a diffeomorphism `Ψ` which is a flow map of
`Y`, the integral continuation map along `Φ × Ψ` from the product field `(X₀, Y)` to `(X₁, Y)`, for
the product orientation data, is `Φ_* ⊗ 1` under the identifications of the Morse chains with tensor
products, where `Φ_*` is the integral continuation map along `Φ`. -/
theorem IsMorseSmale.morseChainProdEquiv_comp_signedContinuationMap_prod_self_right
    (h : hY.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hg : IsMorse 𝓘(ℝ, E') g) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
    (𝔬' : MorseOrientation g Y) (Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    {Ψ : N ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E')⟯ N} {t : ℝ} (hΨ : ⇑Ψ = hY.flow t) :
    (morseChainProdEquiv f₁ g R hX₁.mdifferentiable hY.mdifferentiable).toLinearMap ∘ₗ
        (hX₀.prod hY).signedContinuationMap (hX₁.prod hY)
          (𝔬₀.prod 𝔬' hX₀.mdifferentiable hY.mdifferentiable)
          (𝔬₁.prod 𝔬' hX₁.mdifferentiable hY.mdifferentiable) (Φ.prodCongrChartedSpaceProd Ψ)
          (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg) R =
      (hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R).rTensor _ ∘ₗ
        (morseChainProdEquiv f₀ g R hX₀.mdifferentiable hY.mdifferentiable).toLinearMap := by
  rw [morseChainProdEquiv_comp_signedContinuationMap hX₀ hX₁ hY hY 𝔬₀ 𝔬₁ 𝔬' 𝔬' Φ Ψ hf₀ hg hf₁ hg,
    h.signedContinuationMap_eq_id_of_coe_eq_flow hg 𝔬' hΨ, LinearMap.rTensor_def]

end Self

end IsAdaptedPseudoGradient

end TauCeti
