/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.ChartedSpaceProd
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Endpoints
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Prod

/-!
# Integral continuation maps of a product manifold along products of diffeomorphisms

Let `M` and `N` be compact boundaryless manifolds. On `M`, let `f₀` and `f₁` be Morse functions
with pseudo-gradients `X₀` and `X₁` adapted to them and orientation data `𝔬₀` and `𝔬₁`; on `N`,
likewise `g₀`, `g₁`, `Y₀`, `Y₁`, `𝔬₀'` and `𝔬₁'`. On `M × N` the separated sums
`fᵢ ∘ Prod.fst + gᵢ ∘ Prod.snd` carry the product fields `(Xᵢ, Yᵢ)` and the product orientation
data (`TauCeti.MorseOrientation.prod`). The integral continuation map along a diffeomorphism `Φ`
(`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap`) counts the points of
`W^u_{X₀}(p) ∩ Φ⁻¹ (W^s_{X₁}(q))` with signs, for the orientation data of the target pulled back
along `Φ`. This file proves that along a product `Φ = Φ₁ × Φ₂` of diffeomorphisms of the factors
(`Diffeomorph.prodCongrChartedSpaceProd`) the integral continuation map of the product data is the
tensor product of the integral continuation maps of the factors, over every commutative ring:

`Φ (c ⊗ d) = Φ₁ c ⊗ Φ₂ d`

(`TauCeti.IsAdaptedPseudoGradient.morseChainProdEquiv_comp_signedContinuationMap`), under the
identification of the Morse chains of a separated sum with the tensor product of the chains of the
summands (`TauCeti.morseChainProdEquiv`). This is the product formula for the comparison maps of
Morse homology on a product, extending the one for signed pair maps
(`TauCeti.IsAdaptedPseudoGradient.morseChainProdEquiv_comp_signedPairMap`) to continuation maps
along diffeomorphisms. In particular, along `id × Φ₂` with a single Morse–Smale
pseudo-gradient on the first factor, it is `1 ⊗ Φ₂`
(`IsMorseSmale.morseChainProdEquiv_comp_signedContinuationMap_prod_self_left` in the namespace
`TauCeti.IsAdaptedPseudoGradient`), which compares two separated sums `f ∘ Prod.fst + g₀ ∘ Prod.snd`
and `f ∘ Prod.fst + g₁ ∘ Prod.snd` through a continuation of the second factor alone.

**Pulling back the product data.** The integral continuation coefficient along `Φ` is the signed
pair coefficient of `(X₀ × Y₀, Φ^* (X₁ × Y₁))`, for the product orientation data of the target
pulled back along `Φ`. The pulled-back product field is the product of the pulled-back fields
(`TauCeti.Manifold.mpullback_prodCongrChartedSpaceProd_prodVectorField`), and the pullback of a
product of Morse charts has the same chart as the product of the pulled-back charts
(`TauCeti.MorseChart.pullback_prod_toChart`). The two Morse charts differ only in the order in
which the pullback and the product are taken, so the change of negative coordinates between them
(`TauCeti.MorseChart.negativeChange`) reads a vector of negative weight of one in the coordinates of
the other, and it carries the pulled-back product orientation to the product of the pulled-back
orientations (`TauCeti.MorseChart.map_negativeChange_pullback_prod_prodOrientation`). Since the
signed counts do not depend on the Morse charts
(`TauCeti.IsAdaptedPseudoGradient.signedPairCount_map_negativeChange`), the coefficient is the
signed pair coefficient of the product data `(X₀ × Y₀, Φ₁^* X₁ × Φ₂^* Y₁)` with the product of the
pulled-back orientation data
(`TauCeti.IsAdaptedPseudoGradient.signedContinuationCoeff_prodCongrChartedSpaceProd`), and the
product formula for signed pair coefficients
(`TauCeti.IsAdaptedPseudoGradient.signedPairCoeff_prod`) splits it as the product of the
coefficients of the factors (`TauCeti.IsAdaptedPseudoGradient.signedContinuationCoeff_prod`).

## Main results

* `TauCeti.MorseChart.negativeChange_apply_of_toChart_eq`: between two Morse charts with the same
  chart, the change of negative coordinates reads a vector of one in the coordinates of the other.
* `TauCeti.MorseChart.pullback_prod_toChart`,
  `TauCeti.MorseChart.negativeChange_pullback_prod_trans_prodNegativeEquiv`,
  `TauCeti.MorseChart.map_negativeChange_pullback_prod_prodOrientation`: the pullback of a product
  of Morse charts and the product of the pullbacks have the same chart, and the change of negative
  coordinates between them matches the splittings and the product orientations.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedPairCount_congr_field`: equal fields give equal signed counts.
* `signedContinuationCoeff_prodCongrChartedSpaceProd`: the continuation coefficient into product
  data along a product of diffeomorphisms is the signed pair coefficient of the product of the
  pulled-back data.
* `signedContinuationCoeff_prod`: the continuation coefficients of product data along a product of
  diffeomorphisms are the products of the coefficients of the factors.
* `morseChainProdEquiv_comp_signedContinuationMap`,
  `signedContinuationMap_morseChainProdEquiv_symm_tmul`: the integral continuation map of product
  data along a product of diffeomorphisms is the tensor product of the integral continuation maps.
* `IsMorseSmale.morseChainProdEquiv_comp_signedContinuationMap_prod_self_left`,
  `IsMorseSmale.morseChainProdEquiv_comp_signedContinuationMap_prod_self_right`: a factor with a
  single Morse–Smale pseudo-gradient, along the identity, contributes the identity.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 2 (the Morse complex of a product) and §4.1
  (continuation maps and their coefficients over `ℤ`).
-/

public section

open Function Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
  [ChartedSpace E' N]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-! ### Two Morse charts with the same chart -/

namespace MorseChart

section SameChart

variable {F L : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace L] [ChartedSpace F L] {f : L → ℝ} {z : L}
  {φ φ' : MorseChart F f z}

/-- **Two Morse charts with the same chart.** If `φ` and `φ'` have the same underlying chart, the
transition map is the identity near `0`, so the change of negative coordinates reads the vector
with coordinates `c` of negative weight in `φ` in the coordinates of `φ'`. -/
theorem negativeChange_apply_of_toChart_eq (h : φ.toChart = φ'.toChart)
    (c : {i // φ.weight i < 0} → ℝ) :
    φ.negativeChange φ' c = φ'.negativeCoord (φ.negativeExtend c) := by
  -- Near `0`, the transition map from `φ` to `φ'` is the identity.
  have h' : fderiv ℝ (φ.toChart.symm.trans φ'.toChart) 0 = ContinuousLinearMap.id ℝ F := by
    refine (Filter.EventuallyEq.fderiv_eq ?_).trans fderiv_id
    have h0 : (0 : F) ∈ φ.toChart.target := by
      simpa using φ.toChart.map_source φ.mem_source
    filter_upwards [φ.toChart.open_target.mem_nhds h0] with y hy
    simp [← h, φ.toChart.right_inv hy]
  rw [negativeChange_apply, h', ContinuousLinearMap.id_apply]

end SameChart

/-! ### Morse charts pulled back along a product of diffeomorphisms -/

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] {f : M → ℝ} {g : N → ℝ} {x : M}
  {y : N} (Φ₁ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (Φ₂ : N ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E')⟯ N)
  (φ : MorseChart E f (Φ₁ x)) (ψ : MorseChart E' g (Φ₂ y))

/-- **Pulling back a product of Morse charts along a product of diffeomorphisms** gives the same
chart as the product of the pulled-back Morse charts: both are `(φ ∘ Φ₁) × (ψ ∘ Φ₂)`. -/
theorem pullback_prod_toChart :
    ((φ.prod ψ).pullback (σ := Φ₁.prodCongrChartedSpaceProd Φ₂) (x := (x, y)) rfl).toChart =
      ((φ.pullback (σ := Φ₁) rfl).prod (ψ.pullback (σ := Φ₂) rfl)).toChart := by
  have h₁ := prod_toChart φ ψ
  have h₂ := prod_toChart (φ.pullback (σ := Φ₁) rfl) (ψ.pullback (σ := Φ₂) rfl)
  refine OpenPartialHomeomorph.ext _ _ (fun z ↦ ?_) (fun z ↦ ?_) ?_
  · simp only [h₁, h₂]
    rfl
  · simp only [h₁, h₂]
    rfl
  · simp only [h₁, h₂, OpenPartialHomeomorph.prod_source]
    rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- **The change of negative coordinates between the two pulled-back product charts** is
compatible with the splittings of the coordinates of negative weight: followed by the splitting of
the product of the pullbacks of `φ` and `ψ`, the change of negative coordinates from the pullback
of `φ × ψ` along `Φ₁ × Φ₂` is the splitting of `φ × ψ`. -/
theorem negativeChange_pullback_prod_trans_prodNegativeEquiv :
    (((φ.prod ψ).pullback (σ := Φ₁.prodCongrChartedSpaceProd Φ₂) (x := (x, y)) rfl).negativeChange
        ((φ.pullback (σ := Φ₁) rfl).prod (ψ.pullback (σ := Φ₂) rfl))).trans
      ((φ.pullback (σ := Φ₁) rfl).prodNegativeEquiv (ψ.pullback (σ := Φ₂) rfl)) =
      φ.prodNegativeEquiv ψ := by
  set A := (φ.prod ψ).pullback (σ := Φ₁.prodCongrChartedSpaceProd Φ₂) (x := (x, y)) rfl
  set B := (φ.pullback (σ := Φ₁) rfl).prod (ψ.pullback (σ := Φ₂) rfl) with hB
  -- The two charts have the same weights and coordinates, those of `φ` followed by those of `ψ`.
  have hw (i) : B.weight i = A.weight i := by
    rw [hB, prod_weight_apply]
    exact (prod_weight_apply φ ψ i).symm
  have hc (w : E × E') (i) : B.coord w i = A.coord w i := by
    rw [hB, prod_coord_apply]
    exact (prod_coord_apply φ ψ w i).symm
  -- Both splittings of the coordinates of negative weight pick the same index of `E × E'`.
  have hval (s : {j // φ.weight j < 0} ⊕ {j // ψ.weight j < 0}) :
      (((φ.pullback (σ := Φ₁) rfl).prodNegativeWeightEquiv (ψ.pullback (σ := Φ₂) rfl)).symm
        s).val = ((φ.prodNegativeWeightEquiv ψ).symm s).val := by
    refine (MorseBottChart.prodIndexEquiv E E').injective ?_
    rw [← sumMap_val_prodNegativeWeightEquiv, ← sumMap_val_prodNegativeWeightEquiv,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  -- The change of negative coordinates reads the coordinates of `A` in those of `B`.
  refine LinearEquiv.ext fun v ↦ ?_
  rw [LinearEquiv.trans_apply, negativeChange_apply_of_toChart_eq
    (pullback_prod_toChart Φ₁ Φ₂ φ ψ), prodNegativeEquiv_apply, prodNegativeEquiv_apply]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
  · exact (MorseBottChart.negativeCoord_apply _ _ _).trans <| (hc _ _).trans <|
      (A.coord_negativeExtend_of_weight_neg v ⟨_, (hw _).symm.trans_lt
        (((φ.pullback (σ := Φ₁) rfl).prodNegativeWeightEquiv
          (ψ.pullback (σ := Φ₂) rfl)).symm _).prop⟩).trans
        (congrArg v (Subtype.ext (hval _)))

/-- **The pulled-back product orientation is the product of the pulled-back orientations.** The
change of negative coordinates from the pullback of the product chart `φ × ψ` along `Φ₁ × Φ₂` to
the product of the pullbacks of `φ` and `ψ` carries the pullback of the product orientation of `o₁`
and `o₂` to the product orientation of their pullbacks. -/
theorem map_negativeChange_pullback_prod_prodOrientation
    (o₁ : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f (Φ₁ x))))
    (o₂ : Orientation ℝ ({i // ψ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g (Φ₂ y)))) :
    Orientation.map _ (((φ.prod ψ).pullback (σ := Φ₁.prodCongrChartedSpaceProd Φ₂) (x := (x, y))
        rfl).negativeChange ((φ.pullback (σ := Φ₁) rfl).prod (ψ.pullback (σ := Φ₂) rfl)))
      (Orientation.reindex ℝ _ (finCongr ((φ.prod ψ).manifoldMorseIndex_eq_of_comp
        (σ := Φ₁.prodCongrChartedSpaceProd Φ₂) (x := (x, y)) rfl).symm)
        (φ.prodOrientation ψ o₁ o₂)) =
      (φ.pullback (σ := Φ₁) rfl).prodOrientation (ψ.pullback (σ := Φ₂) rfl)
        (Orientation.reindex ℝ _
          (finCongr (φ.manifoldMorseIndex_eq_of_comp (σ := Φ₁) (x := x) rfl).symm) o₁)
        (Orientation.reindex ℝ _
          (finCongr (ψ.manifoldMorseIndex_eq_of_comp (σ := Φ₂) (x := y) rfl).symm) o₂) := by
  -- Compare both sides after the splitting of the coordinates of negative weight of the product
  -- of the pullbacks: both are the product orientation of `o₁` and `o₂`, reindexed.
  apply (Orientation.map _ ((φ.pullback (σ := Φ₁) rfl).prodNegativeEquiv
    (ψ.pullback (σ := Φ₂) rfl))).injective
  refine ((Orientation.map_trans _ _ _).symm.trans ?_).trans
    (map_prodNegativeEquiv_prodOrientation (φ := φ.pullback (σ := Φ₁) rfl)
      (ψ := ψ.pullback (σ := Φ₂) rfl)).symm
  rw [negativeChange_pullback_prod_trans_prodNegativeEquiv]
  refine (Orientation.map_reindex _ _ _).trans ?_
  refine (congrArg _ (map_prodNegativeEquiv_prodOrientation (φ := φ) (ψ := ψ))).trans ?_
  refine (Orientation.reindex_finCongr_reindex_finCongr _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg _ (Orientation.prod_reindex_finCongr _ _ _ _ _ _).symm)
  exact (Orientation.reindex_finCongr_reindex_finCongr _ _ _).symm

end MorseChart

/-! ### Continuation coefficients along a product of diffeomorphisms -/

namespace IsAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f₀ f₁ : M → ℝ} {g₀ g₁ : N → ℝ} {X₀ X₁ : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y₀ Y₁ : (z : N) → TangentSpace 𝓘(ℝ, E') z} (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hY₀ : IsAdaptedPseudoGradient g₀ Y₀)
  (hY₁ : IsAdaptedPseudoGradient g₁ Y₁) (𝔬₀ : MorseOrientation f₀ X₀)
  (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₀' : MorseOrientation g₀ Y₀) (𝔬₁' : MorseOrientation g₁ Y₁)
  (Φ₁ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (Φ₂ : N ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E')⟯ N)

/-- **Equal fields give equal signed counts**: the signed count of `(Z₀, Z₁)` is that of
`(Z₀, Z₁')` when `Z₁ = Z₁'`, for the same Morse charts and orientations. This compares two
expressions of one field, such as a pullback of a product field and the product of the pullbacks,
whose orientation data differ. -/
theorem signedPairCount_congr_field {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {L : Type*} [TopologicalSpace L] [ChartedSpace F L]
    [IsManifold 𝓘(ℝ, F) ∞ L] [CompactSpace L] [T2Space L] {F₀ F₁ : L → ℝ}
    {Z₀ Z₁ Z₁' : (z : L) → TangentSpace 𝓘(ℝ, F) z} (h : Z₁ = Z₁')
    (hZ₀ : IsAdaptedPseudoGradient F₀ Z₀) (hZ₁ : IsAdaptedPseudoGradient F₁ Z₁)
    (hZ₁' : IsAdaptedPseudoGradient F₁ Z₁') {p q : L} (φp : MorseChart F F₀ p)
    (φq : MorseChart F F₁ q)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, F) F₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, F) F₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, F) F₀ p = manifoldMorseIndex 𝓘(ℝ, F) F₁ q) :
    hZ₀.signedPairCount hZ₁ φp φq op oq hpq = hZ₀.signedPairCount hZ₁' φp φq op oq hpq := by
  subst h
  rfl

/-- **Continuation into product data along a product of diffeomorphisms.** For any pseudo-gradient
`Z₀` on `M × N` adapted to a Morse function, with orientation data `𝔬`, the coefficient of
`(q₁, q₂)` in the image of `P` under the integral continuation map along `Φ₁ × Φ₂` into the product
data `(X₁ × Y₁, 𝔬₁ × 𝔬₁')` is the signed pair coefficient of `(Z₀, Φ₁^* X₁ × Φ₂^* Y₁)`, for the
product of the orientation data pulled back along `Φ₁` and `Φ₂`, at `P` and `(Φ₁⁻¹ q₁, Φ₂⁻¹ q₂)`. -/
theorem signedContinuationCoeff_prodCongrChartedSpaceProd {F₀ : M × N → ℝ}
    {Z₀ : (z : M × N) → TangentSpace 𝓘(ℝ, E × E') z} (hZ₀ : IsAdaptedPseudoGradient F₀ Z₀)
    (𝔬 : MorseOrientation F₀ Z₀) (hF₀ : IsMorse 𝓘(ℝ, E × E') F₀)
    (P : criticalPoints 𝓘(ℝ, E × E') F₀) (q₁ : criticalPoints 𝓘(ℝ, E) f₁)
    (q₂ : criticalPoints 𝓘(ℝ, E') g₁) :
    hZ₀.signedContinuationCoeff (hX₁.prod hY₁) 𝔬
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable) (Φ₁.prodCongrChartedSpaceProd Φ₂) P
        ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
          (q₁, q₂)) =
      hZ₀.signedPairCoeff ((hX₁.mpullback Φ₁).prod (hY₁.mpullback Φ₂)) 𝔬
        ((𝔬₁.pullback (σ := Φ₁) rfl (Φ₁.mfderiv_apply_mpullback (by simp) X₁)).prod
          (𝔬₁'.pullback (σ := Φ₂) rfl (Φ₂.mfderiv_apply_mpullback (by simp) Y₁))
          (hX₁.mpullback Φ₁).mdifferentiable (hY₁.mpullback Φ₂).mdifferentiable) P
        ((criticalPointsCompFstAddCompSndEquiv (f₁ ∘ Φ₁) (g₁ ∘ Φ₂)
          (hX₁.mpullback Φ₁).mdifferentiable (hY₁.mpullback Φ₂).mdifferentiable).symm
          ((criticalPointsEquivOfComp (σ := Φ₁) (f' := f₁) rfl).symm q₁,
            (criticalPointsEquivOfComp (σ := Φ₂) (f' := g₁) rfl).symm q₂)) := by
  -- The pulled-back product field is the product of the pulled-back fields.
  have hZ := Manifold.mpullback_prodCongrChartedSpaceProd_prodVectorField Φ₁ Φ₂ (by simp) X₁ Y₁
  -- The two sides are signed pair coefficients of two expressions of one field at the same pair of
  -- critical points; the explicit `Eq.trans` steps avoid rewriting under the dependent types of
  -- the orientation data.
  refine (signedContinuationCoeff_def _ _ _ _ _ _ _).trans ?_
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E × E') F₀ P = manifoldMorseIndex 𝓘(ℝ, E × E')
      ((f₁ ∘ Φ₁) ∘ Prod.fst + (g₁ ∘ Φ₂) ∘ Prod.snd) ((Φ₁.symm q₁ : M), (Φ₂.symm q₂ : N))
  swap
  · exact (signedPairCoeff_eq_zero_of_morseIndex_ne hpq).trans
      (signedPairCoeff_eq_zero_of_morseIndex_ne hpq).symm
  refine (signedPairCoeff_of_morseIndex_eq hpq).trans <| Eq.trans ?_
    (signedPairCoeff_of_morseIndex_eq hpq).symm
  refine (signedPairCount_congr_field hZ hZ₀ _ ((hX₁.mpullback Φ₁).prod (hY₁.mpullback Φ₂)) _ _ _
    _ _).trans ?_
  set Q := (criticalPointsCompFstAddCompSndEquiv (f₁ ∘ Φ₁) (g₁ ∘ Φ₂)
    (hX₁.mpullback Φ₁).mdifferentiable (hY₁.mpullback Φ₂).mdifferentiable).symm
      ((criticalPointsEquivOfComp (σ := Φ₁) (f' := f₁) rfl).symm q₁,
        (criticalPointsEquivOfComp (σ := Φ₂) (f' := g₁) rfl).symm q₂)
  set 𝔬b := (𝔬₁.pullback (σ := Φ₁) rfl (Φ₁.mfderiv_apply_mpullback (by simp) X₁)).prod
    (𝔬₁'.pullback (σ := Φ₂) rfl (Φ₂.mfderiv_apply_mpullback (by simp) Y₁))
    (hX₁.mpullback Φ₁).mdifferentiable (hY₁.mpullback Φ₂).mdifferentiable
  set 𝔬a := (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable).pullback
    (σ := Φ₁.prodCongrChartedSpaceProd Φ₂) rfl
    ((Φ₁.prodCongrChartedSpaceProd Φ₂).mfderiv_apply_mpullback (by simp)
      (Manifold.prodVectorField X₁ Y₁))
  -- The field is linear in the Morse charts of both orientation data at the target, so the
  -- signed count can be read in either chart.
  have hφa := 𝔬a.coord_mfderiv_chart Q
  simp only [congrFun hZ] at hφa
  refine (signedPairCount_map_negativeChange (𝔬.coord_mfderiv_chart P) (𝔬.coord_mfderiv_chart P)
    hφa (𝔬b.coord_mfderiv_chart Q) hF₀ _ _ hpq).symm.trans ?_
  rw [MorseChart.negativeChange_self, Orientation.map_refl, Equiv.refl_apply]
  congr 1
  exact MorseChart.map_negativeChange_pullback_prod_prodOrientation Φ₁ Φ₂ _ _ _ _

/-- **The continuation coefficients of a product along a product of diffeomorphisms.** For the
product orientation data, the coefficient of `(q₁, q₂)` in the image of `(p₁, p₂)` under the
integral continuation map of the product fields along `Φ₁ × Φ₂` is the product of the coefficients
of `q₁` in the image of `p₁` along `Φ₁` and of `q₂` in the image of `p₂` along `Φ₂`. -/
theorem signedContinuationCoeff_prod (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg₀ : IsMorse 𝓘(ℝ, E') g₀)
    (p₁ : criticalPoints 𝓘(ℝ, E) f₀) (q₁ : criticalPoints 𝓘(ℝ, E) f₁)
    (p₂ : criticalPoints 𝓘(ℝ, E') g₀) (q₂ : criticalPoints 𝓘(ℝ, E') g₁) :
    (hX₀.prod hY₀).signedContinuationCoeff (hX₁.prod hY₁)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable) (Φ₁.prodCongrChartedSpaceProd Φ₂)
        ((criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable hY₀.mdifferentiable).symm
          (p₁, p₂))
        ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
          (q₁, q₂)) =
      hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ₁ p₁ q₁ *
        hY₀.signedContinuationCoeff hY₁ 𝔬₀' 𝔬₁' Φ₂ p₂ q₂ := by
  rw [signedContinuationCoeff_def hX₀, signedContinuationCoeff_def hY₀]
  exact (signedContinuationCoeff_prodCongrChartedSpaceProd hX₁ hY₁ 𝔬₁ 𝔬₁' Φ₁ Φ₂ (hX₀.prod hY₀) _
    (hf₀.comp_fst_add_comp_snd_chartedSpaceProd hg₀) _ q₁ q₂).trans
    (signedPairCoeff_prod hX₀ (hX₁.mpullback Φ₁) hY₀ (hY₁.mpullback Φ₂) hf₀ hg₀ 𝔬₀ _ 𝔬₀' _ p₁ _
      p₂ _)

/-! ### Continuation maps along a product of diffeomorphisms -/

variable (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg₀ : IsMorse 𝓘(ℝ, E') g₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (hg₁ : IsMorse 𝓘(ℝ, E') g₁) (R : Type*) [CommRing R]

include hf₀ hg₀ in
/-- **The integral continuation map of a product along a product of diffeomorphisms is the tensor
product of the integral continuation maps.** For the product orientation data and any commutative
ring `R`, under the identifications of the Morse chains of the separated sums with the tensor
products of the chains of the summands, the integral continuation map of the product fields along
`Φ₁ × Φ₂` is `C₁ ⊗ C₂`, the tensor product of the integral continuation maps of `(X₀, X₁)` along
`Φ₁` and of `(Y₀, Y₁)` along `Φ₂`. -/
theorem morseChainProdEquiv_comp_signedContinuationMap :
    (morseChainProdEquiv f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable).toLinearMap ∘ₗ
        (hX₀.prod hY₀).signedContinuationMap (hX₁.prod hY₁)
          (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
          (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable) (Φ₁.prodCongrChartedSpaceProd Φ₂)
          (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁) R =
      TensorProduct.map (hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ₁ hf₁ R)
          (hY₀.signedContinuationMap hY₁ 𝔬₀' 𝔬₁' Φ₂ hg₁ R) ∘ₗ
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
  rw [one_mul, signedContinuationCoeff_prod hX₀ hX₁ hY₀ hY₁ 𝔬₀ 𝔬₁ 𝔬₀' 𝔬₁' Φ₁ Φ₂ hf₀ hg₀]
  simp [morseChainProdEquiv_def, finsuppTensorFinsupp'_symm_single_eq_tmul_single_one,
    finsuppTensorFinsupp'_apply_apply]

include hf₀ hg₀ in
/-- **The integral continuation map of a product on a cross product of chains.** For the product
orientation data and any commutative ring `R`, the integral continuation map of the product fields
along `Φ₁ × Φ₂` sends the chain corresponding to `c ⊗ d` to the chain corresponding to
`C₁ c ⊗ C₂ d`. -/
theorem signedContinuationMap_morseChainProdEquiv_symm_tmul (c : criticalPoints 𝓘(ℝ, E) f₀ →₀ R)
    (d : criticalPoints 𝓘(ℝ, E') g₀ →₀ R) :
    (hX₀.prod hY₀).signedContinuationMap (hX₁.prod hY₁)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable) (Φ₁.prodCongrChartedSpaceProd Φ₂)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁) R
        ((morseChainProdEquiv f₀ g₀ R hX₀.mdifferentiable hY₀.mdifferentiable).symm (c ⊗ₜ d)) =
      (morseChainProdEquiv f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable).symm
        (hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ₁ hf₁ R c ⊗ₜ
          hY₀.signedContinuationMap hY₁ 𝔬₀' 𝔬₁' Φ₂ hg₁ R d) := by
  rw [LinearEquiv.eq_symm_apply]
  simpa using LinearMap.congr_fun
    (morseChainProdEquiv_comp_signedContinuationMap hX₀ hX₁ hY₀ hY₁ 𝔬₀ 𝔬₁ 𝔬₀' 𝔬₁' Φ₁ Φ₂ hf₀ hg₀
      hf₁ hg₁ R)
    ((morseChainProdEquiv f₀ g₀ R hX₀.mdifferentiable hY₀.mdifferentiable).symm (c ⊗ₜ d))

/-! ### A factor with a single pseudo-gradient -/

section Self

variable {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX : IsAdaptedPseudoGradient f X}
  {hY : IsAdaptedPseudoGradient g Y} (R : Type*) [CommRing R]

/-- **A first factor with a single Morse–Smale pseudo-gradient, along the identity, contributes the
identity.** For a Morse–Smale pseudo-gradient `X` with orientation data `𝔬`, the integral
continuation map of the product fields `(X, Y₀)` and `(X, Y₁)` along `id × Φ₂`, for the product
orientation data, is `1 ⊗ C` under the identifications of the Morse chains with tensor products,
where `C` is the integral continuation map of `(Y₀, Y₁)` along `Φ₂`. -/
theorem IsMorseSmale.morseChainProdEquiv_comp_signedContinuationMap_prod_self_left
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (hg₀ : IsMorse 𝓘(ℝ, E') g₀)
    (hg₁ : IsMorse 𝓘(ℝ, E') g₁) (𝔬 : MorseOrientation f X) (𝔬₀' : MorseOrientation g₀ Y₀)
    (𝔬₁' : MorseOrientation g₁ Y₁) :
    (morseChainProdEquiv f g₁ R hX.mdifferentiable hY₁.mdifferentiable).toLinearMap ∘ₗ
        (hX.prod hY₀).signedContinuationMap (hX.prod hY₁)
          (𝔬.prod 𝔬₀' hX.mdifferentiable hY₀.mdifferentiable)
          (𝔬.prod 𝔬₁' hX.mdifferentiable hY₁.mdifferentiable)
          ((Diffeomorph.refl 𝓘(ℝ, E) M ∞).prodCongrChartedSpaceProd Φ₂)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg₁) R =
      (hY₀.signedContinuationMap hY₁ 𝔬₀' 𝔬₁' Φ₂ hg₁ R).lTensor _ ∘ₗ
        (morseChainProdEquiv f g₀ R hX.mdifferentiable hY₀.mdifferentiable).toLinearMap := by
  rw [morseChainProdEquiv_comp_signedContinuationMap hX hX hY₀ hY₁ 𝔬 𝔬 𝔬₀' 𝔬₁' _ Φ₂ hf hg₀ hf hg₁,
    signedContinuationMap_refl, h.signedPairMap_self hf, LinearMap.lTensor_def]

/-- **A second factor with a single Morse–Smale pseudo-gradient, along the identity, contributes
the identity.** For a Morse–Smale pseudo-gradient `Y` with orientation data `𝔬'`, the integral
continuation map of the product fields `(X₀, Y)` and `(X₁, Y)` along `Φ₁ × id`, for the product
orientation data, is `C ⊗ 1` under the identifications of the Morse chains with tensor products,
where `C` is the integral continuation map of `(X₀, X₁)` along `Φ₁`. -/
theorem IsMorseSmale.morseChainProdEquiv_comp_signedContinuationMap_prod_self_right
    (h : hY.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hg : IsMorse 𝓘(ℝ, E') g) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
    (𝔬' : MorseOrientation g Y) :
    (morseChainProdEquiv f₁ g R hX₁.mdifferentiable hY.mdifferentiable).toLinearMap ∘ₗ
        (hX₀.prod hY).signedContinuationMap (hX₁.prod hY)
          (𝔬₀.prod 𝔬' hX₀.mdifferentiable hY.mdifferentiable)
          (𝔬₁.prod 𝔬' hX₁.mdifferentiable hY.mdifferentiable)
          (Φ₁.prodCongrChartedSpaceProd (Diffeomorph.refl 𝓘(ℝ, E') N ∞))
          (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg) R =
      (hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ₁ hf₁ R).rTensor _ ∘ₗ
        (morseChainProdEquiv f₀ g R hX₀.mdifferentiable hY.mdifferentiable).toLinearMap := by
  rw [morseChainProdEquiv_comp_signedContinuationMap hX₀ hX₁ hY hY 𝔬₀ 𝔬₁ 𝔬' 𝔬' Φ₁ _ hf₀ hg hf₁ hg,
    signedContinuationMap_refl, h.signedPairMap_self hg, LinearMap.rTensor_def]

end Self

end IsAdaptedPseudoGradient

end TauCeti
