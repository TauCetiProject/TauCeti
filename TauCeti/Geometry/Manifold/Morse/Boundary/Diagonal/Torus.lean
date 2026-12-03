/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Circle
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Circle
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Prod
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.OneDimensional

/-!
# The integral Morse cup product of the two-torus

On the two-torus `T = S¹ × S¹`, with `S¹ = ℝ ⧸ 2πℤ`, this file evaluates the integral Morse cup
product of the cochains of degree one pulled back from the factors on the cross product `[T]` of
the fundamental chains of the factors. With `a` pulled back from the first factor and `b` from the
second,

`(a ∪ b)[T] = 1`, `(b ∪ a)[T] = -1`, `a ∪ a = 0`, `b ∪ b = 0`.

These are identities of cochains, the first two evaluated on the chain `[T]`. They match the
relations of the integral exterior algebra on two generators of degree one.

The integral Morse cup product of these Morse data descends to Morse cohomology: the Morse
diagonal is a chain map for the Koszul differential
(`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_torus`), as the
product of the chain maps of the two circle factors
(`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Circle`), and the integral Morse boundaries of
the torus square to zero
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signedMorseBoundary_prod_addCircle`).
These are the hypotheses of the cup product on cohomology
`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct`. Computing the classes of the
cochains above in that cohomology ring and identifying `[T]` with a fundamental class of `T` are not
done here.

**The Morse data.** The integral Morse cup product counts Y-shaped flow lines for three Morse
functions, one at the root and one at each leaf. On each factor we use the functions
`f = cos 2θ` and `f' = cos (2θ - π / 2)` (`TauCeti.circleCosTwo 1 0` and
`TauCeti.circleCosTwo 1 (π / 4)`), whose critical points are disjoint
(`TauCeti.notMem_criticalPoints_circleCosTwo_of_eq_add_pi_div_four`), with arbitrary adapted
pseudo-gradients `X` and `X'` and orientation data `𝔬` and `𝔬'`. On `T` the root is the separated
sum `f ⊞ f`, the first leaf `f ⊞ f'` and the second leaf `f' ⊞ f`, with the product
pseudo-gradients and orientation data. The two leaves differ on each factor, which makes all the
Y-slices with a leaf of positive index on that factor empty
(`TauCeti.IsAdaptedPseudoGradient.morseYSlice_eq_empty_of_finrank_eq_one`), as the unit laws of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Unit` require, and makes `X` and `X'` a
Morse–Smale pair (`TauCeti.IsAdaptedPseudoGradient.isMorseSmalePair_circleCosTwo`).

**The cochains.** We take cochains `α` of degree one on a circle function with the value `1` on its
fundamental chain, for instance the dual of a maximum weighted by its fundamental sign
(`TauCeti.IsAdaptedPseudoGradient.fundamentalSign_mul_self`). The cochain `a` is `α × ε` on each
leaf, for such a cochain `α` of the first factor of the leaf and the augmentation `ε` of the
second, and `b` is `ε × β`. By the product formulas of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Prod`, which evaluate such cup products on
`[T]` through the unit laws on each factor, the two cup products take the values `1` and
`(-1) ^ (1 * 1) = -1` on `[T]`, and the squares vanish because the cup product of two cochains of
degree one of a circle vanishes for degree reasons.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_snd`: `(a ∪ b)[T] = 1`.
* `signedMorseCupProduct_morseCrossProduct_circleCosTwo_snd_fst`: `(b ∪ a)[T] = -1`.
* `signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_fst`: `a ∪ a = 0`.
* `signedMorseCupProduct_morseCrossProduct_circleCosTwo_snd_snd`: `b ∪ b = 0`.
* `signedMorseBoundary_comp_signedMorseBoundary_prod_addCircle`: `∂² = 0` on the torus.
* `signedMorseDiagonalMap_comp_signedMorseBoundary_torus`: the Leibniz rule for the integral Morse
  diagonal of the torus.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 (the cup product from Y-flow lines of three Morse functions).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (the Morse complex of a product).
-/

public section

open Module
open scoped Manifold ContDiff Real TensorProduct

namespace TauCeti

local instance morseDiagonalTorusTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsAdaptedPseudoGradient

variable {X X' : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX : IsAdaptedPseudoGradient (circleCosTwo 1 0) X)
  (hX' : IsAdaptedPseudoGradient (circleCosTwo 1 (π / 4)) X')

/-! ### The cup products -/

variable {𝔬 : MorseOrientation (circleCosTwo 1 0) X}
  {𝔬' : MorseOrientation (circleCosTwo 1 (π / 4)) X'}
  (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) {R : Type*} [CommRing R]

/-- **`(a ∪ b)[T] = 1` on the two-torus.** Let `α` and `β` be cochains of `cos 2θ` taking the value
`1` on its fundamental chain, for an orientation `oS` of the circle. Then the cup product of
`a = α × ε` and `b = ε × β`, for the root `f ⊞ f` and the leaves `f ⊞ f'` and `f' ⊞ f`, takes the
value `1` on the cross product `[T]` of the fundamental chains of the factors. -/
theorem signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_snd
    (α β : (criticalPoints 𝓘(ℝ) (circleCosTwo 1 0) →₀ R) →ₗ[R] R)
    (hα : α (hX.signedMorseFundamentalChain 𝔬
      oS (isMorse_circleCosTwo one_ne_zero 0) R) = 1)
    (hβ : β (hX.signedMorseFundamentalChain 𝔬
      oS (isMorse_circleCosTwo one_ne_zero 0) R) = 1) :
    (hX.prod hX).signedMorseCupProduct (hX.prod hX') (hX'.prod hX)
        (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
        ((isMorse_circleCosTwo one_ne_zero 0).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero (π / 4)))
        ((isMorse_circleCosTwo one_ne_zero (π / 4)).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero 0)) R
        (morseCrossProduct _ _ R hX.mdifferentiable hX'.mdifferentiable α
          (𝔬'.signedMorseAugmentation R))
        (morseCrossProduct _ _ R hX'.mdifferentiable hX.mdifferentiable
          (𝔬'.signedMorseAugmentation R) β)
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hX.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬
              oS (isMorse_circleCosTwo one_ne_zero 0) R ⊗ₜ
            hX.signedMorseFundamentalChain 𝔬
              oS (isMorse_circleCosTwo one_ne_zero 0) R)) = 1 := by
  have hf := isMorse_circleCosTwo one_ne_zero 0
  have hf' := isMorse_circleCosTwo one_ne_zero (π / 4)
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hdisj := @notMem_criticalPoints_circleCosTwo_of_eq_add_pi_div_four 1 1 0 (π / 4)
    one_ne_zero one_ne_zero (zero_add _).symm
  -- The Y-slices with root and one leaf along `X` are empty at the critical points of positive
  -- index of the leaf along `X'`.
  have hempty (p q : criticalPoints 𝓘(ℝ) (circleCosTwo 1 0))
      (hpq : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) p =
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) q)
      (c : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)))
      (hc : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) c ≠ 0) :
      hX.morseYSlice hX hX' p q c = ∅ :=
    hX.morseYSlice_eq_empty_of_finrank_eq_one hX hX' (finrank_self ℝ) hf p.property q.property
      c.property hpq hc (fun _ ↦ c.property.ne_of_notMem (hdisj p.property))
      fun _ ↦ c.property.ne_of_notMem (hdisj q.property)
  rw [signedMorseCupProduct_signedMorseAugmentation_fst_snd_signedMorseFundamentalChain
      (hX₀ := hX) (hX₁ := hX) (hX₂ := hX') (hY₀ := hX) (hY₁ := hX') (hY₂ := hX)
      hf hf hf' hf hf' hf _ _ ((isMorseSmalePair_self_iff hX).2 hXs) hXs hXs hempty
      ((isMorseSmalePair_self_iff hX).2 hXs) hXs hXs
      (fun p r hpr c hc ↦ (morseYSlice_comm hX hX hX' p r c).trans (hempty p r hpr c hc))
      α β, hα, hβ, mul_one]

/-- **`(b ∪ a)[T] = -1` on the two-torus.** Let `α'` and `β'` be cochains of degree one of
`cos (2θ - π / 2)` taking the value `1` on its fundamental chain, for an orientation `oS` of the
circle. Then the cup product of `b = ε × β'` and `a = α' × ε`, for the Morse data of
`signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_snd`, takes the value `-1` on the cross
product `[T]` of the fundamental chains of the factors: exchanging the two cochains of degree one
costs the sign `(-1) ^ (1 * 1)`. -/
theorem signedMorseCupProduct_morseCrossProduct_circleCosTwo_snd_fst
    (α' β' : (criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)) →₀ R) →ₗ[R] R)
    (hα' : ∀ r : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) r ≠ 1 → α' (Finsupp.single r 1) = 0)
    (hβ' : ∀ q : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) q ≠ 1 → β' (Finsupp.single q 1) = 0)
    (hα'1 : α' (hX'.signedMorseFundamentalChain 𝔬' oS
      (isMorse_circleCosTwo one_ne_zero (π / 4)) R) = 1)
    (hβ'1 : β' (hX'.signedMorseFundamentalChain 𝔬' oS
      (isMorse_circleCosTwo one_ne_zero (π / 4)) R) = 1) :
    (hX.prod hX).signedMorseCupProduct (hX.prod hX') (hX'.prod hX)
        (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
        ((isMorse_circleCosTwo one_ne_zero 0).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero (π / 4)))
        ((isMorse_circleCosTwo one_ne_zero (π / 4)).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero 0)) R
        (morseCrossProduct _ _ R hX.mdifferentiable hX'.mdifferentiable
          (𝔬.signedMorseAugmentation R) β')
        (morseCrossProduct _ _ R hX'.mdifferentiable hX.mdifferentiable α'
          (𝔬.signedMorseAugmentation R))
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hX.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬 oS
              (isMorse_circleCosTwo one_ne_zero 0) R ⊗ₜ
            hX.signedMorseFundamentalChain 𝔬 oS
              (isMorse_circleCosTwo one_ne_zero 0) R)) = -1 := by
  have hf := isMorse_circleCosTwo one_ne_zero 0
  have hf' := isMorse_circleCosTwo one_ne_zero (π / 4)
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hX's := hX'.isMorseSmale_of_finrank_eq_one hf' (finrank_self ℝ)
  have hdisj := @notMem_criticalPoints_circleCosTwo_of_eq_add_pi_div_four 1 1 0 (π / 4)
    one_ne_zero one_ne_zero (zero_add _).symm
  have hXX' := isMorseSmalePair_circleCosTwo one_ne_zero one_ne_zero (zero_add _).symm hX hX'
  -- The Y-slices with root and one leaf along `X` are empty at the critical points of positive
  -- index of that leaf.
  have hempty (p : criticalPoints 𝓘(ℝ) (circleCosTwo 1 0))
      (r : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)))
      (hpr : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) p =
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) r)
      (c : criticalPoints 𝓘(ℝ) (circleCosTwo 1 0))
      (hc : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) c ≠ 0) :
      hX.morseYSlice hX' hX p r c = ∅ :=
    hX.morseYSlice_eq_empty_of_finrank_eq_one hX' hX (finrank_self ℝ) hf p.property r.property
      c.property hpr hc (fun hp0 h ↦ hc (h ▸ hp0))
      fun _ ↦ (r.property.ne_of_notMem (hdisj c.property)).symm
  rw [signedMorseCupProduct_signedMorseAugmentation_snd_fst_signedMorseFundamentalChain
      (hX₀ := hX) (hX₁ := hX) (hX₂ := hX') (hY₀ := hX) (hY₁ := hX') (hY₂ := hX)
      hf hf hf' hf hf' hf _ _ hXX' hXs hX's
      (fun p r hpr c hc ↦ (morseYSlice_comm hX hX' hX p r c).trans (hempty p r hpr c hc))
      hXX' hXs hX's hempty
      β' α' hβ' hα', hα'1, hβ'1]
  norm_num

/-- **`a ∪ a = 0` on the two-torus.** For cochains `α` of `cos 2θ` and `α'` of `cos (2θ - π / 2)`
of degree one, the cup product of `α × ε` and `α' × ε`, for the Morse data of
`signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_snd`, vanishes: its first factor is a cup
product of degree two on the circle. -/
theorem signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_fst
    (α : (criticalPoints 𝓘(ℝ) (circleCosTwo 1 0) →₀ R) →ₗ[R] R)
    (α' : (criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)) →₀ R) →ₗ[R] R)
    (hα : ∀ q : criticalPoints 𝓘(ℝ) (circleCosTwo 1 0),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) q ≠ 1 → α (Finsupp.single q 1) = 0)
    (hα' : ∀ r : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) r ≠ 1 → α' (Finsupp.single r 1) = 0) :
    (hX.prod hX).signedMorseCupProduct (hX.prod hX') (hX'.prod hX)
        (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
        ((isMorse_circleCosTwo one_ne_zero 0).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero (π / 4)))
        ((isMorse_circleCosTwo one_ne_zero (π / 4)).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero 0)) R
        (morseCrossProduct _ _ R hX.mdifferentiable hX'.mdifferentiable α
          (𝔬'.signedMorseAugmentation R))
        (morseCrossProduct _ _ R hX'.mdifferentiable hX.mdifferentiable α'
          (𝔬.signedMorseAugmentation R)) = 0 := by
  have hf := isMorse_circleCosTwo one_ne_zero 0
  have hf' := isMorse_circleCosTwo one_ne_zero (π / 4)
  exact signedMorseCupProduct_morseCrossProduct_eq_zero_of_finrank_left_lt_add
    (hX₀ := hX) (hX₁ := hX) (hX₂ := hX') (hY₀ := hX) (hY₁ := hX') (hY₂ := hX)
    hf hf hf' hf hf' hf (l := 0) _ _ _ _ hα
    (fun q hq ↦ by simp [𝔬'.augmentationSign_of_morseIndex_ne_zero hq]) hα' (by simp)

/-- **`b ∪ b = 0` on the two-torus.** For cochains `β'` of `cos (2θ - π / 2)` and `β` of `cos 2θ`
of degree one, the cup product of `ε × β'` and `ε × β`, for the Morse data of
`signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_snd`, vanishes: its second factor is a
cup product of degree two on the circle. -/
theorem signedMorseCupProduct_morseCrossProduct_circleCosTwo_snd_snd
    (β' : (criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)) →₀ R) →ₗ[R] R)
    (β : (criticalPoints 𝓘(ℝ) (circleCosTwo 1 0) →₀ R) →ₗ[R] R)
    (hβ' : ∀ q : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) q ≠ 1 → β' (Finsupp.single q 1) = 0)
    (hβ : ∀ r : criticalPoints 𝓘(ℝ) (circleCosTwo 1 0),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) r ≠ 1 → β (Finsupp.single r 1) = 0) :
    (hX.prod hX).signedMorseCupProduct (hX.prod hX') (hX'.prod hX)
        (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
        ((isMorse_circleCosTwo one_ne_zero 0).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero (π / 4)))
        ((isMorse_circleCosTwo one_ne_zero (π / 4)).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero 0)) R
        (morseCrossProduct _ _ R hX.mdifferentiable hX'.mdifferentiable
          (𝔬.signedMorseAugmentation R) β')
        (morseCrossProduct _ _ R hX'.mdifferentiable hX.mdifferentiable
          (𝔬'.signedMorseAugmentation R) β) = 0 := by
  have hf := isMorse_circleCosTwo one_ne_zero 0
  have hf' := isMorse_circleCosTwo one_ne_zero (π / 4)
  exact signedMorseCupProduct_morseCrossProduct_eq_zero_of_finrank_right_lt_add
    (hX₀ := hX) (hX₁ := hX) (hX₂ := hX') (hY₀ := hX) (hY₁ := hX') (hY₂ := hX)
    hf hf hf' hf hf' hf (k := 0) _ _ _ _ hβ'
    (fun r hr ↦ by simp [𝔬'.augmentationSign_of_morseIndex_ne_zero hr]) hβ (by simp)

/-! ### The Leibniz rule and the cup product on Morse cohomology -/

variable (R) in
/-- **`∂² = 0` on the two-torus.** For Morse functions `f` and `g` on the circle, every pair of
adapted pseudo-gradients and all orientation data, the integral Morse boundary of the separated sum
`f ⊞ g` on `T = S¹ × S¹`, with the product pseudo-gradient and orientation data, squares to zero
with coefficients in every commutative ring. -/
theorem signedMorseBoundary_comp_signedMorseBoundary_prod_addCircle
    {f g : AddCircle (2 * π) → ℝ} {Y Z : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
    (hY : IsAdaptedPseudoGradient f Y) (hZ : IsAdaptedPseudoGradient g Z) (hf : IsMorse 𝓘(ℝ) f)
    (hg : IsMorse 𝓘(ℝ) g) (𝔬Y : MorseOrientation f Y) (𝔬Z : MorseOrientation g Z) :
    (hY.prod hZ).signedMorseBoundary (𝔬Y.prod 𝔬Z hY.mdifferentiable hZ.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R ∘ₗ
      (hY.prod hZ).signedMorseBoundary (𝔬Y.prod 𝔬Z hY.mdifferentiable hZ.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R = 0 :=
  IsMorseSmale.signedMorseBoundary_comp_signedMorseBoundary_prod (hf := hf) (hg := hg) (𝔬 := 𝔬Y)
    (𝔬' := 𝔬Z) (hY.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ))
    (hZ.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)) R
    (signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one (finrank_self ℝ).le)
    (signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one (finrank_self ℝ).le)

variable (𝔬 𝔬' R) in
/-- **The Leibniz rule for the integral Morse cup product of the two-torus.** For the root
`f ⊞ f`, the first leaf `f ⊞ f'` and the second leaf `f' ⊞ f` on `T = S¹ × S¹`, with
`f = cos 2θ` and `f' = cos (2θ - π / 2)`, arbitrary adapted pseudo-gradients `X` and `X'` and
arbitrary orientation data `𝔬` and `𝔬'`, with the product pseudo-gradients and orientation data,
the integral Morse diagonal `Δ` is a chain map for the Koszul differential,
`Δ ∘ ∂₀ = (∂₁ ⊗ 1 + ε₁ ⊗ ∂₂) ∘ Δ`, with coefficients in every commutative ring `R`. With
`signedMorseBoundary_comp_signedMorseBoundary_prod_addCircle`, this supplies the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct`, so the integral Morse cup product
of these data descends to an `R`-bilinear product on the Morse cohomology of the torus. -/
theorem signedMorseDiagonalMap_comp_signedMorseBoundary_torus :
    (hX.prod hX).signedMorseDiagonalMap (hX.prod hX') (hX'.prod hX)
        (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
        ((isMorse_circleCosTwo one_ne_zero 0).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero (π / 4)))
        ((isMorse_circleCosTwo one_ne_zero (π / 4)).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero 0)) R ∘ₗ
        (hX.prod hX).signedMorseBoundary (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
          ((isMorse_circleCosTwo one_ne_zero 0).comp_fst_add_comp_snd_chartedSpaceProd
            (isMorse_circleCosTwo one_ne_zero 0)) R =
      (((hX.prod hX').signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
            ((isMorse_circleCosTwo one_ne_zero 0).comp_fst_add_comp_snd_chartedSpaceProd
              (isMorse_circleCosTwo one_ne_zero (π / 4))) R).rTensor
            (criticalPoints 𝓘(ℝ, ℝ × ℝ)
              (circleCosTwo 1 (π / 4) ∘ Prod.fst + circleCosTwo 1 0 ∘ Prod.snd) →₀ R) +
          TensorProduct.map
            (Finsupp.signEquiv (A := R) R
              fun q : criticalPoints 𝓘(ℝ, ℝ × ℝ)
                  (circleCosTwo 1 0 ∘ Prod.fst + circleCosTwo 1 (π / 4) ∘ Prod.snd) ↦
                (-1) ^ manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ)
                  (circleCosTwo 1 0 ∘ Prod.fst + circleCosTwo 1 (π / 4) ∘ Prod.snd)
                  (q : AddCircle (2 * π) × AddCircle (2 * π))).toLinearMap
            ((hX'.prod hX).signedMorseBoundary (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
              ((isMorse_circleCosTwo one_ne_zero (π / 4)).comp_fst_add_comp_snd_chartedSpaceProd
                (isMorse_circleCosTwo one_ne_zero 0)) R)) ∘ₗ
        (hX.prod hX).signedMorseDiagonalMap (hX.prod hX') (hX'.prod hX)
          (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
          (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
          (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
          ((isMorse_circleCosTwo one_ne_zero 0).comp_fst_add_comp_snd_chartedSpaceProd
            (isMorse_circleCosTwo one_ne_zero (π / 4)))
          ((isMorse_circleCosTwo one_ne_zero (π / 4)).comp_fst_add_comp_snd_chartedSpaceProd
            (isMorse_circleCosTwo one_ne_zero 0)) R := by
  have hf := isMorse_circleCosTwo one_ne_zero 0
  have hf' := isMorse_circleCosTwo one_ne_zero (π / 4)
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hX's := hX'.isMorseSmale_of_finrank_eq_one hf' (finrank_self ℝ)
  have hr : π / 4 = 0 + π / 4 := (zero_add _).symm
  -- The first factor is the triple `(f; f, f')` and the second the triple `(f; f', f)`.
  exact signedMorseDiagonalMap_comp_signedMorseBoundary_prod hf hf hf' hf hf' hf hXs hXs hX's
    hXs hX's hXs R
    (signedMorseDiagonalMap_comp_signedMorseBoundary_circleCosTwo one_pos one_pos hr hX hX' 𝔬 𝔬'
      hf hf' R)
    (signedMorseDiagonalMap_comp_signedMorseBoundary_circleCosTwo_swap one_pos one_pos hr hX hX'
      𝔬 𝔬' hf hf' R)

end IsAdaptedPseudoGradient

end TauCeti
