/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Cochain
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Cohomology

/-!
# Naturality of the integral Morse cup product under continuation

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with
pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them and orientation data `𝔬₀`, `𝔬₁` and `𝔬₂`, and
let `g₀`, `g₁` and `g₂` be a second triple, with pseudo-gradients `Y₀`, `Y₁` and `Y₂` and
orientation data `𝔬₀'`, `𝔬₁'` and `𝔬₂'`. Each triple has an integral Morse cup product on
cohomology with coefficients in a commutative ring `R`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct`), which counts Y-shaped flow
lines with signs. Diffeomorphisms `Ψ₀`, `Ψ₁` and `Ψ₂` of `M`, for instance the transition
diffeomorphisms of continuations `fᵢ ⇝ gᵢ`, give integral continuation maps
`Φᵢ = TauCeti.IsAdaptedPseudoGradient.signedContinuationMap` from the Morse chains of `fᵢ` to those
of `gᵢ`, and, when these commute with the integral Morse boundaries, continuation maps
`Φᵢ^* : H^*(gᵢ, Yᵢ; R) → H^*(fᵢ, Xᵢ; R)` on Morse cohomology, induced by the integral continuation
cochain maps `TauCeti.IsAdaptedPseudoGradient.signedContinuationCochainMap`. This file shows that
the cup product is natural under these maps,

`Φ₀^* (α ∪' β) = Φ₁^* α ∪ Φ₂^* β`,

as soon as it is natural on cocycles up to coboundaries.

* **From cocycles to cohomology.** Work with the `R`-linear forms on all Morse chains with
  coefficients in `R`, on which the cup products
  `TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct` act. Suppose that for all linear forms
  `a` and `b` on the Morse chains of `g₁` and `g₂` vanishing on boundaries, the difference
  `(a ∪' b) ∘ Φ₀ - (a ∘ Φ₁) ∪ (b ∘ Φ₂)` is of the form `φ ∘ ∂₀`, for the integral Morse boundary
  `∂₀` of `f₀`. Then the cup product is natural on cohomology
  (`TauCeti.IsAdaptedPseudoGradient.homologyMap_signedMorseCohomologyCupProduct_of_exists`).
  The graded cup product of cochains is the restriction of the cup product of their extensions by
  zero (`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainCupProduct_apply`), and extension and
  restriction intertwine the continuation cochain maps with composition with the continuation maps
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainExtension_comp_signedContinuationMapAt`,
  `TauCeti.IsAdaptedPseudoGradient.signedMorseCochainRestriction_comp_signedContinuationMapAt`).
  So on graded cocycles the two sides differ by the restriction of `φ ∘ ∂₀` to degree `n`, the
  coboundary of the restriction of `φ` to degree `n - 1`, and
  `TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂_of_sub_mem_range` applies.
* **From a continuation homotopy.** The coboundaries come from a **continuation homotopy** of the
  cup product: an `R`-bilinear map `K` from pairs of linear forms on the Morse chains of `g₁` and
  `g₂` to linear forms on those of `f₀` (for the geometric homotopy, lowering the total degree by
  one), with

  `(a ∪' b) ∘ Φ₀ - (a ∘ Φ₁) ∪ (b ∘ Φ₂) = K(a, b) ∘ ∂₀ + K(a ∘ ∂₁', b) + K(a ∘ σ₁', b ∘ ∂₂')`

  for all linear forms `a` and `b`, where `∂₁'` and `∂₂'` are the integral Morse boundaries of
  `g₁` and `g₂` and `σ₁'` multiplies a critical point `q` of `g₁` by `(-1) ^ ind q`. These are the
  signs of the Koszul differential `∂₁' ⊗ 1 + σ₁' ⊗ ∂₂'` of the tensor product, for which the
  integral Morse diagonal is a chain map in the Leibniz rule
  (`signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq`, in the
  namespace `TauCeti.IsAdaptedPseudoGradient`): the formula is the dual of a chain homotopy
  `Δ' ∘ Φ₀ ≃ (Φ₁ ⊗ Φ₂) ∘ Δ` between the two chain maps from the Morse chains of `f₀` to the tensor
  product of those of `g₁` and `g₂`. On forms vanishing on boundaries it reduces to the hypothesis
  above with `φ = K(a, b)`, so the cup product is natural on cohomology
  (`TauCeti.IsAdaptedPseudoGradient.homologyMap_signedMorseCohomologyCupProduct_of_homotopy`).

The geometric homotopy counts, with signs, the Y-flow lines along which the continuations slide
from the root to the leaves; its mod-two form is `TauCeti.morseCupContinuationHomotopy`, whose
homotopy formula holds when the ends of its one-dimensional moduli spaces come in pairs
(`TauCeti.morseCupProduct_comp_morseContinuationMap_add_eq_iff`). Orienting these moduli spaces,
and proving that their oriented ends cancel, needs their compactness and gluing and is not done
here: the homotopy formula is a hypothesis.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `homologyMap_signedMorseCohomologyCupProduct_of_exists`: the integral Morse cup product is
  natural under continuation on cohomology when it is natural on forms vanishing on boundaries up
  to forms composed with the Morse boundary.
* `homologyMap_signedMorseCohomologyCupProduct_of_homotopy`: it is natural on cohomology when a
  continuation homotopy of the cup product exists.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (Morse cohomology) and §4.1–4.2 (continuation maps and their
  chain homotopies).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (the cup product from Y-flow lines,
  and its independence of the Morse data on cohomology).
-/

public section

universe u v

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ g₀ g₁ g₂ : M → ℝ} {X₀ X₁ X₂ Y₀ Y₁ Y₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hY₀ : IsAdaptedPseudoGradient g₀ Y₀}
  {hY₁ : IsAdaptedPseudoGradient g₁ Y₁} {hY₂ : IsAdaptedPseudoGradient g₂ Y₂}
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {𝔬₀' : MorseOrientation g₀ Y₀} {𝔬₁' : MorseOrientation g₁ Y₁} {𝔬₂' : MorseOrientation g₂ Y₂}
  {hf₀ : IsMorse 𝓘(ℝ, E) f₀} {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {hf₂ : IsMorse 𝓘(ℝ, E) f₂}
  {hg₀ : IsMorse 𝓘(ℝ, E) g₀} {hg₁ : IsMorse 𝓘(ℝ, E) g₁} {hg₂ : IsMorse 𝓘(ℝ, E) g₂}
  {Ψ₀ Ψ₁ Ψ₂ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {R : Type v} [CommRing R]
  (hΔ : hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
      hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
    ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
      hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
  (hΔ' : hY₀.signedMorseDiagonalMap hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R ∘ₗ
      hY₀.signedMorseBoundary 𝔬₀' hg₀ R =
    ((hY₁.signedMorseBoundary 𝔬₁' hg₁ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) g₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) g₁ q).toLinearMap
          (hY₂.signedMorseBoundary 𝔬₂' hg₂ R)) ∘ₗ
      hY₀.signedMorseDiagonalMap hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R)
  (hsq₀ : hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ = 0)
  (hsq₁ : hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ = 0)
  (hsq₂ : hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ = 0)
  (hsq₀' : hY₀.signedMorseBoundary 𝔬₀' hg₀ ℤ ∘ₗ hY₀.signedMorseBoundary 𝔬₀' hg₀ ℤ = 0)
  (hsq₁' : hY₁.signedMorseBoundary 𝔬₁' hg₁ ℤ ∘ₗ hY₁.signedMorseBoundary 𝔬₁' hg₁ ℤ = 0)
  (hsq₂' : hY₂.signedMorseBoundary 𝔬₂' hg₂ ℤ ∘ₗ hY₂.signedMorseBoundary 𝔬₂' hg₂ ℤ = 0)
  (hcomm₀ : hY₀.signedMorseBoundary 𝔬₀' hg₀ ℤ ∘ₗ hX₀.signedContinuationMap hY₀ 𝔬₀ 𝔬₀' Ψ₀ hg₀ ℤ =
    hX₀.signedContinuationMap hY₀ 𝔬₀ 𝔬₀' Ψ₀ hg₀ ℤ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ)
  (hcomm₁ : hY₁.signedMorseBoundary 𝔬₁' hg₁ ℤ ∘ₗ hX₁.signedContinuationMap hY₁ 𝔬₁ 𝔬₁' Ψ₁ hg₁ ℤ =
    hX₁.signedContinuationMap hY₁ 𝔬₁ 𝔬₁' Ψ₁ hg₁ ℤ ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ)
  (hcomm₂ : hY₂.signedMorseBoundary 𝔬₂' hg₂ ℤ ∘ₗ hX₂.signedContinuationMap hY₂ 𝔬₂ 𝔬₂' Ψ₂ hg₂ ℤ =
    hX₂.signedContinuationMap hY₂ 𝔬₂ 𝔬₂' Ψ₂ hg₂ ℤ ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ)

/-- **The naturality defect of the cup product of cochains.** For integral cochains `a` of `g₁` of
degree `i` and `b` of `g₂` of degree `j`, with `i + j = n`, the continuation cochain maps satisfy
`Φ₀^* (a ∪' b) = Φ₁^* a ∪ Φ₂^* b + δ`, where the defect `δ` is the restriction to degree `n` of
the difference `(a ∪' b) ∘ Φ₀ - (a ∘ Φ₁) ∪ (b ∘ Φ₂)` for the extensions of `a` and `b` to linear
forms on all Morse chains, with the integral continuation maps with coefficients in `R`. -/
theorem signedContinuationCochainMap_f_signedMorseCochainCupProduct {i j n : ℕ}
    (hn : i + j = n)
    (a : ({q : criticalPoints 𝓘(ℝ, E) g₁ // manifoldMorseIndex 𝓘(ℝ, E) g₁ q = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({r : criticalPoints 𝓘(ℝ, E) g₂ // manifoldMorseIndex 𝓘(ℝ, E) g₂ r = j} →₀ ℤ) →ₗ[ℤ] R) :
    (signedContinuationCochainMap hsq₀ hsq₀' hcomm₀ R).f n
        (hY₀.signedMorseCochainCupProduct hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R i j n hn a b) =
      hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i j n hn
          ((signedContinuationCochainMap hsq₁ hsq₁' hcomm₁ R).f i a)
          ((signedContinuationCochainMap hsq₂ hsq₂' hcomm₂ R).f j b) +
        signedMorseCochainRestriction f₀ R n
          (hY₀.signedMorseCupProduct hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R
              (signedMorseCochainExtension g₁ R i a) (signedMorseCochainExtension g₂ R j b) ∘ₗ
              hX₀.signedContinuationMap hY₀ 𝔬₀ 𝔬₀' Ψ₀ hg₀ R -
            hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
              (signedMorseCochainExtension g₁ R i a ∘ₗ
                hX₁.signedContinuationMap hY₁ 𝔬₁ 𝔬₁' Ψ₁ hg₁ R)
              (signedMorseCochainExtension g₂ R j b ∘ₗ
                hX₂.signedContinuationMap hY₂ 𝔬₂ 𝔬₂' Ψ₂ hg₂ R)) := by
  rw [signedContinuationCochainMap_f_apply, signedContinuationCochainMap_f_apply,
    signedContinuationCochainMap_f_apply, map_sub, signedMorseCochainCupProduct_apply,
    signedMorseCochainCupProduct_apply, signedMorseCochainRestriction_comp_signedContinuationMapAt,
    signedMorseCochainExtension_comp_signedContinuationMapAt,
    signedMorseCochainExtension_comp_signedContinuationMapAt, add_sub_cancel]

/-- **The integral Morse cup product is natural under continuation when it is natural on cocycles
up to coboundaries.** Let `R` be a commutative ring, let the integral Morse diagonals of the triples
`(X₀; X₁, X₂)` and `(Y₀; Y₁, Y₂)` be chain maps and the integral Morse boundaries of the six
pseudo-gradients square to zero, so that the integral Morse cup products on cohomology with
coefficients in `R` are defined, and let the integral continuation maps `Φᵢ` along `Ψᵢ` commute
with the integral Morse boundaries, so that they induce maps `Φᵢ^*` on Morse cohomology. Suppose
that for all `R`-linear forms `a` and `b` on the Morse chains of `g₁` and `g₂` with coefficients in
`R` vanishing on boundaries, the difference `(a ∪' b) ∘ Φ₀ - (a ∘ Φ₁) ∪ (b ∘ Φ₂)` is a linear form
composed with the Morse boundary of `f₀`. Then for classes `α` and `β` of degrees `i` and `j`,
`Φ₀^* (α ∪' β) = Φ₁^* α ∪ Φ₂^* β` in the Morse cohomology of `f₀` with coefficients in `R`. -/
theorem homologyMap_signedMorseCohomologyCupProduct_of_exists
    (hnat : ∀ (a : (criticalPoints 𝓘(ℝ, E) g₁ →₀ R) →ₗ[R] R)
      (b : (criticalPoints 𝓘(ℝ, E) g₂ →₀ R) →ₗ[R] R),
      a ∘ₗ hY₁.signedMorseBoundary 𝔬₁' hg₁ R = 0 → b ∘ₗ hY₂.signedMorseBoundary 𝔬₂' hg₂ R = 0 →
      ∃ φ : (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] R,
        hY₀.signedMorseCupProduct hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R a b ∘ₗ
            hX₀.signedContinuationMap hY₀ 𝔬₀ 𝔬₀' Ψ₀ hg₀ R -
          hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
            (a ∘ₗ hX₁.signedContinuationMap hY₁ 𝔬₁ 𝔬₁' Ψ₁ hg₁ R)
            (b ∘ₗ hX₂.signedContinuationMap hY₂ 𝔬₂ 𝔬₂' Ψ₂ hg₂ R) =
        φ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    {i j n : ℕ} (hn : i + j = n)
    (α : (hY₁.signedMorseCochainComplex 𝔬₁' hg₁ R hsq₁').homology i)
    (β : (hY₂.signedMorseCochainComplex 𝔬₂' hg₂ R hsq₂').homology j) :
    (HomologicalComplex.homologyMap (signedContinuationCochainMap hsq₀ hsq₀' hcomm₀ R) n).hom
        (signedMorseCohomologyCupProduct hY₀ hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₀ hg₁ hg₂ R hΔ' hsq₀' hsq₁'
          hsq₂' i j n hn α β) =
      signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R hΔ hsq₀ hsq₁ hsq₂ i j n
        hn ((HomologicalComplex.homologyMap (signedContinuationCochainMap hsq₁ hsq₁' hcomm₁ R)
          i).hom α)
        ((HomologicalComplex.homologyMap (signedContinuationCochainMap hsq₂ hsq₂' hcomm₂ R) j).hom
          β) := by
  rw [signedMorseCohomologyCupProduct_def, signedMorseCohomologyCupProduct_def]
  refine CochainComplex.homologyMap_moduleCatHomologyMap₂_of_sub_mem_range _ _ _ _ _ _ _ (n - 1)
    hn (fun a b ha hb ↦ ?_) α β
  obtain ⟨φ, hφ⟩ := hnat _ _
    (signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff a |>.2 <|
      (signedMorseCochainComplex_d_apply hsq₁' i a).symm.trans ha)
    (signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff b |>.2 <|
      (signedMorseCochainComplex_d_apply hsq₂' j b).symm.trans hb)
  -- On graded cocycles the naturality defect is the restriction of `φ ∘ ∂₀` to degree `n`, which
  -- is a coboundary. The defect formula applies the cochain maps through the coercion
  -- `ConcreteCategory.hom` and types cochains as additive maps, while the goal uses
  -- `ModuleCat.Hom.hom` on the terms of the cochain complexes. These agree only by definition, so
  -- `rw` cannot match them and the formula is transported along `▸` instead.
  have hsub := sub_eq_iff_eq_add'.mpr
    ((signedContinuationCochainMap_f_signedMorseCochainCupProduct hsq₀ hsq₁ hsq₂ hsq₀' hsq₁' hsq₂'
      hcomm₀ hcomm₁ hcomm₂ hn a b).trans (congrArg (_ + signedMorseCochainRestriction f₀ R n ·) hφ))
  exact hsub ▸ signedMorseCochainRestriction_comp_signedMorseBoundary_mem_range hsq₀ n φ

/-- **The integral Morse cup product is natural under continuation when a continuation homotopy
exists.** Under the hypotheses of `homologyMap_signedMorseCohomologyCupProduct_of_exists`, suppose
that an `R`-bilinear map `K` from pairs of linear forms on the Morse chains of `g₁` and `g₂` to
linear forms on those of `f₀` satisfies the homotopy formula

`(a ∪' b) ∘ Φ₀ - (a ∘ Φ₁) ∪ (b ∘ Φ₂) = K(a, b) ∘ ∂₀ + K(a ∘ ∂₁', b) + K(a ∘ σ₁', b ∘ ∂₂')`

for all linear forms `a` and `b`, where `σ₁'` multiplies a critical point `q` of `g₁` by
`(-1) ^ ind q`. Then for classes `α` and `β` of degrees `i` and `j`,
`Φ₀^* (α ∪' β) = Φ₁^* α ∪ Φ₂^* β` in the Morse cohomology of `f₀` with coefficients in `R`. -/
theorem homologyMap_signedMorseCohomologyCupProduct_of_homotopy
    (K : ((criticalPoints 𝓘(ℝ, E) g₁ →₀ R) →ₗ[R] R) →ₗ[R]
      ((criticalPoints 𝓘(ℝ, E) g₂ →₀ R) →ₗ[R] R) →ₗ[R] (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] R)
    (hK : ∀ (a : (criticalPoints 𝓘(ℝ, E) g₁ →₀ R) →ₗ[R] R)
      (b : (criticalPoints 𝓘(ℝ, E) g₂ →₀ R) →ₗ[R] R),
      hY₀.signedMorseCupProduct hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R a b ∘ₗ
          hX₀.signedContinuationMap hY₀ 𝔬₀ 𝔬₀' Ψ₀ hg₀ R -
        hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
          (a ∘ₗ hX₁.signedContinuationMap hY₁ 𝔬₁ 𝔬₁' Ψ₁ hg₁ R)
          (b ∘ₗ hX₂.signedContinuationMap hY₂ 𝔬₂ 𝔬₂' Ψ₂ hg₂ R) =
      K a b ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R +
        K (a ∘ₗ hY₁.signedMorseBoundary 𝔬₁' hg₁ R) b +
        K (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) g₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) g₁ q).toLinearMap)
          (b ∘ₗ hY₂.signedMorseBoundary 𝔬₂' hg₂ R))
    {i j n : ℕ} (hn : i + j = n)
    (α : (hY₁.signedMorseCochainComplex 𝔬₁' hg₁ R hsq₁').homology i)
    (β : (hY₂.signedMorseCochainComplex 𝔬₂' hg₂ R hsq₂').homology j) :
    (HomologicalComplex.homologyMap (signedContinuationCochainMap hsq₀ hsq₀' hcomm₀ R) n).hom
        (signedMorseCohomologyCupProduct hY₀ hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₀ hg₁ hg₂ R hΔ' hsq₀' hsq₁'
          hsq₂' i j n hn α β) =
      signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R hΔ hsq₀ hsq₁ hsq₂ i j n
        hn ((HomologicalComplex.homologyMap (signedContinuationCochainMap hsq₁ hsq₁' hcomm₁ R)
          i).hom α)
        ((HomologicalComplex.homologyMap (signedContinuationCochainMap hsq₂ hsq₂' hcomm₂ R) j).hom
          β) :=
  -- On forms vanishing on boundaries the last two terms of the homotopy formula vanish.
  homologyMap_signedMorseCohomologyCupProduct_of_exists hΔ hΔ' hsq₀ hsq₁ hsq₂ hsq₀' hsq₁' hsq₂'
    hcomm₀ hcomm₁ hcomm₂ (fun a b ha hb ↦ ⟨K a b, by simp [hK, ha, hb]⟩) hn α β

end IsAdaptedPseudoGradient

end TauCeti
