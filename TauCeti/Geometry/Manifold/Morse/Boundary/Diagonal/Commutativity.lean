/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Cohomology
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.LeafExchange
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Cohomology

/-!
# Graded commutativity of the Morse cup product on cohomology

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with adapted
pseudo-gradients `X₀`, `X₁` and `X₂`. The Morse cup product of `(X₀; X₁, X₂)` counts the Y-shaped
flow lines with root at a critical point of `f₀` and leaves at critical points of `f₁` and `f₂`.
Exchanging the two leaves gives the cup product of `(X₀; X₂, X₁)`, a product
`H^j(f₂) × H^i(f₁) → H^(i+j)(f₀)` in the other order. This file shows that the two products agree
on cohomology up to the Koszul sign:

`b ∪' a = (-1) ^ (i j) a ∪ b`

for classes `a` of degree `i` and `b` of degree `j`, where `∪` is the cup product of
`(X₀; X₁, X₂)` and `∪'` that of `(X₀; X₂, X₁)`.

* **Modulo two** the sign is `1`. For a Morse–Smale triple `(X₀, X₁, X₂)`, the triple
  `(X₀, X₂, X₁)` is Morse–Smale as well (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.swap`),
  and its cup product of mod-two cochains is that of `(X₀, X₁, X₂)` with the arguments exchanged
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainCupProduct_swap`, from
  `TauCeti.morseCupProduct_swap`). Hence so are the products on cohomology
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_swap`).
* **Over the integers**, with orientation data and coefficients in a commutative ring `R`, the
  cup products of integral cochains satisfy `b ∪' a = (-1) ^ (i j) a ∪ b`
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainCupProduct_swap`, from the Koszul sign of the
  exchange `TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_swap_of_degree`). When the
  integral diagonal of `(X₀; X₁, X₂)` is a chain map, so is that of `(X₀; X₂, X₁)`
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_swap_comp_signedMorseBoundary_eq_iff`),
  both products descend to cohomology, and there they satisfy the same identity
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct_swap`).

In both cases the statement on cohomology follows from the identity of cochains by
`TauCeti.CochainComplex.moduleCatHomologyMap₂_comm`. The two products are formed with different
leaf data, so this is graded commutativity up to the identification of the products of
`(X₀; X₁, X₂)` and `(X₀; X₂, X₁)`; with `f₁ = f₂` and a single pseudo-gradient for both leaves the
Y-slices are in general not transverse, and comparing the products of two choices of data needs
continuation maps, which are not treated here. The Koszul sign is also visible for a single
product: on the two-torus, `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Torus` shows
`(a ∪ b)[T] = 1` and `(b ∪ a)[T] = -1` for one fixed cup product `∪`, with degree-one cochains
placed on swapped leaves; that computation does not use the exchanged triple `(X₀; X₂, X₁)`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.morseCochainCupProduct_swap`,
  `IsMorseSmaleTriple.morseCohomologyCupProduct_swap`: exchanging the leaves of the mod-two cup
  product, on cochains and on cohomology.
* `signedMorseCochainCupProduct_swap`, `signedMorseCohomologyCupProduct_swap`: the Koszul sign
  `(-1) ^ (i j)` of the exchange for the integral cup product, on cochains and on cohomology.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (the cup product on Morse cohomology
  induced by Y-shaped flow trees).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (Morse cohomology as the homology of the dual complex).
-/

public section

universe u v

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### Modulo two -/

section ModTwo

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)

/-- **Exchanging the leaves of the cup product of mod-two cochains.** For cochains `a` of degree `i`
of `f₁` and `b` of degree `j` of `f₂`, the cup product `b ∪' a` for `(X₀; X₂, X₁)` is the cup
product `a ∪ b` for `(X₀; X₁, X₂)`. -/
theorem IsMorseSmale.morseCochainCupProduct_swap {i j n : ℕ} (hn : i + j = n)
    (a : (h₁.morseCochainComplex hf₁).X i) (b : (h₂.morseCochainComplex hf₂).X j) :
    h₀.morseCochainCupProduct h₂ h₁ hf₀ hf₂ hf₁ j i n ((add_comm j i).trans hn) b a =
      h₀.morseCochainCupProduct h₁ h₂ hf₀ hf₁ hf₂ i j n hn a b := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ULift.ext ?_)
  refine (IsMorseSmale.morseCochainCupProduct_hom_apply h₀ h₂ h₁ hf₀ hf₂ hf₁ _ b a c).trans
    (.trans ?_ (IsMorseSmale.morseCochainCupProduct_hom_apply h₀ h₁ h₂ hf₀ hf₁ hf₂ hn a b c).symm)
  rw [← morseYSlice_swap hX₀ hX₁ hX₂, morseCupProduct_swap (hX₀.morseYSlice hX₁ hX₂) hf₁ hf₂]

variable {h₀ h₁ h₂ hf₀ hf₁ hf₂} in
/-- **Exchanging the leaves of the mod-two Morse cup product on cohomology.** For a Morse–Smale
triple `(X₀, X₁, X₂)` and classes `x` of degree `i` and `y` of degree `j`, the cup product `y ∪' x`
for the exchanged triple `(X₀, X₂, X₁)` is the cup product `x ∪ y` for `(X₀, X₁, X₂)`. -/
theorem IsMorseSmaleTriple.morseCohomologyCupProduct_swap (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    {i j n : ℕ} (hn : i + j = n) (x : (h₁.morseCochainComplex hf₁).homology i)
    (y : (h₂.morseCochainComplex hf₂).homology j) :
    h.swap.morseCohomologyCupProduct h₀ h₂ h₁ hf₀ hf₂ hf₁ j i n ((add_comm j i).trans hn) y x =
      h.morseCohomologyCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ i j n hn x y := by
  rw [IsMorseSmaleTriple.morseCohomologyCupProduct_def,
    IsMorseSmaleTriple.morseCohomologyCupProduct_def, ← one_smul (ZMod 2)
      (CochainComplex.moduleCatHomologyMap₂ _ _ i j n hn x y)]
  refine CochainComplex.moduleCatHomologyMap₂_comm _ _ _ _ hn 1 (fun a b ↦ ?_) x y
  rw [IsMorseSmale.morseCochainCupProduct_swap, one_smul]

end ModTwo

/-! ### Over the integers -/

section Integral

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {𝔬₀ : MorseOrientation f₀ X₀}
  {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {hf₀ : IsMorse 𝓘(ℝ, E) f₀} {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {hf₂ : IsMorse 𝓘(ℝ, E) f₂}
  {R : Type v} [CommRing R]

/-- **The Koszul sign of the cup product of integral cochains.** For integral cochains `a` of
degree `i` of `f₁` and `b` of degree `j` of `f₂`, the cup product `b ∪' a` for `(X₀; X₂, X₁)` is
`(-1) ^ (i j)` times the cup product `a ∪ b` for `(X₀; X₁, X₂)`. -/
theorem signedMorseCochainCupProduct_swap {i j n : ℕ} (hn : i + j = n)
    (a : ({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j} →₀ ℤ) →ₗ[ℤ] R) :
    hX₀.signedMorseCochainCupProduct hX₂ hX₁ 𝔬₀ 𝔬₂ 𝔬₁ hf₂ hf₁ R j i n
        ((add_comm j i).trans hn) b a =
      (-1 : ℤ) ^ (i * j) • hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i j n hn
        a b := by
  rw [signedMorseCochainCupProduct_apply, signedMorseCochainCupProduct_apply,
    signedMorseCupProduct_swap_of_degree hf₁ hf₂
      (fun _ hq ↦ signedMorseCochainExtension_single_of_ne i a hq 1)
      (fun _ hr ↦ signedMorseCochainExtension_single_of_ne j b hr 1), map_zsmul]

variable (hΔ : hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
      hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
    ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
      hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
  (hsq₀ : hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ = 0)
  (hsq₁ : hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ = 0)
  (hsq₂ : hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ = 0)

/-- **Graded commutativity of the integral Morse cup product on cohomology.** When the integral
Morse diagonal of `(X₀; X₁, X₂)` is a chain map for the Koszul differential and the integral Morse
boundaries square to zero, the cup products on cohomology of `(X₀; X₂, X₁)` and of
`(X₀; X₁, X₂)` satisfy `y ∪' x = (-1) ^ (i j) x ∪ y` for classes `x` of degree `i` and `y` of
degree `j`. The diagonal of `(X₀; X₂, X₁)` is a chain map by
`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_swap_comp_signedMorseBoundary_eq_iff`. -/
theorem signedMorseCohomologyCupProduct_swap {i j n : ℕ} (hn : i + j = n)
    (x : (hX₁.signedMorseCochainComplex 𝔬₁ hf₁ R hsq₁).homology i)
    (y : (hX₂.signedMorseCochainComplex 𝔬₂ hf₂ R hsq₂).homology j) :
    signedMorseCohomologyCupProduct hX₀ hX₂ hX₁ 𝔬₀ 𝔬₂ 𝔬₁ hf₀ hf₂ hf₁ R
        (signedMorseDiagonalMap_swap_comp_signedMorseBoundary_eq_iff.2 hΔ) hsq₀ hsq₂ hsq₁ j i n
        ((add_comm j i).trans hn) y x =
      (-1 : ℤ) ^ (i * j) •
        signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R hΔ hsq₀ hsq₁ hsq₂ i j n
          hn x y := by
  rw [signedMorseCohomologyCupProduct_def, signedMorseCohomologyCupProduct_def,
    ← Int.cast_smul_eq_zsmul R]
  exact CochainComplex.moduleCatHomologyMap₂_comm _ _ _ _ hn _
    (fun a b ↦ (signedMorseCochainCupProduct_swap hn a b).trans (Int.cast_smul_eq_zsmul R _ _).symm)
    x y

end Integral

end IsAdaptedPseudoGradient

end TauCeti
