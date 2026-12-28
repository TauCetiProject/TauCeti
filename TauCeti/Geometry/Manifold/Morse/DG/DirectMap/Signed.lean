/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.ExtremeIndex
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.Functoriality

/-!
# The degree-zero condition of DG Morse direct maps from orientations

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
Morse–Smale pseudo-gradients `X₀` and `X₁` adapted to them, let `φ : M → M'` be a Morse–Smale map
for `(X₀, X₁)`, and let `𝔬₀ : TauCeti.MorseOrientation f₀ X₀` and
`𝔬₁ : TauCeti.MorseOrientation f₁ X₁` orient their unstable manifolds. The functoriality of DG
Morse direct maps over an arbitrary coefficient ring
(`IsMorseSmale.homologyMap_dgMorseComplexDirectMap_comp_of_augment_eq` and its companions, in the
namespace `TauCeti.IsAdaptedPseudoGradient`) asks for a condition on the chains at the critical
points of index `0`: at every such point `x` of `f₀`,

`ε(Γ₀(x)) = ∑ r, ε(T(x, r)) ε(Γ₁(r))`,

where `Γ₀` and `Γ₁` are the cell chain systems on the Latour cells, `T` is the continuation chain
system along `φ` and `ε` is the augmentation. Over a ring whose only unit is `1` this holds for
chains of fundamental classes. This file proves it over any commutative ring for continuation
chain systems whose `0`-chains at the minima carry the signs of orientations: along a general
Morse–Smale map this sign condition is a hypothesis, and along the identity it is derived from the
orientations.

* A critical point `p` of index `0` of `f₀` is its own unstable manifold, so the continuation space
  `N(p, r)` along `φ` is a point when `φ p` lies in the stable manifold of `r` for `X₁`, and empty
  otherwise; then `r` has index `0` too. Both unstable manifolds are points, and the natural sign
  of the configuration is the product `𝔬₀.augmentationSign p * 𝔬₁.augmentationSign r` of the
  augmentation signs. The augmentation of the chain `T(p, r)` is its coefficient at the single
  configuration (`IsMorseSmaleMap.augment_chain_eq_zeroEquiv_apply`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`), so when the `0`-chains of `T` from the critical points of
  index `0` give every configuration this sign, `ε(T(p, r))` is that product. Say then that `T`
  is *signed at the minima*.
* Hence the condition holds when the chains of the Latour cells at the minima, which are points,
  have the augmentation signs of `𝔬₀` and `𝔬₁` as augmentations: the right-hand side is
  `ε₀(x) ε₁(r₀) ε₁(r₀) = ε₀(x)`, the square of a sign being `1`
  (`IsMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_augmentationSign`). Then the DG Morse
  direct map in homology does not depend on the signed continuation chain system, nor on the map
  `φ` beyond the based map `g` it covers
  (`IsMorseSmale.homologyMap_dgMorseComplexDirectHom_eq_of_augmentationSign`), and the direct map
  of a composite `ψ ∘ φ` is the composite of the direct maps
  (`IsMorseSmale.homologyMap_dgMorseComplexDirectMap_comp_of_augmentationSign`). These laws hold
  over any commutative ring, including `ℤ`, under the hypothesis that the continuation chain
  systems are signed at the minima. Along a general `φ` this hypothesis is assumed; along the
  identity it follows from `pairSign` (next item). They differ from the laws
  `IsMorseSmale.homologyMap_dgMorseComplexDirectHom_eq_of_subsingleton_units` and
  `IsMorseSmale.homologyMap_dgMorseComplexDirectMap_comp`, which assume chains of fundamental
  classes over a ring whose only unit is `1`, such as `ZMod 2`, in place of the sign hypothesis.
* With such continuation chain systems the direct cocycle preserves the augmentations of the
  evaluated Latour cells at the minima
  (`IsMorseSmaleMap.augmentation_morseBrownModel_comparison_eq_of_augmentationSign`), so it lifts
  the based map `g` between the Morse Brown models, and Brown's theorem identifies the direct map
  of a commutative square `p' ∘ k = g ∘ p` whose fibration comparisons are quasi-isomorphisms (for
  instance over CW bases, `TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`) with
  the map `k_*` of total spaces, over any commutative ring (in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`,
  `homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_sign`).
  This is the integral form of the identification that the version for chains of fundamental
  classes (in the same namespace,
  `homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom`) makes
  over a ring whose only unit is `1`.
* Along the identity of `M`, between two pseudo-gradients forming a Morse–Smale pair, the
  continuation chain systems whose `0`-chains from the critical points of index `0` count every
  rigid continuation configuration with the sign of its end for `𝔬₀` and `𝔬₁`
  (`TauCeti.IsAdaptedPseudoGradient.pairSign`) are signed at the minima in this sense
  (`IsMorseSmalePair.zeroEquiv_chain_eq_augmentationSign_mul_of_pairSign`), since at a minimum the
  sign of the end is the product of the augmentation signs
  (`TauCeti.IsAdaptedPseudoGradient.pairSign_of_morseIndex_eq_zero`). So the DG Morse direct map
  along the identity, which is the continuation map from `X₀` to `X₁`, does not depend in homology
  on the signed continuation chain system
  (`IsMorseSmalePair.homologyMap_dgMorseComplexDirectHom_eq_of_pairSign`), and it is the map of
  total spaces for every commutative square over `g` whose fibration comparisons are
  quasi-isomorphisms, by the theorem
  `homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_pairSign`
  in the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`. Over `ℤ`, when every
  continuation space has dimension at most one, the levels of `X₀` are dense below and those of
  `X₁` dense above every critical value, and the twisting chain systems of `X₀` and `X₁` have as
  `0`-chains the signed counts of rigid trajectories
  (`TauCeti.IsAdaptedPseudoGradient.trajectorySign`), such systems between them are provided by
  `IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_morseOrientation`, in the
  namespace `TauCeti.IsAdaptedPseudoGradient`.
* For a single pseudo-gradient, `X₀ = X₁` and `𝔬₀ = 𝔬₁`, the minimum `x` flows to itself and its
  configuration has sign `ε(x)² = 1`, so the condition holds for every cell chain system
  (`IsMorseSmale.augment_chain_eq_sum_augment_mul_of_pairSign_self`). In particular the DG Morse
  direct map along the identity, built from such a continuation chain system, is the identity in
  homology, over any commutative ring
  (`IsMorseSmale.homologyMap_dgMorseComplexDirectMap_id_of_pairSign`). This holds for every
  continuation chain system with this sign condition, whereas the version for chains of
  fundamental classes (`IsMorseSmale.homologyMap_dgMorseComplexDirectMap_id`) needs `1` to be the
  only unit.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleMap.sum_augment_chain_mul_augment_chain_eq_of_mul_self_eq_one`: from a minimum, the
  augmentations of a continuation chain system followed by those of the Latour cells add up to the
  sign of the minimum, for any choice of signs at the minima.
* `IsMorseSmaleMap.sum_augment_chain_mul_augment_chain_eq_augmentationSign`: from a minimum, the
  augmentations of a continuation chain system signed at the minima, followed by those of the
  Latour cells, add up to the augmentation sign of the minimum.
* `IsMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_augmentationSign`: the degree-zero
  condition along a Morse–Smale map, for cell chain systems whose chains at the minima have the
  augmentation signs as augmentations.
* `IsMorseSmale.homologyMap_dgMorseComplexDirectHom_eq_of_augmentationSign`: two continuation chain
  systems signed at the minima give the same direct map in homology, over any ring.
* `IsMorseSmale.homologyMap_dgMorseComplexDirectMap_comp_of_augmentationSign`: the direct map of a
  composite is the composite of the direct maps, over any ring.
* `IsMorseSmaleMap.augmentation_morseBrownModel_comparison_eq_of_augmentationSign`: the direct
  cocycle of a continuation chain system signed at the minima preserves the augmentations at the
  minima, over any ring.
* In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`,
  `homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_sign`:
  the direct map of a commutative square whose fibration comparisons are quasi-isomorphisms is the
  map of total spaces, over any ring.
* `IsMorseSmalePair.zeroEquiv_chain_eq_augmentationSign_mul_of_pairSign`: continuation chain
  systems along the identity signed by the signs of their ends are signed at the minima.
* `IsMorseSmalePair.homologyMap_dgMorseComplexDirectHom_eq_of_pairSign`: two signed continuation
  chain systems along the identity give the same direct map in homology, over any ring.
* In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`, the continuation map of a
  signed continuation chain system is the map of total spaces, for every commutative square whose
  fibration comparisons are quasi-isomorphisms, over any ring:
  `homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_pairSign`
* `IsMorseSmale.augment_chain_eq_sum_augment_mul_of_pairSign_self`: the degree-zero condition for
  a single pseudo-gradient, for every cell chain system.
* `IsMorseSmale.homologyMap_dgMorseComplexDirectMap_id_of_pairSign`: the direct map along the
  identity with signed continuation chain system is the identity in homology, over any ring.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations) and
  Chapters 6 and 7 (continuation and direct maps, and Theorem 7.2.1).
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (the integral continuation map).
-/

public section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {ι : Type} {R : Type} [CommRing R]
/-! ### A Morse–Smale map -/

section Map

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {φ : C(M, M')}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}
  {hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x}
  {hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x}
  [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)

namespace IsMorseSmaleMap

variable (h : IsMorseSmaleMap hX₀ hX₁ φ)
include h h₀ h₁ hf₀

/-- **The augmentations from a minimum, from signs at the minima.** Let `T` be a continuation chain
system along a Morse–Smale map `φ`, with coefficients in any commutative ring, whose `0`-chain gives
every configuration from the critical point `x` of index `0` of `f₀` to a critical point `y` of
index `0` of `f₁` the coefficient `a * e y`, where `e y * e y = 1`, and let `Γ` be a cell chain
system on the Latour cells of `f₁` whose chains at the critical points of index `0` have the
augmentations `e y`. Then `∑ r, ε(T(x, r)) ε(Γ(r)) = a`: only the minimum `r₀` of `f₁` whose stable
manifold contains `φ x` contributes, with `a e(r₀) e(r₀) = a`. -/
theorem sum_augment_chain_mul_augment_chain_eq_of_mul_self_eq_one
    {x : criticalPoints 𝓘(ℝ, E) f₀} (hx : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0) {a : R}
    {e : criticalPoints 𝓘(ℝ, E') f₁ → R}
    (he : ∀ y : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ y = 0 → e y * e y = 1)
    (hT : ∀ y : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ y = 0 →
      ∀ v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y,
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v = a * e y)
    (Γ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)
    (hΓ : ∀ y : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ y = 0 →
      NormalizedCubicalChain.augment _ R (Γ.chain y 0) = e y) :
    ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
        NormalizedCubicalChain.augment _ R (Γ.chain r 0) = a := by
  -- Only the minimum `r₀` of `f₁` to which `φ x` flows contributes, through a configuration `u`.
  obtain ⟨r₀, hr₀, -⟩ :=
    h.existsUnique_nonempty_morseContinuationSpace_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
      (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hx
  have hxr₀ := (h.nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
    hx).1 hr₀
  have hr := h.manifoldMorseIndex_le_of_nonempty_morseContinuationSpace h₀ h₁ hf₀ hr₀
  have hr' : manifoldMorseIndex 𝓘(ℝ, E') f₁ r₀ = 0 := by omega
  obtain ⟨u⟩ := hr₀
  rw [h.sum_augment_chain_mul_eq_of_mem_stableSet h₀ h₁ hf₀ hc₀ hc₁ T hx hxr₀,
    h.augment_chain_eq_zeroEquiv_apply h₀ h₁ hf₀ hc₀ hc₁ T hx u, hT r₀ hr' u, hΓ r₀ hr', mul_assoc,
    he r₀ hr', mul_one]

/-- **The augmentations from a minimum, from augmentation signs.** Let `T` be a continuation chain
system along a Morse–Smale map `φ`, with coefficients in any commutative ring, whose `0`-chains from
the critical points of index `0` give every configuration the product of the augmentation signs of
its ends for the orientations `𝔬₀` and `𝔬₁`, and let `Γ` be a cell chain system on the Latour cells
of `f₁` whose chains at the critical points of index `0` have the augmentation signs of `𝔬₁` as
augmentations. Then `∑ r, ε(T(x, r)) ε(Γ(r))` is the augmentation sign of `x` for `𝔬₀`, at every
critical point `x` of index `0` of `f₀`: only the minimum `r₀` of `f₁` whose stable manifold
contains `φ x` contributes, with `ε₀(x) ε₁(r₀) ε₁(r₀) = ε₀(x)`. -/
theorem sum_augment_chain_mul_augment_chain_eq_augmentationSign
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
    (Γ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)
    (hΓ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ.chain x 0) = (𝔬₁.augmentationSign x : R))
    {x : criticalPoints 𝓘(ℝ, E) f₀} (hx : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0) :
    ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
        NormalizedCubicalChain.augment _ R (Γ.chain r 0) = (𝔬₀.augmentationSign x : R) :=
  h.sum_augment_chain_mul_augment_chain_eq_of_mul_self_eq_one h₀ h₁ hf₀ T hx
    (fun _ hy ↦ 𝔬₁.augmentationSign_mul_self hy)
    (fun y _ v ↦ (hT x hx y v).trans (Int.cast_mul _ _)) Γ hΓ

/-- **The degree-zero condition along a Morse–Smale map, from augmentation signs.** Let `T` be a
continuation chain system along a Morse–Smale map `φ`, with coefficients in any commutative ring,
whose `0`-chains from the critical points of index `0` give every configuration the product of the
augmentation signs of its ends for the orientations `𝔬₀` and `𝔬₁`. Let `Γ₀` and `Γ₁` be cell chain
systems on the Latour cells of `f₀` and `f₁` whose chains at the critical points of index `0`,
which are points, have these augmentation signs as augmentations. Then at every critical point `x`
of index `0` of `f₀` the chain of the Latour cell of `x` has the augmentation
`∑ r, ε(T(x, r)) ε(Γ₁(r))`: only the minimum `r₀` of `f₁` whose stable manifold contains `φ x`
contributes, with `ε₀(x) ε₁(r₀) ε₁(r₀) = ε₀(x)`. This is the hypothesis on augmentations of the
functoriality of DG Morse direct maps over an arbitrary ring
(`IsMorseSmale.homologyMap_dgMorseComplexDirectMap_comp_of_augment_eq`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). -/
theorem augment_chain_eq_sum_augment_mul_of_augmentationSign
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
    (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
    (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)
    (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
    (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
    {x : criticalPoints 𝓘(ℝ, E) f₀} (hx : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0) :
    NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
      ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
        NormalizedCubicalChain.augment _ R (Γ₁.chain r 0) :=
  (hΓ₀ x hx).trans (h.sum_augment_chain_mul_augment_chain_eq_augmentationSign h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT
    Γ₁ hΓ₁ hx).symm

end IsMorseSmaleMap

variable {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {M'' : Type} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℝ, E'') ∞ M'']
  [CompactSpace M''] [T2Space M'']
  {f₂ : M'' → ℝ} {X₂ : (x : M'') → TangentSpace 𝓘(ℝ, E'') x}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {ψ : C(M', M'')} (h₂ : hX₂.IsMorseSmale)
  {hf₂ : IsMorse 𝓘(ℝ, E'') f₂} {c₂ : ι → ℝ}
  {hc₂ : ∀ i (x : criticalPoints 𝓘(ℝ, E'') f₂), c₂ i ≠ f₂ x}
  [Fintype (criticalPoints 𝓘(ℝ, E'') f₂)]
  {S₂ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦
    (manifoldMorseIndex 𝓘(ℝ, E'') f₂ x : ℤ)) (hX₂.morseBrokenTrajectorySpaceComp hc₂) R}
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E') f₁) (z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₁.morseContinuationSpaceSourceComp ψ hX₂ hf₂ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E') f₁) (y z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₁.morseContinuationSpaceTargetComp ψ hX₂ hf₂ hc₂ x y z) S₁ S₂)
  (T'' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₀.morseContinuationSpaceSourceComp (ψ.comp φ) hX₂ hf₂ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₀.morseContinuationSpaceTargetComp (ψ.comp φ) hX₂ hf₂ hc₂ x y z) S₀ S₂)
  (𝔬₂ : MorseOrientation f₂ X₂)
  [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E') f₁)]
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  (hdense₂ : ∀ x y : criticalPoints 𝓘(ℝ, E'') f₂, Ioo (f₂ y) (f₂ x) ⊆ closure (range c₂))
  {Y₀ : Type} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  {Y₂ : Type} [TopologicalSpace Y₂] {θ₂ : C(M'', Y₂)} {z₀ : Y₂}
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, θ₂ x = z₀)
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθψ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ₂ (ψ x) = z₀)
  (hθψφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₂ (ψ.comp φ x) = z₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (g' : C(Y, Y₂)) (hg' : g' y₀ = z₀)
  (H : (g.comp θ₀).Homotopy (θ.comp φ)) (H' : (g'.comp θ).Homotopy (θ₂.comp ψ))
  (H'' : ((g'.comp g).comp θ₀).Homotopy (θ₂.comp (ψ.comp φ)))
  (Tm₀ : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (Tm₁ : S₁.MarkedHomotopy
    (hX₁.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hc₁))
  (K : Type) (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
  (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)
  (Γ₂ : CellChainSystem (hX₂.morseLatourCellComp hc₂) S₂)
  (hε₀ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
        (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
          (pathFromChainAugmentationHom Y₀ x₀ K R ∘
            Γ₀.evaluatedChain (hX₀.morseCellEvaluation h₀ hf₀ hc₀ hdense₀ hθ₀) K) u =
        (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
          (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
            (pathFromChainAugmentationHom Y₀ x₀ K R ∘
              Γ₀.evaluatedChain (hX₀.morseCellEvaluation h₀ hf₀ hc₀ hdense₀ hθ₀) K) u' +
          (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w' = w)
  (hε₁ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
  (hε₂ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₂ z₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y₂ z₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y₂ z₀) R)
        (hX₂.barraudCorneaCocycle hf₂ hdense₂ hθ₂ hc₂ S₂).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R)
          (pathFromChainAugmentationHom Y₂ z₀ K R ∘
            Γ₂.evaluatedChain (hX₂.morseCellEvaluation h₂ hf₂ hc₂ hdense₂ hθ₂) K) u =
        (loopChainAugmentation Y₂ z₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₂ z₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y₂ z₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y₂ z₀) R)
          (hX₂.barraudCorneaCocycle hf₂ hdense₂ hθ₂ hc₂ S₂).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R)
            (pathFromChainAugmentationHom Y₂ z₀ K R ∘
              Γ₂.evaluatedChain (hX₂.morseCellEvaluation h₂ hf₂ hc₂ hdense₂ hθ₂) K) u' +
          (loopChainAugmentation Y₂ z₀ R).bimoduleDifferential w' = w)

namespace IsMorseSmale

omit [DecidableEq (criticalPoints 𝓘(ℝ, E') f₁)] in
include K hε₀ hε₁ in
/-- **The DG Morse direct map in homology depends only on the based map `g`, for continuation
chain systems signed at the minima, over any ring.** Let the DG Morse complexes of `f₀` and `f₁`
with coefficients in the loop chains be Brown models, through cell chain systems `Γ₀` and `Γ₁` on
the Latour cells whose chains at the critical points of index `0` have the augmentation signs of
the orientations `𝔬₀` and `𝔬₁` as augmentations. Let `T` and `Tφ'` be continuation chain systems
along Morse–Smale maps `φ` and `φ'`, with coefficients in any commutative ring, whose `0`-chains
from the critical points of index `0` give every configuration the product of the augmentation
signs of its ends. Then the direct maps along `φ` and `φ'` and the same based map `g`, built from
`T` and `Tφ'` with any homotopies `H` and `Hφ'` comparing the collapse maps and any marked
homotopies `Tm₀` and `Tm₀'`, agree in homology, with coefficients in every DG local system `𝓕` on
`(Y, y₀)`. -/
theorem homologyMap_dgMorseComplexDirectHom_eq_of_augmentationSign
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) {φ' : C(M, M')} (hφ' : IsMorseSmaleMap hX₀ hX₁ φ')
    (hθφ' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ' x) = y₀)
    (Hφ' : (g.comp θ₀).Homotopy (θ.comp φ'))
    (Tm₀' : S₀.MarkedHomotopy
      (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
    (Tφ' : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ' hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ' hX₁ hf₁ hc₁ x y z) S₀ S₁)
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
    (hTφ' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ' hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (Tφ'.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
    (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
    (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm₀ T 𝓕) n =
      homologyMap (hX₀.dgMorseComplexDirectHom φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ' hθ g hg Hφ' Tm₀' Tφ' 𝓕) n :=
  homologyMap_dgMorseComplexDirectHom_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθ hθφ g hg H Tm₀ T K Γ₀ Γ₁ hε₀ hε₁ hθφ' Hφ' Tm₀' Tφ'
    (fun _ hx ↦ hφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT Γ₀ Γ₁
      hΓ₀ hΓ₁ hx)
    (fun _ hx ↦ hφ'.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₁ hf₀ Tφ' 𝔬₀ 𝔬₁ hTφ'
      Γ₀ Γ₁ hΓ₀ hΓ₁ hx) 𝓕 n

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The DG Morse direct map of a composite is the composite of the direct maps in homology, for
continuation chain systems signed at the minima, over any ring.** Let the DG Morse complexes of
`f₀`, `f₁` and `f₂` with coefficients in the loop chains be Brown models, through cell chain
systems `Γ₀`, `Γ₁` and `Γ₂` on the Latour cells whose chains at the critical points of index `0`
have the augmentation signs of the orientations `𝔬₀`, `𝔬₁` and `𝔬₂` as augmentations. Let `T`,
`T'` and `T''` be continuation chain systems along the Morse–Smale maps `φ`, `ψ` and `ψ ∘ φ`, with
coefficients in any commutative ring, whose `0`-chains from the critical points of index `0` give
every configuration the product of the augmentation signs of its ends. Then, for based maps
`g : (Y₀, x₀) → (Y, y₀)` and `g' : (Y, y₀) → (Y₂, z₀)` and any homotopies comparing the collapse
maps, the direct map along `ψ ∘ φ` and `g' ∘ g`, with the coefficient morphism
`g^* g'^* 𝓕 → (g' ∘ g)^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp`, is in homology the direct map
along `φ` and `g` with coefficients in `g'^* 𝓕` followed by the direct map along `ψ` and `g'`. Over
`ℤ` this gives the composition law for continuation chain systems signed at the minima. Unlike
`homologyMap_dgMorseComplexDirectMap_comp`, which assumes chains of fundamental classes over a ring
whose only unit is `1`, it replaces those assumptions with this sign hypothesis. -/
theorem homologyMap_dgMorseComplexDirectMap_comp_of_augmentationSign
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
    (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
    (hT' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E'') f₂) (v : hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T'.chain x y 0) v =
          (𝔬₁.augmentationSign x * 𝔬₂.augmentationSign y : ℤ))
    (hT'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E'') f₂)
        (v : hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T''.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₂.augmentationSign y : ℤ))
    (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
    (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
    (hΓ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₂.chain x 0) = (𝔬₂.augmentationSign x : R))
    (𝓕 : DGLocalSystem Y₂ z₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseComplexDirectMap (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
      hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T''
      ((DGLocalSystem.pullbackComp R g' g hg' hg).inv.app 𝓕)) n =
      homologyMap (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
          hθ g hg H Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕)) n ≫
        homologyMap (hX₁.dgMorseComplexDirectHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ
          hθ₂ g' hg' H' Tm₁ T' 𝓕) n :=
  homologyMap_dgMorseComplexDirectMap_comp_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀
    hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁
    hε₂
    (fun _ hx ↦ hφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT Γ₀ Γ₁
      hΓ₀ hΓ₁ hx)
    (fun _ hx ↦ hψ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₁ h₂ hf₁ T' 𝔬₁ 𝔬₂ hT' Γ₁ Γ₂
      hΓ₁ hΓ₂ hx)
    (fun _ hx ↦ hψφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₂ hf₀ T'' 𝔬₀ 𝔬₂ hT''
      Γ₀ Γ₂ hΓ₀ hΓ₂ hx) 𝓕 n

end IsMorseSmale

namespace IsMorseSmaleMap

omit [DecidableEq (criticalPoints 𝓘(ℝ, E') f₁)] in
/-- **The direct cocycle of a continuation chain system signed at the minima preserves the
augmentations at the minima, over any ring.** Let the DG Morse complexes of `f₀` and `f₁` with
coefficients in the loop chains be Brown models, through cell chain systems `Γ₀` and `Γ₁` on the
Latour cells whose chains at the critical points of index `0` have the augmentation signs of the
orientations `𝔬₀` and `𝔬₁` as augmentations, and let `T` be a continuation chain system along the
Morse–Smale map `φ`, with coefficients in any commutative ring, whose `0`-chains from the critical
points of index `0` give every configuration the product of the augmentation signs of its ends.
Then, at every critical point `x` of index `0` of `f₀`, the evaluated Latour cell of `x` in the
Morse Brown model of `f₀` and the image of `x` under the continuation cocycle of the DG Morse
direct map, followed by the evaluated Latour cells of `f₁`, have the same augmentation. This is the
condition under which the direct cocycle lifts the based map `g` between the Morse Brown models
(`TauCeti.BrownModel.exists_homotopy_of_augmentation_eq`). -/
theorem augmentation_morseBrownModel_comparison_eq_of_augmentationSign
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ)
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
    (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
    (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
    (x : criticalPoints 𝓘(ℝ, E) f₀) (hx : (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) = 0) :
    cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R
        ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).comparison x) =
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
        (Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).comparison
          ((hX₀.morseBrownModelDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
            g hg H Tm₀ T K Γ₀ Γ₁ hε₀ hε₁).ν x)) :=
  augmentation_morseBrownModel_comparison_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
    hθ₀ hθφ hθ g hg H Tm₀ T K Γ₀ Γ₁ hε₀ hε₁
    (fun _ hx ↦ hφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT Γ₀ Γ₁
      hΓ₀ hΓ₁ hx) x hx

omit [DecidableEq (criticalPoints 𝓘(ℝ, E') f₁)] in
/-- **The DG Morse direct map is the map of total spaces, for continuation chain systems signed at
the minima, over any ring.** Let the DG Morse complexes of `f₀` and `f₁` with coefficients in the
loop chains be Brown models, through cell chain systems `Γ₀` and `Γ₁` on the Latour cells whose
chains at the critical points of index `0` have the augmentation signs of the orientations `𝔬₀`
and `𝔬₁` as augmentations, and let `T` be a continuation chain system along the Morse–Smale map
`φ`, with coefficients in any commutative ring, whose `0`-chains from the critical points of index
`0` give every configuration the product of the augmentation signs of its ends. For a commutative
square `p' ∘ k = g ∘ p` of maps `p : Z → Y₀` and `p' : Z' → Y` whose fibration comparisons into the
chains on the total spaces are quasi-isomorphisms, for instance over CW bases
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`), the direct map of the square
along the continuation cocycle of the DG Morse direct map, from the homology of `M` with
coefficients in `C_*(F'_p)` to the homology of `M'` with coefficients in `C_*(F'_{p'})`, is the map
`k_* : H_n(Z) → H_n(Z')` under the isomorphisms of Brown's theorem for the Morse Brown models.
Over `ℤ` this is the integral form of
`homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom`, which
assumes chains of fundamental classes over a ring whose only unit is `1` in place of the sign
hypotheses. -/
@[reassoc]
theorem homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_sign
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ)
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
    (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
    (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
    {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {p : C(Z, Y₀)} {p' : C(Z', Y)}
    (k : C(Z, Z')) (hsq : p'.comp k = g.comp p)
    [QuasiIso
      ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).projFibrationComparisonCochainMap p)]
    [QuasiIso
      ((hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).projFibrationComparisonCochainMap p')]
    (n : ℕ) :
    homologyMap
        ((hX₀.morseBrownModelDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
          hg H Tm₀ T K Γ₀ Γ₁ hε₀ hε₁).fibrationDirectMap k hsq) (-n) ≫
        ((hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).fibrationHomologyIso p' n).hom =
      ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).fibrationHomologyIso p n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom k)) n :=
  BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq _ _ _
    (hφ.augmentation_morseBrownModel_comparison_eq_of_augmentationSign h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hdense₀
      hdense₁ hθ₀ hθ hθφ g hg H Tm₀ K Γ₀ Γ₁ hε₀ hε₁ hT hΓ₀ hΓ₁) k hsq n

end IsMorseSmaleMap

end Map

/-! ### A Morse–Smale pair -/

namespace IsMorseSmalePair

variable {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (h : hX₀.IsMorseSmalePair hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {c₀ c₁ : ι → ℝ}
  {hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x}
  {hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x}
  [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)

include h h₀ h₁ hf₀

/-- **Continuation chain systems signed by the ends are signed at the minima.** Let `T` be a
continuation chain system along the identity of `M`, with coefficients in any commutative ring,
whose `0`-chains from the critical points of index `0` give every configuration the sign of its
end for the orientations `𝔬₀` and `𝔬₁` (`TauCeti.IsAdaptedPseudoGradient.pairSign`). Then the
`0`-chain from a critical point `x` of index `0` gives every configuration to `y` the product
`𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y` of the augmentation signs: `y` has index `0` as
well, and both unstable manifolds are points. This is the hypothesis of
`IsMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_augmentationSign` along the identity. -/
theorem zeroEquiv_chain_eq_augmentationSign_mul_of_pairSign
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E) f₁)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
        (v : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
            (v.val.1.val.1 : M) : R))
    {x : criticalPoints 𝓘(ℝ, E) f₀} (hx : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0)
    (y : criticalPoints 𝓘(ℝ, E) f₁)
    (v : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y) :
    NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
      (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ) := by
  -- The configuration `v` ends at a critical point of index `0` as well.
  have hy := (isMorseSmaleMap_id_iff.2 h).manifoldMorseIndex_le_of_nonempty_morseContinuationSpace
    h₀ h₁ hf₀ ⟨v⟩
  have hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y := by omega
  rw [hT x hx y hxy v, pairSign_of_morseIndex_eq_zero hx,
    𝔬₀.augmentationSign_of_morseIndex_eq_zero hx,
    𝔬₁.augmentationSign_of_morseIndex_eq_zero (hxy.symm.trans hx)]

variable [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ x = y₀)
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ x = y₀) (g : C(Y₀, Y)) (hg : g x₀ = y₀)
  (K : Type) (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
  (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)
  (hε₀ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
        (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
          (pathFromChainAugmentationHom Y₀ x₀ K R ∘
            Γ₀.evaluatedChain (hX₀.morseCellEvaluation h₀ hf₀ hc₀ hdense₀ hθ₀) K) u =
        (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
          (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
            (pathFromChainAugmentationHom Y₀ x₀ K R ∘
              Γ₀.evaluatedChain (hX₀.morseCellEvaluation h₀ hf₀ hc₀ hdense₀ hθ₀) K) u' +
          (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w' = w)
  (hε₁ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)

include K hε₀ hε₁ in
/-- **The DG Morse continuation map in homology does not depend on the signed continuation chain
system, over any ring.** Let the DG Morse complexes of `f₀` and `f₁` with coefficients in the loop
chains be Brown models, through cell chain systems `Γ₀` and `Γ₁` on the Latour cells whose chains
at the critical points of index `0` have the augmentation signs of the orientations `𝔬₀` and `𝔬₁`
as augmentations. Let `T` and `T'` be continuation chain systems along the identity of `M`, with
coefficients in any commutative ring, whose `0`-chains from the critical points of index `0` give
every configuration the sign of its end for `𝔬₀` and `𝔬₁`. Then the direct maps along the identity
of `M` and the based map `g`, built from `T` and `T'` with any homotopies `H`, `H'` comparing the
collapse maps and any marked homotopies `Tm₀`, `Tm₀'`, agree in homology, with coefficients in
every DG local system `𝓕` on `(Y, y₀)`. -/
theorem homologyMap_dgMorseComplexDirectHom_eq_of_pairSign
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E) f₁)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
        (v : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
            (v.val.1.val.1 : M) : R))
    (T' : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁)
    (hT' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E) f₁)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
        (v : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T'.chain x y 0) v =
          (hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
            (v.val.1.val.1 : M) : R))
    (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
    (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
    (H H' : (g.comp θ₀).Homotopy (θ.comp (ContinuousMap.id M)))
    (Tm₀ Tm₀' : S₀.MarkedHomotopy
      (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseComplexDirectHom (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm₀ T 𝓕) n =
      homologyMap (hX₀.dgMorseComplexDirectHom (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H' Tm₀' T' 𝓕) n :=
  IsMorseSmale.homologyMap_dgMorseComplexDirectHom_eq_of_augmentationSign h₀ h₁ hf₀ T 𝔬₀ 𝔬₁
    hdense₀ hdense₁ hθ₀ hθ hθφ g hg H Tm₀ K Γ₀ Γ₁ hε₀ hε₁ (isMorseSmaleMap_id_iff.2 h)
    (isMorseSmaleMap_id_iff.2 h) hθφ H' Tm₀' T'
    (fun _ hx y v ↦ zeroEquiv_chain_eq_augmentationSign_mul_of_pairSign h h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT hx y
      v)
    (fun _ hx y v ↦ zeroEquiv_chain_eq_augmentationSign_mul_of_pairSign h h₀ h₁ hf₀ T' 𝔬₀ 𝔬₁ hT' hx
      y v) hΓ₀ hΓ₁ 𝓕 n

/-- **The DG Morse continuation map is the map of total spaces, over any ring.** Let the DG Morse
complexes of `f₀` and `f₁` with coefficients in the loop chains be Brown models, through cell chain
systems `Γ₀` and `Γ₁` on the Latour cells whose chains at the critical points of index `0` have the
augmentation signs of the orientations `𝔬₀` and `𝔬₁` as augmentations, and let `T` be a
continuation chain system along the identity of `M`, with coefficients in any commutative ring,
whose `0`-chains from the critical points of index `0` give every configuration the sign of its end
for `𝔬₀` and `𝔬₁` (`TauCeti.IsAdaptedPseudoGradient.pairSign`). For a commutative square
`p' ∘ k = g ∘ p` of maps `p : Z → Y₀` and `p' : Z' → Y` whose fibration comparisons into the chains
on the total spaces are quasi-isomorphisms, the direct map of the square along the continuation
cocycle of the DG Morse direct map along the identity of `M`, from the homology of `M` with
coefficients in `C_*(F'_p)` to the homology of `M` with coefficients in `C_*(F'_{p'})`, is the map
`k_* : H_n(Z) → H_n(Z')` under the isomorphisms of Brown's theorem for the Morse Brown models of
`f₀` and `f₁`. -/
@[reassoc]
theorem
    homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_pairSign
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E) f₁)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
        (v : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
            (v.val.1.val.1 : M) : R))
    (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
    (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
    (H : (g.comp θ₀).Homotopy (θ.comp (ContinuousMap.id M)))
    (Tm₀ : S₀.MarkedHomotopy
      (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
    {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {p : C(Z, Y₀)} {p' : C(Z', Y)}
    (k : C(Z, Z')) (hsq : p'.comp k = g.comp p)
    [QuasiIso
      ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).projFibrationComparisonCochainMap p)]
    [QuasiIso
      ((hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).projFibrationComparisonCochainMap p')]
    (n : ℕ) :
    homologyMap
        ((hX₀.morseBrownModelDirectCocycle (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθφ hθ g hg H Tm₀ T K Γ₀ Γ₁ hε₀ hε₁).fibrationDirectMap k hsq) (-n) ≫
        ((hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).fibrationHomologyIso p' n).hom =
      ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).fibrationHomologyIso p n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom k)) n :=
  have hφ := isMorseSmaleMap_id_iff.2 h
  hφ.homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_sign
    h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hdense₀ hdense₁ hθ₀ hθ hθφ g hg H Tm₀ K Γ₀ Γ₁ hε₀ hε₁
    (fun _ hx y v ↦ zeroEquiv_chain_eq_augmentationSign_mul_of_pairSign h h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT hx
      y v) hΓ₀ hΓ₁ k hsq n

end IsMorseSmalePair

/-! ### A single pseudo-gradient -/

namespace IsMorseSmale

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {c : ι → ℝ}
  {hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x} [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (T : ContinuationChainSystem
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX hf hc x y z)
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX hf hc x y z) S S)
  (𝔬 : MorseOrientation f X)

include h hf in
/-- **The degree-zero condition for a single pseudo-gradient.** Let `T` be a continuation chain
system along the identity of `M` from `X` to itself, with coefficients in any commutative ring,
whose `0`-chains from the critical points of index `0` give every configuration the sign of its
end for one orientation `𝔬`, at both ends. Then for every cell chain system `Γ` on the Latour
cells, at every critical point `x` of index `0` the chain of the Latour cell of `x` has the
augmentation `∑ r, ε(T(x, r)) ε(Γ(r))`: the minimum `x` flows to itself, with sign
`𝔬.augmentationSign x ^ 2 = 1`. -/
theorem augment_chain_eq_sum_augment_mul_of_pairSign_self
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E) f)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y)
        (v : hX.morseContinuationSpace (ContinuousMap.id M) hX hf c c x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (hX.pairSign hX (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            (v.val.1.val.1 : M) : R))
    (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)
    {x : criticalPoints 𝓘(ℝ, E) f} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 0) :
    NormalizedCubicalChain.augment _ R (Γ.chain x 0) =
      ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
        NormalizedCubicalChain.augment _ R (Γ.chain r 0) := by
  have hp : hX.IsMorseSmalePair hX := (isMorseSmalePair_self_iff hX).2 h
  have hφ : IsMorseSmaleMap hX hX (ContinuousMap.id M) := isMorseSmaleMap_id_iff.2 hp
  -- The minimum `x` flows to itself, through a configuration `u`.
  have hxx : (x : M) ∈ hX.flow.stableSet x := hX.mem_stableSet_self x.property
  obtain ⟨u⟩ := (hφ.nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero h h hf
    (hf₁ := hf) (c₀ := c) (c₁ := c) hx).2 hxx
  rw [hφ.sum_augment_chain_mul_eq_of_mem_stableSet h h hf hc hc T hx hxx,
    hφ.augment_chain_eq_zeroEquiv_apply h h hf hc hc T hx u,
    hp.zeroEquiv_chain_eq_augmentationSign_mul_of_pairSign h h hf T 𝔬 𝔬 hT hx x u, Int.cast_mul,
    𝔬.augmentationSign_mul_self hx, one_mul]

variable [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (H : ((ContinuousMap.id Y).comp θ).Homotopy (θ.comp (ContinuousMap.id M)))
  (Tm : S.MarkedHomotopy
    (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
  (K : Type) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)

include K Γ hε in
/-- **The DG Morse direct map of the identity is the identity in homology, with signed
continuation chain systems, over any ring.** Let the DG Morse complex of `f` with coefficients in
the loop chains be a Brown model, through a cell chain system `Γ` on the Latour cells, and let `T`
be a continuation chain system along the identity of `M` from `X` to itself, with coefficients in
any commutative ring, whose `0`-chains from the critical points of index `0` give every
configuration the sign of its end for one orientation `𝔬`, at both ends. Then the direct map along
the identity of `M` and the identity of `Y`, for any homotopy `H` from `θ` to itself and any marked
homotopy `Tm`, with the coefficient morphism `𝓕 → id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId`,
is the identity of the DG Morse homology `H_n(M; 𝓕)`. Such `T` exist over `ℤ` when every
continuation space has dimension at most one, the levels are dense below and above every critical
value, and the `0`-chains of `S` are the signed counts of rigid trajectories
(`TauCeti.IsAdaptedPseudoGradient.trajectorySign`), by
`IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_morseOrientation`. -/
theorem homologyMap_dgMorseComplexDirectMap_id_of_pairSign
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E) f)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y)
        (v : hX.morseContinuationSpace (ContinuousMap.id M) hX hf c c x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (hX.pairSign hX (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            (v.val.1.val.1 : M) : R))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX.dgMorseComplexDirectMap (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense
      hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T
      ((DGLocalSystem.pullbackId R).inv.app 𝓕)) n = 𝟙 _ :=
  homologyMap_dgMorseComplexDirectMap_id_of_augment_eq h hf hc hdense hθ H Tm T K Γ hε
    (fun _ hx ↦ augment_chain_eq_sum_augment_mul_of_pairSign_self h hf T 𝔬 hT Γ hx) 𝓕 n

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
