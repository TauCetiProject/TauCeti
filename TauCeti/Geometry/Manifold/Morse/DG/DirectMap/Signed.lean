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

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them forming a Morse–Smale pair, and let
`𝔬₀ : TauCeti.MorseOrientation f₀ X₀` and `𝔬₁ : TauCeti.MorseOrientation f₁ X₁` orient their
unstable manifolds. The functoriality of DG Morse direct maps over an arbitrary coefficient ring
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.homologyMap_dgMorseComplexDirectMap_id_of_augment_eq`
and its companions) asks for a condition on the chains at the critical points of index `0`: at
every such point `x` of `f₀`,

`ε(Γ₀(x)) = ∑ r, ε(T(x, r)) ε(Γ₁(r))`,

where `Γ₀` and `Γ₁` are the cell chain systems on the Latour cells, `T` is the continuation chain
system and `ε` is the augmentation. Over a ring whose only unit is `1` this holds for chains of
fundamental classes. This file derives it from orientations, over any commutative ring, for the
continuation chain systems along the identity of `M` whose `0`-chains count every rigid
continuation configuration with the sign of its end for `𝔬₀` and `𝔬₁`
(`TauCeti.IsAdaptedPseudoGradient.pairSign`). Over `ℤ`, when every continuation space has
dimension at most one, the levels of `X₀` are dense below and those of `X₁` dense above every
critical value, and the twisting chain systems of `X₀` and `X₁` have as `0`-chains the signed
counts of rigid trajectories (`TauCeti.IsAdaptedPseudoGradient.trajectorySign`), such systems
between them are provided by
`IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_morseOrientation`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`.

* A critical point `p` of index `0` of `f₀` is its own unstable manifold, so the continuation space
  `N(p, r)` is a point when `p` lies in the stable manifold of `r` for `X₁`, and empty otherwise.
  At that point both unstable manifolds are points, and the sign of the configuration is the
  product `𝔬₀.augmentationSign p * 𝔬₁.augmentationSign r` of the augmentation signs
  (`TauCeti.IsAdaptedPseudoGradient.pairSign_of_morseIndex_eq_zero`). So `ε(T(p, r))` is that
  product (`IsMorseSmalePair.augment_chain_eq_augmentationSign_mul_of_pairSign`).
* Hence the condition holds when the chains of the Latour cells at the minima, which are points,
  have the augmentation signs of `𝔬₀` and `𝔬₁` as augmentations: the right-hand side is
  `ε₀(x) ε₁(r₀) ε₁(r₀) = ε₀(x)`, the square of a sign being `1`
  (`IsMorseSmalePair.augment_chain_eq_sum_augment_mul_of_pairSign`). Then the DG Morse direct map
  along the identity, which is the continuation map from `X₀` to `X₁`, does not depend in homology
  on the signed continuation chain system
  (`IsMorseSmalePair.homologyMap_dgMorseComplexDirectHom_eq_of_pairSign`).
* For a single pseudo-gradient, `X₀ = X₁` and `𝔬₀ = 𝔬₁`, the minimum `x` flows to itself and its
  configuration has sign `ε(x)² = 1`, so the condition holds for every cell chain system
  (`IsMorseSmale.augment_chain_eq_sum_augment_mul_of_pairSign_self`). In particular the DG Morse
  direct map along the identity, built from such a continuation chain system, is the identity in
  homology, over any commutative ring
  (`IsMorseSmale.homologyMap_dgMorseComplexDirectMap_id_of_pairSign`). This holds for every
  continuation chain system with this sign condition, whereas the version for chains of
  fundamental classes (`IsMorseSmale.homologyMap_dgMorseComplexDirectMap_id`) needs `1` to be the
  only unit. For a single function, such systems from a twisting chain system to itself exist
  over `ℤ` under the hypotheses recalled above for
  `IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_morseOrientation`, when the
  `0`-chains of that twisting chain system are the signed counts of rigid trajectories for `𝔬₀`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmalePair.augment_chain_eq_augmentationSign_mul_of_pairSign`: the augmentation of the
  chain of a signed continuation chain system from a minimum is the product of the augmentation
  signs.
* `IsMorseSmalePair.augment_chain_eq_sum_augment_mul_of_pairSign`: the degree-zero condition, for
  cell chain systems whose chains at the minima have the augmentation signs as augmentations.
* `IsMorseSmalePair.homologyMap_dgMorseComplexDirectHom_eq_of_pairSign`: two signed continuation
  chain systems along the identity give the same direct map in homology, over any ring.
* `IsMorseSmale.augment_chain_eq_sum_augment_mul_of_pairSign_self`: the degree-zero condition for
  a single pseudo-gradient, for every cell chain system.
* `IsMorseSmale.homologyMap_dgMorseComplexDirectMap_id_of_pairSign`: the direct map along the
  identity with signed continuation chain system is the identity in homology, over any ring.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations) and
  Chapters 6 and 7 (continuation and direct maps).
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

/-- **The chain from a minimum of a signed continuation chain system.** Let `T` be a continuation
chain system along the identity of `M`, with coefficients in any commutative ring, whose
`0`-chains from the critical points of index `0` give every configuration the sign of its end for
the orientations `𝔬₀` and `𝔬₁`. Let `p` be a critical point of index `0` of `f₀` and `r` a critical
point of `f₁` whose stable manifold for `X₁` contains `p`. Then the chain `T(p, r)` has the
augmentation `𝔬₀.augmentationSign p * 𝔬₁.augmentationSign r`: the continuation space from `p` to
`r` is a point, between two unstable manifolds that are points. -/
theorem augment_chain_eq_augmentationSign_mul_of_pairSign
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E) f₁)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
        (v : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
            (v.val.1.val.1 : M) : R))
    {p : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E) f₁}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0) (hpr : (p : M) ∈ hX₁.flow.stableSet r) :
    NormalizedCubicalChain.augment _ R (T.chain p r 0) =
      (𝔬₀.augmentationSign p * 𝔬₁.augmentationSign r : ℤ) := by
  have hφ : IsMorseSmaleMap hX₀ hX₁ (ContinuousMap.id M) := isMorseSmaleMap_id_iff.2 h
  -- The continuation space from `p` to `r` is a single configuration `u`, and `ind r = 0`.
  have := hφ.subsingleton_morseContinuationSpace_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
    (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (r := r) hp
  have hne := (hφ.nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
    (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hp).2 hpr
  obtain ⟨u⟩ := hne
  have hr := hφ.manifoldMorseIndex_le_of_nonempty_morseContinuationSpace h₀ h₁ hf₀ ⟨u⟩
  have hpr' : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ r := by omega
  -- The augmentation of a `0`-chain on a point is its coefficient at that point.
  have hsingle : NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) =
      Finsupp.single u (NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) u) := by
    ext v
    rw [Subsingleton.elim v u, Finsupp.single_eq_same]
  rw [NormalizedCubicalChain.augment_eq_sum_zeroEquiv, hsingle,
    Finsupp.sum_single_index rfl, hT p hp r hpr' u, pairSign_of_morseIndex_eq_zero hp,
    𝔬₀.augmentationSign_of_morseIndex_eq_zero hp,
    𝔬₁.augmentationSign_of_morseIndex_eq_zero (hpr'.symm.trans hp)]

/-- **The degree-zero condition from orientations.** Let `T` be a continuation chain system along
the identity of `M`, with coefficients in any commutative ring, whose `0`-chains from the critical
points of index `0` give every configuration the sign of its end for the orientations `𝔬₀` and
`𝔬₁`. Let `Γ₀` and `Γ₁` be cell chain systems on the Latour cells of `f₀` and `f₁` whose chains at
the critical points of index `0`, which are points, have the augmentation signs of `𝔬₀` and `𝔬₁`
as augmentations. Then at every critical point `x` of index `0` of `f₀` the chain of the Latour
cell of `x` has the augmentation `∑ r, ε(T(x, r)) ε(Γ₁(r))`. This is the hypothesis on
augmentations of the functoriality of DG Morse direct maps over an arbitrary ring
(`IsMorseSmale.homologyMap_dgMorseComplexDirectHom_eq_of_augment_eq`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). -/
theorem augment_chain_eq_sum_augment_mul_of_pairSign
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E) f₁)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
        (v : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
            (v.val.1.val.1 : M) : R))
    (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
    (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)
    (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
    (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
    {x : criticalPoints 𝓘(ℝ, E) f₀} (hx : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0) :
    NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
      ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
        NormalizedCubicalChain.augment _ R (Γ₁.chain r 0) := by
  have hφ : IsMorseSmaleMap hX₀ hX₁ (ContinuousMap.id M) := isMorseSmaleMap_id_iff.2 h
  -- Only the minimum `r₀` of `f₁` to which `x` flows contributes.
  obtain ⟨r₀, hr₀, -⟩ :=
    hφ.existsUnique_nonempty_morseContinuationSpace_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
      (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hx
  have hxr₀ : (x : M) ∈ hX₁.flow.stableSet r₀ :=
    (hφ.nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀ hx).1 hr₀
  have hr := hφ.manifoldMorseIndex_le_of_nonempty_morseContinuationSpace h₀ h₁ hf₀ hr₀
  rw [hφ.sum_augment_chain_mul_eq_of_mem_stableSet h₀ h₁ hf₀ hc₀ hc₁ T hx hxr₀,
    augment_chain_eq_augmentationSign_mul_of_pairSign h h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT hx hxr₀,
    hΓ₀ x hx, hΓ₁ r₀ (by omega), Int.cast_mul, mul_assoc, 𝔬₁.augmentationSign_mul_self (by omega),
    mul_one]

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
  IsMorseSmale.homologyMap_dgMorseComplexDirectHom_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
    hdense₁ hθ₀ hθ hθφ g hg H Tm₀ T K Γ₀ Γ₁ hε₀ hε₁ hθφ H' Tm₀' T'
    (fun _ hx ↦ augment_chain_eq_sum_augment_mul_of_pairSign h h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT Γ₀ Γ₁ hΓ₀ hΓ₁
      hx)
    (fun _ hx ↦ augment_chain_eq_sum_augment_mul_of_pairSign h h₀ h₁ hf₀ T' 𝔬₀ 𝔬₁ hT' Γ₀ Γ₁ hΓ₀
      hΓ₁ hx) 𝓕 n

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
  -- The minimum `x` flows to itself.
  have hxx : (x : M) ∈ hX.flow.stableSet x := hX.mem_stableSet_self x.property
  rw [hφ.sum_augment_chain_mul_eq_of_mem_stableSet h h hf hc hc T hx hxx,
    hp.augment_chain_eq_augmentationSign_mul_of_pairSign h h hf T 𝔬 𝔬 hT hx hxx, Int.cast_mul,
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
