/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftedConjugate
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.Signed
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.TotalSpace
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr

/-!
# DG Morse Umkehr maps depend only on the based map

Let `M` and `M'` be compact boundaryless manifolds of dimensions `n` and `n'`, carrying Morse
functions `f₀` and `f₁` with Morse–Smale adapted pseudo-gradients, twisting chain systems `S₀` and
`S₁` and maps `θ₀ : M → Y₀` and `θ : M' → Y` collapsing the critical points to `x₀` and `y₀`, and
let `g : (Y₀, x₀) → (Y, y₀)` be a based map. The DG Morse cochain pullback
`φ^* : C^*(M'; 𝓕) → C^*(M; g^* 𝓕)` (`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainPullbackHom`)
and the Umkehr map `φ_! = D_M⁻¹ ∘ φ^* ∘ D_{M'}` of Barraud, Damian, Humilière and Oancea
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`) are built from a map `φ : M → M'`, a
homotopy `H` from `g ∘ θ₀` to `θ ∘ φ`, a marked homotopy `Tm` of `S₀` and a continuation chain
system `T` along `φ`. This file shows that they depend on none of these choices, only on `g`: for a
second choice `φ'`, `H'`, `Tm'`, `T'`,

* the two cochain pullbacks are chain homotopic
  (`IsMorseSmale.nonempty_homotopy_dgMorseCochainPullbackHom_of_augment_eq`), hence equal on DG
  Morse cohomology (`IsMorseSmale.homologyMap_dgMorseCochainPullbackHom_eq_of_augment_eq`);
* the two Umkehr maps are chain homotopic
  (`IsMorseSmale.nonempty_homotopy_dgMorseComplexUmkehrHom_of_augment_eq`), hence equal on DG Morse
  homology (`IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_eq_of_augment_eq`).

No homotopy from `φ` to `φ'` is taken as input. When `φ'` is homotopic to `φ`, a homotopy `H'` is
obtained by following `H` with the image under `θ` of the homotopy from `φ` to `φ'`, so homotopic
maps have the same Umkehr map. This differs from
`TauCeti.IsAdaptedPseudoGradient.homologyMap_dgMorseComplexUmkehrHom_eq`, which compares two
continuation chain systems along the same `φ`, with the same `H` and `Tm`, joined by a given
parametrized chain system, and has no hypothesis on Brown models.

The hypotheses are those of the corresponding statement for direct maps
(`IsMorseSmale.homologyMap_dgMorseComplexDirectHom_eq_of_augment_eq`): the DG Morse complexes of
`f₀` and `f₁` with coefficients in the loop chains are Brown models, through cell chain systems `Γ₀`
and `Γ₁` on the Latour cells, and for both continuation chain systems `T`, at every critical point
`x` of index `0` of `f₀`, the chain of the Latour cell of `x` has the augmentation
`∑ r, ε(T(x, r)) ε(Γ₁(r))`. The condition on augmentations holds over a ring whose only unit is `1`,
as `ZMod 2`, for Morse–Smale maps and chains of fundamental classes, and over any commutative ring,
`ℤ` included, for Morse–Smale maps, continuation chain systems signed at the minima and cell chain
systems with the augmentation signs at the minima. The conclusions in homology are restated in these
two forms.

The cochain pullback is the continuation map of the transpose of the direct cocycle, and
transposition acts on cocycles, not on maps, so the statement for direct maps in homology does not
suffice. Instead the Brown models join the two direct cocycles by a parametrized cocycle
(`TauCeti.BrownModel.nonempty_rowFiniteParametrizedCocycle_of_augmentation_eq`). Its transpose,
carried back by the reversal of loops, joins the two cochain cocycles, and the homotopy it gives
between the cochain pullbacks is conjugated by the chain-level Poincaré dualities
(`Homotopy.shiftedConjugate`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`, over any coefficient ring:

* `nonempty_parametrizedCocycle_morseDirectCocycle_of_augment_eq`,
  `nonempty_parametrizedCocycle_morseDirectCochainCocycle_of_augment_eq`: the continuation cocycles
  of the two direct maps, and those of the two cochain pullbacks, are joined by parametrized
  cocycles.
* `nonempty_homotopy_dgMorseCochainPullbackHom_of_augment_eq`,
  `homologyMap_dgMorseCochainPullbackHom_eq_of_augment_eq`: the cochain pullback depends only on
  `g`, up to chain homotopy and in cohomology.
* `nonempty_homotopy_dgMorseComplexUmkehrHom_of_augment_eq`,
  `homologyMap_dgMorseComplexUmkehrHom_eq_of_augment_eq`: the Umkehr map depends only on `g`, up to
  chain homotopy and in homology.

Over a coefficient ring whose only unit is `1`, for chains of fundamental classes:
`homologyMap_dgMorseCochainPullbackHom_eq_of_subsingleton_units` and
`homologyMap_dgMorseComplexUmkehrHom_eq_of_subsingleton_units`.

Over any coefficient ring, for continuation chain systems signed at the minima:
`homologyMap_dgMorseCochainPullbackHom_eq_of_augmentationSign` and
`homologyMap_dgMorseComplexUmkehrHom_eq_of_augmentationSign`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 7, 9 and 10.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

universe uM

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type} [Countable ι]
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {φ φ' : C(M, M')}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθφ' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ' x) = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀)
  (H : (g.comp θ₀).Homotopy (θ.comp φ)) (H' : (g.comp θ₀).Homotopy (θ.comp φ'))
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm Tm' : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ' hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ' hX₁ hf₁ hc₁ x y z) S₀ S₁)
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
  {μT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
  {μT' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ' hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ' hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
  {μ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀,
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseLatourCell c₀ x))
      (hX₀.morseLatourCellBoundary c₀ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ).toNat}
  {μ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁,
    ((TopPair.ofSubset (X := TopCat.of (hX₁.morseLatourCell c₁ x))
      (hX₁.morseLatourCellBoundary c₁ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ).toNat}

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The direct cocycles of two maps over the same based map are joined by a parametrized cocycle,
over any ring.** Let the DG Morse complexes of `f₀` and `f₁` with coefficients in the loop chains be
Brown models, through cell chain systems `Γ₀` and `Γ₁` on the Latour cells. Let `T` and `T'` be
continuation chain systems along `φ` and `φ'`, such that at every critical point `x` of index `0` of
`f₀` the chain of the Latour cell of `x` has the augmentation `∑ r, ε(T(x, r)) ε(Γ₁(r))`, and
likewise for `T'`. Then the continuation cocycles of the direct maps along `φ` and `φ'`, for the
same based map `g` and any homotopies `H`, `H'` and marked homotopies `Tm`, `Tm'`, are joined by a
parametrized cocycle. Unlike the equality of the direct maps in homology
(`homologyMap_dgMorseComplexDirectHom_eq_of_augment_eq`), this can be transposed. -/
theorem nonempty_parametrizedCocycle_morseDirectCocycle_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0)) :
    Nonempty (ParametrizedCocycle
      (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T)
      (hX₀.morseDirectCocycle φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ' hθ g hg H'
        Tm' T')) := by
  obtain ⟨η⟩ := (hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀
    hε₀).nonempty_rowFiniteParametrizedCocycle_of_augmentation_eq
    (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁)
    (hX₀.morseBrownModelDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
      Tm T K Γ₀ Γ₁ hε₀ hε₁)
    (hX₀.morseBrownModelDirectCocycle φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ' hθ g hg
      H' Tm' T' K Γ₀ Γ₁ hε₀ hε₁)
    fun x hx ↦ (augmentation_morseBrownModel_comparison_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁ hnorm x hx).symm.trans
      (augmentation_morseBrownModel_comparison_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ' hθ g hg H' Tm' T' K Γ₀ Γ₁ hε₀ hε₁ hnorm' x hx)
  refine ⟨ParametrizedCocycle.ofRowFinite η (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    (fun x y ↦ ?_)⟩
  · rw [morseBrownModel_cocycle, RowFiniteTwistingCocycle.map_m_apply,
      TwistingCocycle.toRowFinite_m, ← map_loopChainMap_barraudCorneaCocycle,
      TwistingCocycle.map_m]
  · rw [morseBrownModel_cocycle, TwistingCocycle.toRowFinite_m]
  · rw [morseBrownModelDirectCocycle_ν, rowFiniteMorseDirectCocycle_ν]
  · rw [morseBrownModelDirectCocycle_ν, rowFiniteMorseDirectCocycle_ν]

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The cochain cocycles of two maps over the same based map are joined by a parametrized cocycle,
over any ring.** Under the hypotheses of
`nonempty_parametrizedCocycle_morseDirectCocycle_of_augment_eq`, the continuation cocycles of the
cochain pullbacks along `φ` and `φ'` are joined by a parametrized cocycle: the transpose, carried
back by the reversal of loops, of one joining the direct cocycles. -/
theorem nonempty_parametrizedCocycle_morseDirectCochainCocycle_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0)) :
    Nonempty (ParametrizedCocycle
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T)
      (hX₀.morseDirectCochainCocycle φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ' hθ g hg
        H' Tm' T')) := by
  obtain ⟨η⟩ := nonempty_parametrizedCocycle_morseDirectCocycle_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ hθ₀ hθ hθφ hθφ' g hg H H' Tm Tm' T T' K Γ₀ Γ₁ hε₀ hε₁ hnorm hnorm'
  exact ⟨((η.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)).map
    (loopChainOpReversal Y y₀ R)).copy (barraudCorneaCochainCocycle_def ..).symm
      (by rw [map_loopChainMap_barraudCorneaCochainCocycle, barraudCorneaCochainCocycle_def])
      (congr_fun₂ (morseDirectCochainCocycle_ν_eq_map_transpose ..).symm)
      (congr_fun₂ (morseDirectCochainCocycle_ν_eq_map_transpose ..).symm)⟩

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse cochain pullback depends only on the based map `g`, up to chain homotopy, over
any ring.** Let the DG Morse complexes of `f₀` and `f₁` with coefficients in the loop chains be
Brown models, through cell chain systems `Γ₀` and `Γ₁` on the Latour cells. Two cochain pullbacks
along the same based map `g`, built from maps `φ` and `φ'`, homotopies `H` and `H'` comparing the
collapse maps, marked homotopies `Tm` and `Tm'`, and continuation chain systems `T` and `T'`, are
chain homotopic, with coefficients in every DG local system `𝓕` on `(Y, y₀)`, as soon as at every
critical point `x` of index `0` of `f₀` the chain of the Latour cell of `x` has the augmentation
`∑ r, ε(T(x, r)) ε(Γ₁(r))`, and likewise for `T'`. -/
theorem nonempty_homotopy_dgMorseCochainPullbackHom_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T 𝓕)
      (hX₀.dgMorseCochainPullbackHom φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ' hθ g hg H' Tm' T' 𝓕)) := by
  obtain ⟨η⟩ := nonempty_parametrizedCocycle_morseDirectCochainCocycle_of_augment_eq h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ hθφ hθφ' g hg H H' Tm Tm' T T' K Γ₀ Γ₁ hε₀ hε₁ hnorm hnorm'
  rw [dgMorseCochainPullbackHom_def, dgMorseCochainPullbackHom_def]
  exact ⟨((η.homotopy 𝓕.isDGRightModule).compRight _).symm⟩

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse cochain pullback in cohomology depends only on the based map `g`, over any
ring.** Under the hypotheses of `nonempty_homotopy_dgMorseCochainPullbackHom_of_augment_eq`, the
cochain pullbacks built from `φ`, `H`, `Tm`, `T` and from `φ'`, `H'`, `Tm'`, `T'` agree in every
degree of DG Morse cohomology. -/
theorem homologyMap_dgMorseCochainPullbackHom_eq_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T 𝓕) n =
      homologyMap (hX₀.dgMorseCochainPullbackHom φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ' hθ g hg H' Tm' T' 𝓕) n :=
  (nonempty_homotopy_dgMorseCochainPullbackHom_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
    hθ₀ hθ hθφ hθφ' g hg H H' Tm Tm' T T' K Γ₀ Γ₁ hε₀ hε₁ hnorm hnorm' 𝓕).some.homologyMap_eq n

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse Umkehr map depends only on the based map `g`, up to chain homotopy, over any
ring.** Under the hypotheses of `nonempty_homotopy_dgMorseCochainPullbackHom_of_augment_eq`, the
Umkehr maps `φ_!` and `φ'_!` along the same based map `g`, built from `φ`, `H`, `Tm`, `T` and from
`φ'`, `H'`, `Tm'`, `T'`, are chain homotopic, with coefficients in every DG local system `𝓕` on
`(Y, y₀)`. -/
theorem nonempty_homotopy_dgMorseComplexUmkehrHom_of_augment_eq
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T 𝓕)
      (hX₀.dgMorseComplexUmkehrHom φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ' hθ g hg H' Tm' T' 𝓕)) := by
  obtain ⟨hP⟩ := nonempty_homotopy_dgMorseCochainPullbackHom_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ hθ₀ hθ hθφ hθφ' g hg H H' Tm Tm' T T' K Γ₀ Γ₁ hε₀ hε₁ hnorm hnorm' 𝓕
  rw [dgMorseComplexUmkehrHom_eq_shiftedConjugate, dgMorseComplexUmkehrHom_eq_shiftedConjugate]
  exact ⟨hP.shiftedConjugate _ _⟩

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse Umkehr map in homology depends only on the based map `g`, over any ring.** Under
the hypotheses of `nonempty_homotopy_dgMorseCochainPullbackHom_of_augment_eq`, the Umkehr maps `φ_!`
and `φ'_!` along the same based map `g` agree in every degree of DG Morse homology. In particular
homotopic maps `φ` and `φ'` have the same Umkehr map, `H'` being `H` followed by the image under `θ`
of a homotopy from `φ` to `φ'`. -/
theorem homologyMap_dgMorseComplexUmkehrHom_eq_of_augment_eq
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T 𝓕) k =
      homologyMap (hX₀.dgMorseComplexUmkehrHom φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ' hθ g hg H' Tm' T' 𝓕) k :=
  (nonempty_homotopy_dgMorseComplexUmkehrHom_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθ hθφ hθφ' g hg H H' Tm Tm' T T' K Γ₀ Γ₁ hε₀ hε₁ hnorm hnorm' 𝓕).some.homologyMap_eq k

/-! ### Chains of fundamental classes over a ring whose only unit is `1` -/

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse cochain pullback in cohomology depends only on the based map `g`.** Over a
coefficient ring whose only unit is `1`, such as `ZMod 2`, let the DG Morse complexes of `f₀` and
`f₁` with coefficients in the loop chains be Brown models, through cell chain systems `Γ₀` and `Γ₁`
on the Latour cells which represent classes fundamental at the minima. Two cochain pullbacks along
the same based map `g`, built from Morse–Smale maps `φ` and `φ'` and continuation chain systems `T`
and `T'` representing fundamental classes of the continuation spaces, agree in every degree of DG
Morse cohomology. This is `homologyMap_dgMorseCochainPullbackHom_eq_of_augment_eq`, whose hypotheses
on augmentations hold for chains of fundamental classes over such a ring. -/
theorem homologyMap_dgMorseCochainPullbackHom_eq_of_subsingleton_units [Subsingleton Rˣ]
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hφ' : IsMorseSmaleMap hX₀ hX₁ φ')
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hT' : T'.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ' hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ' hX₁ hf₁ c₀ c₁ x y) μT')
    (hμT' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT' x y))
    (hμ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      IsFundamentalClassRel (μ₀ x))
    (hΓ₀ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseLatourCell c₀ x))
      (fun x ↦ hX₀.morseLatourCellBoundary c₀ x) Γ₀ μ₀)
    (hμ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      IsFundamentalClassRel (μ₁ x))
    (hΓ₁ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseLatourCell c₁ x))
      (fun x ↦ hX₁.morseLatourCellBoundary c₁ x) Γ₁ μ₁)
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T 𝓕) n =
      homologyMap (hX₀.dgMorseCochainPullbackHom φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ' hθ g hg H' Tm' T' 𝓕) n :=
  homologyMap_dgMorseCochainPullbackHom_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθ hθφ hθφ' g hg H H' Tm Tm' T T' K Γ₀ Γ₁ hε₀ hε₁
    (fun _ ↦ hφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T Γ₀ Γ₁ hT
      hμT hμ₀ hΓ₀ hμ₁ hΓ₁)
    (fun _ ↦ hφ'.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T' Γ₀ Γ₁
      hT' hμT' hμ₀ hΓ₀ hμ₁ hΓ₁) 𝓕 n

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse Umkehr map in homology depends only on the based map `g`.** Under the hypotheses
of `homologyMap_dgMorseCochainPullbackHom_eq_of_subsingleton_units` (a coefficient ring whose only
unit is `1`, Morse–Smale maps and chains of fundamental classes), the Umkehr maps `φ_!` and `φ'_!`
along the same based map `g` agree in every degree of DG Morse homology. -/
theorem homologyMap_dgMorseComplexUmkehrHom_eq_of_subsingleton_units [Subsingleton Rˣ]
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hφ' : IsMorseSmaleMap hX₀ hX₁ φ')
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hT' : T'.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ' hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ' hX₁ hf₁ c₀ c₁ x y) μT')
    (hμT' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT' x y))
    (hμ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      IsFundamentalClassRel (μ₀ x))
    (hΓ₀ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseLatourCell c₀ x))
      (fun x ↦ hX₀.morseLatourCellBoundary c₀ x) Γ₀ μ₀)
    (hμ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      IsFundamentalClassRel (μ₁ x))
    (hΓ₁ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseLatourCell c₁ x))
      (fun x ↦ hX₁.morseLatourCellBoundary c₁ x) Γ₁ μ₁)
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T 𝓕) k =
      homologyMap (hX₀.dgMorseComplexUmkehrHom φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ' hθ g hg H' Tm' T' 𝓕) k :=
  homologyMap_dgMorseComplexUmkehrHom_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ
    hθφ hθφ' g hg H H' Tm Tm' T T' K Γ₀ Γ₁ hε₀ hε₁
    (fun _ ↦ hφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T Γ₀ Γ₁ hT
      hμT hμ₀ hΓ₀ hμ₁ hΓ₁)
    (fun _ ↦ hφ'.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T' Γ₀ Γ₁
      hT' hμT' hμ₀ hΓ₀ hμ₁ hΓ₁) 𝓕 k

/-! ### Continuation chain systems signed at the minima, over any ring -/

section AugmentationSign

variable (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse cochain pullback in cohomology depends only on the based map `g`, for
continuation chain systems signed at the minima, over any ring.** Let the DG Morse complexes of `f₀`
and `f₁` with coefficients in the loop chains be Brown models, through cell chain systems `Γ₀` and
`Γ₁` on the Latour cells whose chains at the critical points of index `0` have the augmentation
signs of the orientations `𝔬₀` and `𝔬₁` as augmentations. Two cochain pullbacks along the same based
map `g`, built from Morse–Smale maps `φ` and `φ'` and continuation chain systems `T` and `T'` whose
`0`-chains from the critical points of index `0` give every configuration the product of the
augmentation signs of its ends, agree in every degree of DG Morse cohomology. This applies over `ℤ`,
where `homologyMap_dgMorseCochainPullbackHom_eq_of_subsingleton_units` does not. -/
theorem homologyMap_dgMorseCochainPullbackHom_eq_of_augmentationSign
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hφ' : IsMorseSmaleMap hX₀ hX₁ φ')
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
    (hT' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ' hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T'.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
    (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
    (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T 𝓕) n =
      homologyMap (hX₀.dgMorseCochainPullbackHom φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ' hθ g hg H' Tm' T' 𝓕) n :=
  homologyMap_dgMorseCochainPullbackHom_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθ hθφ hθφ' g hg H H' Tm Tm' T T' K Γ₀ Γ₁ hε₀ hε₁
    (fun _ hx ↦ hφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT Γ₀ Γ₁
      hΓ₀ hΓ₁ hx)
    (fun _ hx ↦ hφ'.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₁ hf₀ T' 𝔬₀ 𝔬₁ hT' Γ₀
      Γ₁ hΓ₀ hΓ₁ hx) 𝓕 n

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse Umkehr map in homology depends only on the based map `g`, for continuation chain
systems signed at the minima, over any ring.** Under the hypotheses of
`homologyMap_dgMorseCochainPullbackHom_eq_of_augmentationSign`, the Umkehr maps `φ_!` and `φ'_!`
along the same based map `g` agree in every degree of DG Morse homology. This applies over `ℤ`,
where `homologyMap_dgMorseComplexUmkehrHom_eq_of_subsingleton_units` does not. -/
theorem homologyMap_dgMorseComplexUmkehrHom_eq_of_augmentationSign
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hφ' : IsMorseSmaleMap hX₀ hX₁ φ')
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
    (hT' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ' hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T'.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
    (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
    (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T 𝓕) k =
      homologyMap (hX₀.dgMorseComplexUmkehrHom φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ' hθ g hg H' Tm' T' 𝓕) k :=
  homologyMap_dgMorseComplexUmkehrHom_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ
    hθφ hθφ' g hg H H' Tm Tm' T T' K Γ₀ Γ₁ hε₀ hε₁
    (fun _ hx ↦ hφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT Γ₀ Γ₁
      hΓ₀ hΓ₁ hx)
    (fun _ hx ↦ hφ'.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₁ hf₀ T' 𝔬₀ 𝔬₁ hT' Γ₀
      Γ₁ hΓ₀ hΓ₁ hx) 𝓕 k

end AugmentationSign

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
