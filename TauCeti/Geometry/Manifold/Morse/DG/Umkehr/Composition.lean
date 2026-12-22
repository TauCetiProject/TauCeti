/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftedConjugate
public import TauCeti.AlgebraicTopology.DGLocalSystem.TwistedPullback
public import TauCeti.CategoryTheory.Shift.Conjugate
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.Signed
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.TotalSpace
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr

/-!
# The composition law of DG Morse cochain pullbacks and Umkehr maps

Let `φ : M → M'` and `ψ : M' → M''` be Morse–Smale maps between compact boundaryless manifolds of
dimensions `n`, `n'` and `n''`, carrying Morse functions `f₀`, `f₁`, `f₂` with Morse–Smale adapted
pseudo-gradients, twisting chain systems `S₀`, `S₁`, `S₂` and evaluations into the Moore loops of
`(Y₀, x₀)`, `(Y, y₀)` and `(Y₂, z₀)`, and let `g : (Y₀, x₀) → (Y, y₀)` and `g' : (Y, y₀) → (Y₂, z₀)`
be based maps with homotopies comparing the collapse maps. Continuation chain systems along `φ`,
`ψ` and `ψ ∘ φ` give the cochain pullbacks `φ^*`, `ψ^*` and `(ψ ∘ φ)^*`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainPullbackHom`) and the Umkehr maps `φ_!`, `ψ_!`
and `(ψ ∘ φ)_!` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`). This file proves the
composition law of Barraud, Damian, Humilière and Oancea for them, read through the identification
`(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp`:

* `(ψ ∘ φ)^*` is chain homotopic to `φ^* ∘ ψ^*`
  (`IsMorseSmale.nonempty_homotopy_dgMorseCochainPullbackHom_comp_of_augment_eq`), hence equal to
  it on DG Morse cohomology
  (`IsMorseSmale.homologyMap_dgMorseCochainPullbackHom_comp_of_augment_eq`);
* `(ψ ∘ φ)_!` is chain homotopic to `φ_! ∘ ψ_!`, after identifying the shift by `n'' - n` with
  the shift by `n' - n` followed by the shift by `n'' - n'`
  (`IsMorseSmale.nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq`), hence
  `(ψ ∘ φ)_! = φ_! ∘ ψ_!` on DG Morse homology
  (`IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_comp_of_augment_eq`).

The hypotheses are those of the composition law of direct maps over an arbitrary coefficient ring
(`homologyMap_dgMorseComplexDirectMap_comp_of_augment_eq`, in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`): each DG Morse complex with coefficients in the
loop chains is a Brown model, through a cell chain system `Γ` on the Latour cells, and for each of
the three continuation chain systems `T`, at every critical point `x` of index `0` of the source the
chain of the Latour cell of `x` has the augmentation `∑ r, ε(T(x, r)) ε(Γ(r))` of the chains of the
continuation spaces from `x` followed by the chains of the Latour cells of the target. Over a
coefficient ring whose only unit is `1`, as `ZMod 2`, this holds when the continuation chain systems
represent fundamental classes of the continuation spaces and the cell chain systems classes
fundamental at the minima, which gives the composition law in that form
(`IsMorseSmale.homologyMap_dgMorseCochainPullbackHom_comp`,
`IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_comp`). Over `ℤ` it is a compatibility of the
signs of the points that the chains at the minima represent. It holds over any commutative ring,
`ℤ` included, when the cell chain systems have at the minima the augmentation signs of
orientations `𝔬` of the unstable manifolds as augmentations, and the continuation chain systems are
*signed at the minima*: their `0`-chains from the critical points of index `0` give every
configuration the product of the augmentation signs of its ends
(`IsMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_augmentationSign`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`).
This gives the composition law over any ring in that form
(`IsMorseSmale.homologyMap_dgMorseCochainPullbackHom_comp_of_augmentationSign`,
`IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_comp_of_augmentationSign`), as for direct maps
(`IsMorseSmale.homologyMap_dgMorseComplexDirectMap_comp_of_augmentationSign`).

The argument is the one for the identity law over any coefficient ring (in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
`nonempty_homotopy_dgMorseCochainPullbackHom_id_of_augment_eq` and
`homologyMap_dgMorseComplexUmkehrHom_id_of_augment_eq`). The cochain
pullback is the continuation map of the transpose of the direct cocycle, and transposition acts on
cocycles, not on maps, so a statement about direct maps in homology does not suffice. Instead the
Brown models join the direct cocycle of `ψ ∘ φ` to the composite of the direct cocycles of `φ` and
`ψ` by a parametrized cocycle
(`TauCeti.BrownModel.exists_rowFiniteParametrizedCocycle_comp_of_augmentation_eq`). Its transpose,
carried back by the reversal of loops, joins the cochain cocycle of `ψ ∘ φ` to the composite of the
cochain cocycles in the opposite order (`TauCeti.ContinuationCocycle.transpose_comp`), and its
homotopy joins the cochain pullbacks, once the identifications of restricted coefficients along
`g'` and `g` are compared with the one along `g' ∘ g` (in the namespace
`TauCeti.ContinuationCocycle`,
`continuationHom_ofEq_comp_twistedCochainComplexRestrictScalarsObjIso_inv_comp_inv`).
Conjugating by the chain-level Poincaré dualities, whose naturality in the coefficients moves the
identification `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` past the duality of `M`, and using the associativity of
the shift isomorphisms (`CategoryTheory.Iso.shiftedConjugate_comp_shift_map`,
`CategoryTheory.Iso.shiftedConjugate_comp_shift_shiftedConjugate`), gives the Umkehr statement.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`, over any coefficient ring:

* `nonempty_homotopy_dgMorseCochainPullbackHom_comp_of_augment_eq`,
  `homologyMap_dgMorseCochainPullbackHom_comp_of_augment_eq`: the cochain pullback of a composite
  is the composite of the cochain pullbacks, up to chain homotopy and in cohomology.
* `nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq`,
  `homologyMap_dgMorseComplexUmkehrHom_comp_of_augment_eq`: the Umkehr map of a composite is the
  composite of the Umkehr maps, up to chain homotopy and in homology.

Over a coefficient ring whose only unit is `1`, for Morse–Smale maps and chains of fundamental
classes: `homologyMap_dgMorseCochainPullbackHom_comp`,
`nonempty_homotopy_dgMorseComplexUmkehrHom_comp` and `homologyMap_dgMorseComplexUmkehrHom_comp`.

Over any coefficient ring, for Morse–Smale maps, continuation chain systems signed at the minima
and cell chain systems with the augmentation signs at the minima:
`homologyMap_dgMorseCochainPullbackHom_comp_of_augmentationSign`,
`nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augmentationSign` and
`homologyMap_dgMorseComplexUmkehrHom_comp_of_augmentationSign`.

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

variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {M'' : Type} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℝ, E'') ∞ M'']
  [CompactSpace M''] [T2Space M'']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {f₂ : M'' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {X₂ : (x : M'') → TangentSpace 𝓘(ℝ, E'') x}
  {ι : Type} [Countable ι]
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {φ : C(M, M')} {ψ : C(M', M'')}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hf₂ : IsMorse 𝓘(ℝ, E'') f₂)
  {c₀ c₁ c₂ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hc₂ : ∀ i (x : criticalPoints 𝓘(ℝ, E'') f₂), c₂ i ≠ f₂ x)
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
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E'') f₂)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [DecidableEq (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  {S₂ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦
    (manifoldMorseIndex 𝓘(ℝ, E'') f₂ x : ℤ)) (hX₂.morseBrokenTrajectorySpaceComp hc₂) R}
  (Tm₀ : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (Tm₁ : S₁.MarkedHomotopy
    (hX₁.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hc₁))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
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
  {μT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
  {μT' : ∀ (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂),
    ((TopPair.ofSubset (X := TopCat.of (hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y))
      (hX₁.morseContinuationSpaceBoundary ψ hX₂ hf₂ c₁ c₂ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E'') f₂ y).toNat}
  {μT'' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂),
    ((TopPair.ofSubset
      (X := TopCat.of (hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y))
      (hX₀.morseContinuationSpaceBoundary (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y)).cubicalChainComplex
        R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E'') f₂ y).toNat}
  {μ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀,
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseLatourCell c₀ x))
      (hX₀.morseLatourCellBoundary c₀ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ).toNat}
  {μ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁,
    ((TopPair.ofSubset (X := TopCat.of (hX₁.morseLatourCell c₁ x))
      (hX₁.morseLatourCellBoundary c₁ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ).toNat}
  {μ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂,
    ((TopPair.ofSubset (X := TopCat.of (hX₂.morseLatourCell c₂ x))
      (hX₂.morseLatourCellBoundary c₂ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ x : ℤ).toNat}

/-- Lifts of `g`, `g'` and `g' ∘ g` between Brown models which preserve the augmentations of the
generators of index zero: the lift of `g' ∘ g` is joined by a parametrized cocycle to a lift with
the rows of the composite lift. The cocycles of the Brown models are given up to equations
`𝓜ᵢ.cocycle = mᵢ`. -/
private theorem exists_rowFiniteParametrizedCocycle_comp_of_cocycle_eq {P Q W : Type}
    {ind : P → ℤ} {indQ : Q → ℤ} {indW : W → ℤ}
    (𝓜₀ : BrownModel Y₀ x₀ K R P ind) (𝓜₁ : BrownModel Y y₀ K R Q indQ)
    (𝓜₂ : BrownModel Y₂ z₀ K R W indW)
    {m₀ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y₀ x₀ R)
      (cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R) P ind}
    {m₁ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) Q indQ}
    {m₂ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y₂ z₀ R)
      (cubicalChainGrading (MooreLoopSpace Y₂ z₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y₂ z₀) R) W indW}
    (hm₀ : 𝓜₀.cocycle = m₀) (hm₁ : 𝓜₁.cocycle = m₁) (hm₂ : 𝓜₂.cocycle = m₂)
    (νφ : RowFiniteContinuationCocycle (m₀.map (loopChainMap R g hg)) m₁)
    (νψ : RowFiniteContinuationCocycle (m₁.map (loopChainMap R g' hg')) m₂)
    (ν : RowFiniteContinuationCocycle
      (m₀.map (loopChainMap R (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']))) m₂)
    (hεφ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R (𝓜₀.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y y₀ R) 𝓜₁.comparison (νφ.ν x)))
    (hεψ : ∀ y, indQ y = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R (𝓜₁.comparison y) =
        cubicalChainModuleAugmentation (MoorePathFrom Y₂ z₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R) 𝓜₂.comparison (νψ.ν y)))
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R (𝓜₀.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom Y₂ z₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R) 𝓜₂.comparison (ν.ν x))) :
    ∃ ν' : RowFiniteContinuationCocycle
        (m₀.map (loopChainMap R (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']))) m₂,
      ν'.ν = ((νφ.map (loopChainMap R g' hg')).comp νψ (loopChain_isDGAlgebra Y₂ z₀ R)).ν ∧
        Nonempty (RowFiniteParametrizedCocycle ν ν') := by
  subst hm₀ hm₁ hm₂
  exact 𝓜₀.exists_rowFiniteParametrizedCocycle_comp_of_augmentation_eq 𝓜₁ 𝓜₂ νφ νψ ν hεφ hεψ hε

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The Barraud–Cornea cocycle of `S₀` for `(g' ∘ g) ∘ θ₀` is the image of the one for `g ∘ θ₀`
under `C_*(Ωg')`. -/
private theorem barraudCorneaCocycle_comp_comp_eq_map :
    hX₀.barraudCorneaCocycle hf₀ hdense₀ (θ := (g'.comp g).comp θ₀)
        (comp_apply_criticalPoints_eq hθ₀ (g'.comp g)
          (by rw [ContinuousMap.comp_apply, hg, hg'])) hc₀ S₀ =
      (hX₀.barraudCorneaCocycle hf₀ hdense₀ (θ := g.comp θ₀)
        (comp_apply_criticalPoints_eq hθ₀ g hg) hc₀ S₀).map (loopChainMap R g' hg') := by
  rw [map_loopChainMap_barraudCorneaCocycle]

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The image of the Barraud–Cornea cochain cocycle of `S₀` along `C_*(Ω(g' ∘ g))` is its image
along `C_*(Ωg)`, then along `C_*(Ωg')`. -/
private theorem barraudCorneaCochainCocycle_map_comp :
    (hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map
        (loopChainMap R (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg'])) =
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map (loopChainMap R g hg)).map
        (loopChainMap R g' hg') := by
  rw [TwistingCocycle.map_map, loopChainMap_comp]

/-- The composite of the direct cocycles along `φ` and `g` and along `ψ` and `g'`, a continuation
cocycle from the Barraud–Cornea cocycle of `S₀` for `(g' ∘ g) ∘ θ₀` to that of `S₂` for `θ₂`: the
image of the first under `C_*(Ωg')`, followed by the second, read through the Kronecker
continuation cocycles of the equal Barraud–Cornea cocycles at the two junctions. -/
private noncomputable def morseDirectCocycleComp :
    ContinuationCocycle
      (hX₀.barraudCorneaCocycle hf₀ hdense₀ (θ := (g'.comp g).comp θ₀)
        (comp_apply_criticalPoints_eq hθ₀ (g'.comp g)
          (by rw [ContinuousMap.comp_apply, hg, hg'])) hc₀ S₀)
      (hX₂.barraudCorneaCocycle hf₂ hdense₂ hθ₂ hc₂ S₂) :=
  (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y₂ z₀ R).map_one_eq_zero
    (barraudCorneaCocycle_comp_comp_eq_map hf₀ hc₀ hdense₀ hθ₀ g hg g' hg')).comp
      (loopChain_isDGAlgebra Y₂ z₀ R)
    (((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm₀
      T).map (loopChainMap R g' hg')).comp (loopChain_isDGAlgebra Y₂ z₀ R)
      ((ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y₂ z₀ R).map_one_eq_zero
        (hX₁.map_loopChainMap_barraudCorneaCocycle hf₁ hdense₁ hθ g' hg' hc₁ S₁)).comp
          (loopChain_isDGAlgebra Y₂ z₀ R)
        (hX₁.morseDirectCocycle ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H' Tm₁
          T')))

/-- The entries of the composite of the direct cocycles are the sums over the critical points `y`
of `f₁` of the images under `C_*(Ωg')` of the entries along `φ` times the entries along `ψ`. -/
private theorem morseDirectCocycleComp_ν (x : criticalPoints 𝓘(ℝ, E) f₀)
    (z : criticalPoints 𝓘(ℝ, E'') f₂) :
    (morseDirectCocycleComp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ
        hθψ g hg g' hg' H H' Tm₀ Tm₁ T T').ν x z =
      ∑ y, loopChainMap R g' hg' ((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθφ hθ g hg H Tm₀ T).ν x y) *
        (hX₁.morseDirectCocycle ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H' Tm₁
          T').ν y z := by
  simp only [morseDirectCocycleComp, ContinuationCocycle.comp_ν_apply, ContinuationCocycle.ofEq_ν,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ContinuationCocycle.map_ν]

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The direct cocycle of a composite is joined to the composite of the direct cocycles.** Under
the hypotheses of `homologyMap_dgMorseComplexDirectMap_comp_of_augment_eq`, the continuation
cocycle of the
direct map along `ψ ∘ φ` and `g' ∘ g` is joined by a parametrized cocycle to the composite of the
continuation cocycles of the direct maps along `φ`, `g` and along `ψ`, `g'`. -/
private theorem nonempty_parametrizedCocycle_morseDirectCocycle_comp
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnorm'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0)) :
    Nonempty (ParametrizedCocycle
      (hX₀.morseDirectCocycle (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ hθ₂
        (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'')
      (morseDirectCocycleComp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂
        hθφ hθψ g hg g' hg' H H' Tm₀ Tm₁ T T')) := by
  obtain ⟨ν', hν', ⟨η⟩⟩ := exists_rowFiniteParametrizedCocycle_comp_of_cocycle_eq g hg g' hg' K
    (hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀)
    (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁)
    (hX₂.morseBrownModel h₂ hf₂ hc₂ hdense₂ hθ₂ K Γ₂ hε₂)
    (morseBrownModel_cocycle ..) (morseBrownModel_cocycle ..) (morseBrownModel_cocycle ..)
    (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
      Tm₀ T)
    (hX₁.rowFiniteMorseDirectCocycle ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg'
      H' Tm₁ T')
    (hX₀.rowFiniteMorseDirectCocycle (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ
      hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'')
    (augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm₀ T K Γ₀ Γ₁ hε₀ hε₁
      hnorm)
    (augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq h₁ h₂ hf₁
      hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H' Tm₁ T' K Γ₁ Γ₂ hε₁ hε₂
      hnorm')
    (augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq h₀ h₂ hf₀
      hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ hθ₂ (g'.comp g)
      (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' K Γ₀ Γ₂ hε₀ hε₂
      hnorm'')
  refine ⟨ParametrizedCocycle.ofRowFinite η (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    (fun x z ↦ ?_)⟩
  · simp only [RowFiniteTwistingCocycle.map_m_apply, TwistingCocycle.toRowFinite_m,
      barraudCorneaCocycle_m, loopChainMap_cubicalChainSumMap]
    rw [hX₀.morseLoopEvaluation_comp hf₀ hdense₀ hθ₀ (g'.comp g)
      (by rw [ContinuousMap.comp_apply, hg, hg']), ContinuousMap.comp_assoc]
  · simp
  · exact rowFiniteMorseDirectCocycle_ν ..
  · rw [hν', RowFiniteContinuationCocycle.comp_ν, morseDirectCocycleComp_ν,
      Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp


include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The cochain cocycle of a composite is joined to the composite of the cochain cocycles.**
Under the hypotheses of `homologyMap_dgMorseComplexDirectMap_comp_of_augment_eq`, the composite of
the cochain
continuation cocycles along `ψ`, `g'` and along `φ`, `g`, the latter pushed forward along
`C_*(Ωg')`, is joined by a parametrized cocycle to the cochain continuation cocycle along
`ψ ∘ φ` and `g' ∘ g`: the transpose, carried back by the reversal of loops, of the parametrized
cocycle of `nonempty_parametrizedCocycle_morseDirectCocycle_comp`. -/
private theorem nonempty_parametrizedCocycle_morseDirectCochainCocycle_comp
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnorm'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0)) :
    Nonempty (ParametrizedCocycle
      ((hX₀.morseDirectCochainCocycle (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ
        hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'').comp
          (loopChain_isDGAlgebra Y₂ z₀ R)
        (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y₂ z₀ R).map_one_eq_zero
          (barraudCorneaCochainCocycle_map_comp hf₀ hc₀ hdense₀ hθ₀ g hg g' hg')))
      ((hX₁.morseDirectCochainCocycle ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg'
        H' Tm₁ T').comp (loopChain_isDGAlgebra Y₂ z₀ R)
        ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
          H Tm₀ T).map (loopChainMap R g' hg')))) := by
  obtain ⟨η⟩ := nonempty_parametrizedCocycle_morseDirectCocycle_comp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁
    hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀
    Γ₁ Γ₂ hε₀ hε₁ hε₂ hnorm hnorm' hnorm''
  refine ⟨((η.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y₂ z₀) R)).map
    (loopChainOpReversal Y₂ z₀ R)).copy ?_ ?_ (fun z x ↦ ?_) (fun z x ↦ ?_)⟩
  · exact (barraudCorneaCochainCocycle_def ..).symm
  · rw [map_loopChainMap_barraudCorneaCochainCocycle, map_loopChainMap_barraudCorneaCochainCocycle,
      barraudCorneaCochainCocycle_def]
  · rw [ContinuationCocycle.comp_ν_apply]
    simp only [ContinuationCocycle.ofEq_ν, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, morseDirectCochainCocycle_ν,
      ContinuationCocycle.map_ν, ContinuationCocycle.transpose_ν, map_zsmul_unit,
      loopChainOpReversal_op]
  · rw [morseDirectCocycleComp]
    simp only [ContinuationCocycle.transpose_comp, ContinuationCocycle.map_comp,
      ContinuationCocycle.comp_ν_apply, ContinuationCocycle.transpose_ofEq,
      ContinuationCocycle.map_ofEq, ContinuationCocycle.ofEq_ν, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun y _ ↦ congrArg₂ (· * ·) ?_ ?_
    · simp only [morseDirectCochainCocycle_ν, ContinuationCocycle.map_ν,
        ContinuationCocycle.transpose_ν, map_zsmul_unit, loopChainOpReversal_op]
    · -- The reversal of loops commutes with `C_*(Ωg')`.
      rw [ContinuationCocycle.map_ν, ContinuationCocycle.transpose_ν, ContinuationCocycle.map_ν,
        map_zsmul_unit, loopChainOpReversal_op, loopChainReversal_loopChainMap,
        GradedOpposite.unop_op, ContinuationCocycle.map_ν, morseDirectCochainCocycle_ν,
        map_zsmul_unit]

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
open ContinuationCocycle in
/-- **The DG Morse cochain pullback of a composite is the composite of the cochain pullbacks, up to
chain homotopy, over any ring.** Let the DG Morse complexes of `f₀`, `f₁` and `f₂` with
coefficients in the loop chains be Brown models, through cell chain systems `Γ₀`, `Γ₁` and `Γ₂` on
the Latour cells, and let `T`, `T'` and `T''` be continuation chain systems along `φ`, `ψ` and
`ψ ∘ φ`. Suppose that at every critical point `x` of index `0` of the source the chain of the
Latour cell of `x` has the augmentation `∑ r, ε(T(x, r)) ε(Γ(r))` of the chains of the
continuation spaces from `x` followed by the chains of the Latour cells of the target, for each of
the three. Then, for based maps
`g : (Y₀, x₀) → (Y, y₀)` and `g' : (Y, y₀) → (Y₂, z₀)` and any homotopies comparing the collapse
maps, the cochain pullback `(ψ ∘ φ)^*` along `ψ ∘ φ` and `g' ∘ g`, followed by the identification
`(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp`, is chain homotopic to the
cochain pullback `ψ^*` along `ψ` and `g'` followed by the cochain pullback `φ^*` along `φ` and `g`
with coefficients in `g'^* 𝓕`. -/
theorem nonempty_homotopy_dgMorseCochainPullbackHom_comp_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnorm'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (𝓕 : DGLocalSystem Y₂ z₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseCochainPullbackHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ
          hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕 ≫
        (hX₀.dgMorseCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
          ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕))
      (hX₁.dgMorseCochainPullbackHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg'
          H' Tm₁ T' 𝓕 ≫
        hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕))) := by
  obtain ⟨η⟩ := nonempty_parametrizedCocycle_morseDirectCochainCocycle_comp h₀ h₁ h₂ hf₀ hf₁ hf₂
    hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T'
    T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ hnorm hnorm' hnorm''
  -- Both sides are continuation maps followed by the identifications of restricted coefficients
  -- along `g'` and then along `g`.
  have e₁ := continuationHom_ofEq_comp_twistedCochainComplexRestrictScalarsObjIso_inv_comp_inv
    g hg g' hg' (hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀)
    (barraudCorneaCochainCocycle_map_comp hf₀ hc₀ hdense₀ hθ₀ g hg g' hg') 𝓕
  have e₂ := continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv
    (loopChainMap R g' hg') (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm₀ T) 𝓕
  -- The objects of the goal are DG Morse cochain complexes, those of `e₁` and `e₂` the twisted
  -- complexes they unfold to, so `rw` cannot rewrite across them, and the equations are pasted as
  -- terms.
  have hη := (η.homotopy 𝓕.isDGRightModule).symm.compRight
    ((((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map
      (loopChainMap R g hg)).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g' hg')
        𝓕).inv ≫
    ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀
      S₀).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg)
        ((DGLocalSystem.pullback R g' hg').obj 𝓕)).inv)
  refine ⟨(Homotopy.ofEq ?_).trans (hη.trans (Homotopy.ofEq ?_))⟩
  · rw [ContinuationCocycle.continuationHom_comp, Category.assoc, dgMorseCochainPullbackHom_def]
    exact (Category.assoc _ _ _).trans (whisker_eq _ e₁.symm)
  · rw [ContinuationCocycle.continuationHom_comp, dgMorseCochainPullbackHom_def,
      dgMorseCochainPullbackHom_def]
    exact (Category.assoc _ _ _).trans ((whisker_eq _ ((Category.assoc _ _ _).symm.trans
      ((eq_whisker e₂ _).trans (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm)

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The DG Morse cochain pullback of a composite is the composite of the cochain pullbacks in
cohomology, over any ring.** Under the hypotheses of
`nonempty_homotopy_dgMorseCochainPullbackHom_comp_of_augment_eq`, in every degree of DG Morse
cohomology, the cochain pullback along `ψ ∘ φ` and `g' ∘ g`, followed by the
identification `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp`, is the cochain
pullback along `ψ` and `g'` followed by the cochain pullback along `φ` and `g`. -/
theorem homologyMap_dgMorseCochainPullbackHom_comp_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnorm'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (𝓕 : DGLocalSystem Y₂ z₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseCochainPullbackHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
        hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕) n ≫
      homologyMap ((hX₀.dgMorseCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
        ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕)) n =
    homologyMap (hX₁.dgMorseCochainPullbackHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ
        hθ₂ g' hg' H' Tm₁ T' 𝓕) n ≫
      homologyMap (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕)) n := by
  exact (homologyMap_comp _ _ n).symm.trans
    (((nonempty_homotopy_dgMorseCochainPullbackHom_comp_of_augment_eq h₀
    h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H'
    H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ hnorm hnorm' hnorm''
    𝓕).some.homologyMap_eq n).trans (homologyMap_comp _ _ n))

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The DG Morse Umkehr map along a composite is homotopic to the composite of the Umkehr maps,
over any ring.** Under the hypotheses of
`nonempty_homotopy_dgMorseCochainPullbackHom_comp_of_augment_eq`, for manifolds `M`, `M'` and `M''`
of dimensions `n`, `n'` and `n''`, the Umkehr map `(ψ ∘ φ)_!` along `ψ ∘ φ` and `g' ∘ g`, followed
by the identification `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp` and the
identification of the shift by `n'' - n` with the shift by `n' - n` and then by `n'' - n'`, is chain
homotopic to the Umkehr map `ψ_!` along `ψ` and `g'` followed by the shifted Umkehr map `φ_!` along
`φ` and `g` with coefficients in `g'^* 𝓕`. -/
theorem nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
    [Fintype (criticalPoints 𝓘(ℝ, E'') (-f₂))]
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnorm'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (𝓕 : DGLocalSystem Y₂ z₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseComplexUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ hθ₂
          (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕 ≫
        (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
            ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
              Module.finrank ℝ E⟧' ≫
        (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
          ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E) (by abel)).hom.app _)
      (hX₁.dgMorseComplexUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H'
          Tm₁ T' 𝓕 ≫
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
            Module.finrank ℝ E'⟧')) := by
  obtain ⟨hP⟩ := nonempty_homotopy_dgMorseCochainPullbackHom_comp_of_augment_eq h₀ h₁ h₂ hf₀
    hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁
    T T' T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ hnorm hnorm' hnorm'' 𝓕
  rw [dgMorseComplexUmkehrHom_eq_shiftedConjugate (hθφ := hθψφ),
    dgMorseComplexUmkehrHom_eq_shiftedConjugate (hθφ := hθψ),
    dgMorseComplexUmkehrHom_eq_shiftedConjugate (hθφ := hθφ)]
  -- The naturality of the Poincaré duality of `M` moves the identification of coefficients past it;
  -- then both sides are the Poincaré duality of `M''`, a shifted cochain map and a common tail.
  exact ⟨(Homotopy.ofEq (Iso.shiftedConjugate_comp_shift_map_assoc _ _ _ _ _ _
    (hX₀.dgMorsePoincareDualityIso_inv_naturality hf₀ hdense₀ hθ₀ hc₀ S₀
      ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕)) _)).trans
    (((hP.shiftedConjugate _ _).compRight _).trans
      (Homotopy.ofEq (Iso.shiftedConjugate_comp_shift_shiftedConjugate _ _ _ _ _).symm))⟩

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The composition law of DG Morse Umkehr maps, over any ring.** Under the hypotheses of
`nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq`, for manifolds `M`, `M'` and
`M''` of dimensions `n`, `n'` and `n''`, in every degree of DG Morse homology, the Umkehr map
`(ψ ∘ φ)_!` along `ψ ∘ φ` and `g' ∘ g`, followed by the identification
`(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp` and the identification of the
shift by `n'' - n` with the shift by `n' - n` and then by `n'' - n'`, is the Umkehr map `ψ_!` along
`ψ` and `g'` followed by the Umkehr map `φ_!` along `φ` and `g` with coefficients in `g'^* 𝓕`:
`(ψ ∘ φ)_! = φ_! ∘ ψ_!`. -/
theorem homologyMap_dgMorseComplexUmkehrHom_comp_of_augment_eq
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
    [Fintype (criticalPoints 𝓘(ℝ, E'') (-f₂))]
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnorm'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (𝓕 : DGLocalSystem Y₂ z₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
        hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕 ≫
      (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
        ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
          Module.finrank ℝ E⟧' ≫
      (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
        ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
        ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E) (by abel)).hom.app _) k =
    homologyMap (hX₁.dgMorseComplexUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂
        g' hg' H' Tm₁ T' 𝓕 ≫
      (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm₀
        T ((DGLocalSystem.pullback R g' hg').obj 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
          Module.finrank ℝ E'⟧') k :=
  (nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂
    hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂
    hε₀ hε₁ hε₂ hnorm hnorm' hnorm'' 𝓕).some.homologyMap_eq k

/-! ### Chains of fundamental classes over a ring whose only unit is `1` -/

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The DG Morse cochain pullback of a composite is the composite of the cochain pullbacks in
cohomology.** Over a coefficient ring whose only unit is `1`, such as `ZMod 2`, let the DG Morse
complexes of `f₀`, `f₁` and `f₂` with coefficients in the loop chains be Brown models, through cell
chain systems on the Latour cells which represent classes fundamental at the minima, and let the
continuation chain systems `T`, `T'` and `T''` along the Morse–Smale maps `φ`, `ψ` and `ψ ∘ φ`
represent fundamental classes of the continuation spaces. Then, for based maps
`g : (Y₀, x₀) → (Y, y₀)` and `g' : (Y, y₀) → (Y₂, z₀)` and any homotopies comparing the collapse
maps, in every degree of DG Morse cohomology, the cochain pullback along `ψ ∘ φ` and `g' ∘ g`,
followed by the identification `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackComp`, is the cochain pullback along `ψ` and `g'` followed by the
cochain pullback along `φ` and `g`. This is
`homologyMap_dgMorseCochainPullbackHom_comp_of_augment_eq`, whose hypotheses on augmentations hold
for chains of fundamental classes over such a ring. -/
theorem homologyMap_dgMorseCochainPullbackHom_comp [Subsingleton Rˣ]
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
    (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hT' : T'.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y))
      (fun x y ↦ hX₁.morseContinuationSpaceBoundary ψ hX₂ hf₂ c₁ c₂ x y) μT')
    (hμT' : ∀ (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ x →
        IsFundamentalClassRel (μT' x y))
    (hT'' : T''.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y) μT'')
    (hμT'' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT'' x y))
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
    (hμ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ x = 0 →
      IsFundamentalClassRel (μ₂ x))
    (hΓ₂ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦ TopCat.of (hX₂.morseLatourCell c₂ x))
      (fun x ↦ hX₂.morseLatourCellBoundary c₂ x) Γ₂ μ₂)
    (𝓕 : DGLocalSystem Y₂ z₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseCochainPullbackHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
        hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕) n ≫
      homologyMap ((hX₀.dgMorseCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
        ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕)) n =
    homologyMap (hX₁.dgMorseCochainPullbackHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ
        hθ₂ g' hg' H' Tm₁ T' 𝓕) n ≫
      homologyMap (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕)) n :=
  homologyMap_dgMorseCochainPullbackHom_comp_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂
    hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂
    hε₀ hε₁ hε₂
    (fun _ ↦ hφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T Γ₀ Γ₁ hT
      hμT hμ₀ hΓ₀ hμ₁ hΓ₁)
    (fun _ ↦ hψ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₁ h₂ hf₁ hf₂ hc₁ hc₂ T' Γ₁ Γ₂
      hT' hμT' hμ₁ hΓ₁ hμ₂ hΓ₂)
    (fun _ ↦ hψφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₂ hf₀ hf₂ hc₀ hc₂ T'' Γ₀
      Γ₂ hT'' hμT'' hμ₀ hΓ₀ hμ₂ hΓ₂) 𝓕 n


include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The DG Morse Umkehr map along a composite is homotopic to the composite of the Umkehr maps.**
Under the hypotheses of `homologyMap_dgMorseCochainPullbackHom_comp` (a coefficient ring whose only
unit is `1`, Morse–Smale maps and chains of fundamental classes), the Umkehr map `(ψ ∘ φ)_!` along
`ψ ∘ φ` and `g' ∘ g`, read through the identification `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackComp` and of the shifts, is chain homotopic to the Umkehr map `ψ_!`
along `ψ` and `g'` followed by the shifted Umkehr map `φ_!` along `φ` and `g`. This is
`nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq`, whose hypotheses on augmentations
hold for chains of fundamental classes over such a ring. -/
theorem nonempty_homotopy_dgMorseComplexUmkehrHom_comp [Subsingleton Rˣ]
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
    [Fintype (criticalPoints 𝓘(ℝ, E'') (-f₂))]
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
    (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hT' : T'.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y))
      (fun x y ↦ hX₁.morseContinuationSpaceBoundary ψ hX₂ hf₂ c₁ c₂ x y) μT')
    (hμT' : ∀ (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ x →
        IsFundamentalClassRel (μT' x y))
    (hT'' : T''.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y) μT'')
    (hμT'' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT'' x y))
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
    (hμ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ x = 0 →
      IsFundamentalClassRel (μ₂ x))
    (hΓ₂ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦ TopCat.of (hX₂.morseLatourCell c₂ x))
      (fun x ↦ hX₂.morseLatourCellBoundary c₂ x) Γ₂ μ₂)
    (𝓕 : DGLocalSystem Y₂ z₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseComplexUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ hθ₂
          (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕 ≫
        (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
            ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
              Module.finrank ℝ E⟧' ≫
        (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
          ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E) (by abel)).hom.app _)
      (hX₁.dgMorseComplexUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H'
          Tm₁ T' 𝓕 ≫
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
            Module.finrank ℝ E'⟧')) :=
  nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂
    hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂
    hε₀ hε₁ hε₂
    (fun _ ↦ hφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T Γ₀ Γ₁ hT
      hμT hμ₀ hΓ₀ hμ₁ hΓ₁)
    (fun _ ↦ hψ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₁ h₂ hf₁ hf₂ hc₁ hc₂ T' Γ₁ Γ₂
      hT' hμT' hμ₁ hΓ₁ hμ₂ hΓ₂)
    (fun _ ↦ hψφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₂ hf₀ hf₂ hc₀ hc₂ T'' Γ₀
      Γ₂ hT'' hμT'' hμ₀ hΓ₀ hμ₂ hΓ₂) 𝓕

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The composition law of DG Morse Umkehr maps.** Under the hypotheses of
`homologyMap_dgMorseCochainPullbackHom_comp` (a coefficient ring whose only unit is `1`, Morse–Smale
maps and chains of fundamental classes), in every degree of DG Morse homology, the Umkehr map
`(ψ ∘ φ)_!` along `ψ ∘ φ` and `g' ∘ g`, read through the identification
`(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp` and of the shifts, is the
Umkehr map `ψ_!` along `ψ` and `g'` followed by the Umkehr map `φ_!` along `φ` and `g`:
`(ψ ∘ φ)_! = φ_! ∘ ψ_!`. This is `homologyMap_dgMorseComplexUmkehrHom_comp_of_augment_eq`, whose
hypotheses on augmentations hold for chains of fundamental classes over such a ring. -/
theorem homologyMap_dgMorseComplexUmkehrHom_comp [Subsingleton Rˣ]
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
    [Fintype (criticalPoints 𝓘(ℝ, E'') (-f₂))]
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
    (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hT' : T'.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y))
      (fun x y ↦ hX₁.morseContinuationSpaceBoundary ψ hX₂ hf₂ c₁ c₂ x y) μT')
    (hμT' : ∀ (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ x →
        IsFundamentalClassRel (μT' x y))
    (hT'' : T''.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y) μT'')
    (hμT'' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT'' x y))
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
    (hμ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ x = 0 →
      IsFundamentalClassRel (μ₂ x))
    (hΓ₂ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦ TopCat.of (hX₂.morseLatourCell c₂ x))
      (fun x ↦ hX₂.morseLatourCellBoundary c₂ x) Γ₂ μ₂)
    (𝓕 : DGLocalSystem Y₂ z₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
        hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕 ≫
      (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
        ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
          Module.finrank ℝ E⟧' ≫
      (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
        ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
        ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E) (by abel)).hom.app _) k =
    homologyMap (hX₁.dgMorseComplexUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂
        g' hg' H' Tm₁ T' 𝓕 ≫
      (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm₀
        T ((DGLocalSystem.pullback R g' hg').obj 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
          Module.finrank ℝ E'⟧') k :=
  homologyMap_dgMorseComplexUmkehrHom_comp_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂
    hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂
    hε₀ hε₁ hε₂
    (fun _ ↦ hφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T Γ₀ Γ₁ hT
      hμT hμ₀ hΓ₀ hμ₁ hΓ₁)
    (fun _ ↦ hψ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₁ h₂ hf₁ hf₂ hc₁ hc₂ T' Γ₁ Γ₂
      hT' hμT' hμ₁ hΓ₁ hμ₂ hΓ₂)
    (fun _ ↦ hψφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₂ hf₀ hf₂ hc₀ hc₂ T'' Γ₀
      Γ₂ hT'' hμT'' hμ₀ hΓ₀ hμ₂ hΓ₂) 𝓕 k

/-! ### Continuation chain systems signed at the minima, over any ring -/

section AugmentationSign

variable (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (𝔬₂ : MorseOrientation f₂ X₂)

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The DG Morse cochain pullback of a composite is the composite of the cochain pullbacks in
cohomology, for continuation chain systems signed at the minima, over any ring.** Let the DG Morse
complexes of `f₀`, `f₁` and `f₂` with coefficients in the loop chains be Brown models, through cell
chain systems `Γ₀`, `Γ₁` and `Γ₂` on the Latour cells whose chains at the critical points of index
`0` have the augmentation signs of the orientations `𝔬₀`, `𝔬₁` and `𝔬₂` as augmentations. Let `T`,
`T'` and `T''` be continuation chain systems along the Morse–Smale maps `φ`, `ψ` and `ψ ∘ φ`, with
coefficients in any commutative ring, whose `0`-chains from the critical points of index `0` give
every configuration the product of the augmentation signs of its ends. Then, for based maps
`g : (Y₀, x₀) → (Y, y₀)` and `g' : (Y, y₀) → (Y₂, z₀)` and any homotopies comparing the collapse
maps, in every degree of DG Morse cohomology, the cochain pullback along `ψ ∘ φ` and `g' ∘ g`,
followed by the identification `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackComp`, is the cochain pullback along `ψ` and `g'` followed by the
cochain pullback along `φ` and `g`. This is
`homologyMap_dgMorseCochainPullbackHom_comp_of_augment_eq`, whose hypotheses on augmentations hold
under these sign conditions
(`IsMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_augmentationSign`); over `ℤ` it replaces the
chains of fundamental classes of `homologyMap_dgMorseCochainPullbackHom_comp`, which needs `1` to
be the only unit. -/
theorem homologyMap_dgMorseCochainPullbackHom_comp_of_augmentationSign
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
    homologyMap (hX₀.dgMorseCochainPullbackHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
        hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕) n ≫
      homologyMap ((hX₀.dgMorseCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
        ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕)) n =
    homologyMap (hX₁.dgMorseCochainPullbackHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ
        hθ₂ g' hg' H' Tm₁ T' 𝓕) n ≫
      homologyMap (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕)) n :=
  homologyMap_dgMorseCochainPullbackHom_comp_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂
    hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂
    hε₀ hε₁ hε₂
    (fun _ hx ↦ hφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT Γ₀ Γ₁
      hΓ₀ hΓ₁ hx)
    (fun _ hx ↦ hψ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₁ h₂ hf₁ T' 𝔬₁ 𝔬₂ hT' Γ₁ Γ₂
      hΓ₁ hΓ₂ hx)
    (fun _ hx ↦ hψφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₂ hf₀ T'' 𝔬₀ 𝔬₂ hT''
      Γ₀ Γ₂ hΓ₀ hΓ₂ hx) 𝓕 n

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The DG Morse Umkehr map along a composite is homotopic to the composite of the Umkehr maps,
for continuation chain systems signed at the minima, over any ring.** Under the hypotheses of
`homologyMap_dgMorseCochainPullbackHom_comp_of_augmentationSign` (Brown models through cell chain
systems whose chains at the minima have the augmentation signs as augmentations, and continuation
chain systems along `φ`, `ψ` and `ψ ∘ φ` signed at the minima, over any commutative ring), the
Umkehr map `(ψ ∘ φ)_!` along `ψ ∘ φ` and `g' ∘ g`, read through the identification
`(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp` and of the shifts, is chain
homotopic to the Umkehr map `ψ_!` along `ψ` and `g'` followed by the shifted Umkehr map `φ_!` along
`φ` and `g`. This is `nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq`, whose
hypotheses on augmentations hold under these sign conditions. -/
theorem nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augmentationSign
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
    [Fintype (criticalPoints 𝓘(ℝ, E'') (-f₂))]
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
    (𝓕 : DGLocalSystem Y₂ z₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseComplexUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ hθ₂
          (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕 ≫
        (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
            ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
              Module.finrank ℝ E⟧' ≫
        (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
          ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E) (by abel)).hom.app _)
      (hX₁.dgMorseComplexUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H'
          Tm₁ T' 𝓕 ≫
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
            Module.finrank ℝ E'⟧')) :=
  nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂
    hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂
    hε₀ hε₁ hε₂
    (fun _ hx ↦ hφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT Γ₀ Γ₁
      hΓ₀ hΓ₁ hx)
    (fun _ hx ↦ hψ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₁ h₂ hf₁ T' 𝔬₁ 𝔬₂ hT' Γ₁ Γ₂
      hΓ₁ hΓ₂ hx)
    (fun _ hx ↦ hψφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₂ hf₀ T'' 𝔬₀ 𝔬₂ hT''
      Γ₀ Γ₂ hΓ₀ hΓ₂ hx) 𝓕

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The composition law of DG Morse Umkehr maps, for continuation chain systems signed at the
minima, over any ring.** Under the hypotheses of
`homologyMap_dgMorseCochainPullbackHom_comp_of_augmentationSign`, in every degree of DG Morse
homology, the Umkehr map `(ψ ∘ φ)_!` along `ψ ∘ φ` and `g' ∘ g`, read through the identification
`(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp` and of the shifts, is the
Umkehr map `ψ_!` along `ψ` and `g'` followed by the Umkehr map `φ_!` along `φ` and `g`:
`(ψ ∘ φ)_! = φ_! ∘ ψ_!`. Over `ℤ` this is the composition law for continuation chain systems signed
at the minima. Unlike `homologyMap_dgMorseComplexUmkehrHom_comp`, which assumes chains of
fundamental classes over a ring whose only unit is `1`, it replaces those assumptions with this
sign hypothesis. -/
theorem homologyMap_dgMorseComplexUmkehrHom_comp_of_augmentationSign
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
    [Fintype (criticalPoints 𝓘(ℝ, E'') (-f₂))]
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
    (𝓕 : DGLocalSystem Y₂ z₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
        hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕 ≫
      (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
        ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
          Module.finrank ℝ E⟧' ≫
      (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
        ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
        ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E) (by abel)).hom.app _) k =
    homologyMap (hX₁.dgMorseComplexUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂
        g' hg' H' Tm₁ T' 𝓕 ≫
      (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm₀
        T ((DGLocalSystem.pullback R g' hg').obj 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
          Module.finrank ℝ E'⟧') k :=
  (nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augmentationSign h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁
    hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀
    Γ₁ Γ₂ hε₀ hε₁ hε₂ 𝔬₀ 𝔬₁ 𝔬₂ hφ hψ hψφ hT hT' hT'' hΓ₀ hΓ₁ hΓ₂ 𝓕).some.homologyMap_eq k

end AugmentationSign

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
