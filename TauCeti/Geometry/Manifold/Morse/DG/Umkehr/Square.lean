/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Composition
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Continuation

/-!
# Continuation naturality of the DG Morse Umkehr map

Let `φ : M → M'` be a map between compact boundaryless manifolds of dimensions `n` and `n'`. Let
`f₀`, `f₁` be Morse functions on `M` and `f₂`, `f₃` Morse functions on `M'`, with Morse–Smale
adapted pseudo-gradients and twisting chain systems `S₀`, `S₁`, `S₂`, `S₃` on their trajectory
spaces. Let `θ₀ : M → Y₀` and `θ : M' → Y` send the critical points to `x₀` and `y₀`, and let
`g : (Y₀, x₀) → (Y, y₀)` come with a homotopy `H` from `g ∘ θ₀` to `θ ∘ φ`. A continuation chain
system along `φ` from `S_i` to `S_j` gives the DG Morse Umkehr map `φ_!`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`) from the DG Morse complex of `-f_j`
with coefficients in `𝓕` to that of `-f_i` with coefficients in `g^* 𝓕`, shifted by `n' - n`. A
continuation chain system along the identity of `M` or of `M'` gives, read backwards, the
continuation map `Ψ` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`) for a
change of Morse function. This file shows that Umkehr maps commute with continuation maps on the
source and on the target in DG Morse homology, under the degree-zero conditions below and as soon
as some continuation chain system `T''` along `φ` from `S₀` to `S₃` exists. This file does not
show that continuation maps are isomorphisms in homology.

For continuation chain systems `T`, `T'` and `T''` along `φ` from `S₀` to `S₂`, from `S₁` to
`S₃` and from `S₀` to `S₃`, and `C`, `C'` along the identities from `S₀` to `S₁` and from `S₂` to
`S₃`, in every degree of DG Morse homology:

* the Umkehr map built from `T''` is the continuation map of `C'` followed by the Umkehr map built
  from `T` (continuation on the target);
* the Umkehr map built from `T''` is the Umkehr map built from `T'` followed by the shift of the
  continuation map of `C` with coefficients in `g^* 𝓕` (continuation on the source);
* hence the square `Ψ_{C'} ≫ φ_!^T = φ_!^{T'} ≫ Ψ_C⟦n' - n⟧` commutes, as soon as some
  continuation chain system `T''` along `φ` from `S₀` to `S₃` exists.

These hold over any coefficient ring under the degree-zero conditions on the chains at the minima
taken by the composition law of Umkehr maps (in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
`homologyMap_dgMorseComplexUmkehrHom_comp_of_augment_eq`). Over a ring whose only unit is `1`,
such as `ZMod 2`, they hold when `φ` and the identities of `M` and `M'` are Morse–Smale maps for
the respective pseudo-gradients (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`) and the chain
systems represent fundamental classes (in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`,
`augment_chain_eq_sum_augment_mul_of_isRepresenting`); over `ℤ` they are a compatibility of the
signs of the points that the chains at the minima represent.

Each triangle is the composition law with one of the two maps the identity, combined with the
identification of the Umkehr map along the identity with the continuation map
(`homologyMap_dgMorseComplexUmkehrHom_id_eq_dgMorseComplexContinuationHom_of_augment_eq`). The
identifications of coefficients that the composition law inserts, `(id ∘ g)^* 𝓕 ≅ g^* id^* 𝓕` and
`(g ∘ id)^* 𝓕 ≅ id^* g^* 𝓕`, are the identification `𝓕 ≅ id^* 𝓕` of the identity law pulled back
along `g` or taken at `g^* 𝓕` (`TauCeti.DGLocalSystem.pullbackComp_id_left_hom_app`,
`TauCeti.DGLocalSystem.pullbackComp_id_right_hom_app`), and the shifts by `n' - n'` and by `n - n`
are identified with the identity, so all of these identifications cancel.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`, over any coefficient ring:

* `homologyMap_dgMorseComplexUmkehrHom_eq_dgMorseComplexContinuationHom_comp_of_augment_eq`:
  continuation on the target followed by the Umkehr map is the Umkehr map.
* `homologyMap_dgMorseComplexUmkehrHom_eq_comp_dgMorseComplexContinuationHom_of_augment_eq`: the
  Umkehr map followed by continuation on the source is the Umkehr map.
* `homologyMap_dgMorseComplexContinuationHom_comp_dgMorseComplexUmkehrHom_of_augment_eq`: the
  Umkehr maps commute with the continuation maps.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 9 and 10.
-/

public section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

universe uM

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

/-- Two maps of cochain complexes agree in homology once they agree after composition with an
isomorphism. -/
private theorem homologyMap_eq_of_homologyMap_comp_eq {R : Type} [CommRing R]
    {A B C : CochainComplex (ModuleCat.{uM} R) ℤ} {f f' : A ⟶ B} (e : B ⟶ C) [he : IsIso e] {k : ℤ}
    (h : homologyMap (f ≫ e) k = homologyMap (f' ≫ e) k) : homologyMap f k = homologyMap f' k := by
  simpa only [homologyMap_comp, cancel_mono] using h

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ f₁ : M → ℝ} {f₂ f₃ : M' → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₂ X₃ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type} [Countable ι]
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃} {φ : C(M, M')}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E') f₂)
  (hf₃ : IsMorse 𝓘(ℝ, E') f₃) {c₀ c₁ c₂ c₃ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  (hc₂ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₂), c₂ i ≠ f₂ x)
  (hc₃ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₃), c₃ i ≠ f₃ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  (hdense₂ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₂, Ioo (f₂ y) (f₂ x) ⊆ closure (range c₂))
  (hdense₃ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₃, Ioo (f₃ y) (f₃ x) ⊆ closure (range c₃))
  {Y₀ : Type} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ, E') f₂, θ x = y₀)
  (hθ₃ : ∀ x : criticalPoints 𝓘(ℝ, E') f₃, θ x = y₀)
  (hθφ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθφ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ (φ x) = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E') f₂)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₃)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  {S₂ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₂ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₂ x : ℤ)) (hX₂.morseBrokenTrajectorySpaceComp hc₂) R}
  {S₃ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₃ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₃ x : ℤ)) (hX₃.morseBrokenTrajectorySpaceComp hc₃) R}
  (Tm₀ : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (Tm₁ : S₁.MarkedHomotopy
    (hX₁.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hc₁))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₂) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₂ hf₂ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₂) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₂ hf₂ hc₂ x y z) S₀ S₂)
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₁) (z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₁.morseContinuationSpaceSourceComp φ hX₃ hf₃ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₁) (y z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₁.morseContinuationSpaceTargetComp φ hX₃ hf₃ hc₃ x y z) S₁ S₃)
  (T'' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₃ hf₃ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₃ hf₃ hc₃ x y z) S₀ S₃)
  (C : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (C' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E') f₂) (z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₂.morseContinuationSpaceSourceComp (ContinuousMap.id M') hX₃ hf₃ hc₂ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E') f₂) (y z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₂.morseContinuationSpaceTargetComp (ContinuousMap.id M') hX₃ hf₃ hc₃ x y z) S₂ S₃)
  (K : Type) (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
  (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)
  (Γ₂ : CellChainSystem (hX₂.morseLatourCellComp hc₂) S₂)
  (Γ₃ : CellChainSystem (hX₃.morseLatourCellComp hc₃) S₃)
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
  (hε₁ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
        (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ₁ hc₁ S₁).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
          (pathFromChainAugmentationHom Y₀ x₀ K R ∘
            Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ₁) K) u =
        (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
          (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ₁ hc₁ S₁).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
            (pathFromChainAugmentationHom Y₀ x₀ K R ∘
              Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ₁) K) u' +
          (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w' = w)
  (hε₂ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX₂.barraudCorneaCocycle hf₂ hdense₂ hθ₂ hc₂ S₂).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ₂.evaluatedChain (hX₂.morseCellEvaluation h₂ hf₂ hc₂ hdense₂ hθ₂) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX₂.barraudCorneaCocycle hf₂ hdense₂ hθ₂ hc₂ S₂).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ₂.evaluatedChain (hX₂.morseCellEvaluation h₂ hf₂ hc₂ hdense₂ hθ₂) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
  (hε₃ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX₃.barraudCorneaCocycle hf₃ hdense₃ hθ₃ hc₃ S₃).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ₃.evaluatedChain (hX₃.morseCellEvaluation h₃ hf₃ hc₃ hdense₃ hθ₃) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX₃.barraudCorneaCocycle hf₃ hdense₃ hθ₃ hc₃ S₃).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ₃.evaluatedChain (hX₃.morseCellEvaluation h₃ hf₃ hc₃ hdense₃ hθ₃) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)

include K Γ₀ Γ₂ Γ₃ hε₀ hε₂ hε₃ in
/-- **The DG Morse Umkehr map is natural under continuation on the target, over any ring.** Let
`T` and `T''` be continuation chain systems along `φ` from `S₀` to `S₂` and from `S₀` to `S₃`, and
`C'` one along the identity of `M'` from `S₂` to `S₃`. Suppose that the DG Morse complexes of `f₀`,
`f₂` and `f₃` with coefficients in the loop chains are Brown models, through the cell chain systems
`Γ₀`, `Γ₂` and `Γ₃` on the Latour cells, and that `T`, `T''` and `C'` satisfy the degree-zero
condition `ε(Γ(x)) = ∑ r, ε(T(x, r)) ε(Γ'(r))` at the critical points `x` of index `0` of their
source. Then, in every degree of DG Morse homology, the Umkehr map `φ_!` from `-f₃` to `-f₀` built
from `T''` is the continuation map from `-f₃` to `-f₂` of the backward reading of `C'` followed by
the Umkehr map from `-f₂` to `-f₀` built from `T`. -/
theorem homologyMap_dgMorseComplexUmkehrHom_eq_dgMorseComplexContinuationHom_comp_of_augment_eq
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₂))]
    [Fintype (criticalPoints 𝓘(ℝ, E') (-f₃))]
    (hnormT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnormT'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (hnormC' : ∀ x : criticalPoints 𝓘(ℝ, E') f₂, manifoldMorseIndex 𝓘(ℝ, E') f₂ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₂.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (C'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom φ hX₃ h₀ h₃ hf₀ hf₃ hc₀ hc₃ hdense₀ hdense₃ hθ₀ hθφ₀
        hθ₃ g hg H Tm₀ T'' 𝓕) k =
      homologyMap ((hX₃.neg hf₃).dgMorseComplexContinuationHom (.id M') (hX₂.neg hf₂) (h₃.neg hf₃)
          (h₂.neg hf₂) hf₃.neg hf₂.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₃)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₂)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₃
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₃) y) ((-f₃) x) ⊆ closure (range (-c₃))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₂
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₂) y) ((-f₂) x) ⊆ closure (range (-c₂))))
          (fun x ↦ (hθ₃ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M' x) = y₀))
          (fun x ↦ (hθ₂ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (hX₂.negMorseContinuationChainSystem hX₃ hf₂ hf₃ hc₂ hc₃ C') 𝓕 ≫
        hX₀.dgMorseComplexUmkehrHom φ hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθφ₀
        hθ₂ g hg H Tm₀ T 𝓕) k := by
  classical
  -- The composition law for `φ` followed by the identity of `M'`, whose Umkehr map is the
  -- continuation map of `C'`. The middle Umkehr map needs a marked homotopy of `S₂`.
  obtain ⟨Tm₂⟩ := TwistingChainSystem.nonempty_markedHomotopy
    (hX₂.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₂ hdense₂ hc₂) S₂
    (hX₂.morseBrokenTrajectorySpaceComp_assoc hc₂)
  have hcomp := homologyMap_dgMorseComplexUmkehrHom_comp_of_augment_eq (φ := φ)
    (ψ := ContinuousMap.id M') h₀ h₂ h₃ hf₀ hf₂ hf₃ hc₀ hc₂ hc₃ hdense₀ hdense₂ hdense₃ hθ₀ hθ₂ hθ₃
    hθφ₀ hθ₂ hθφ₀ g hg (ContinuousMap.id Y) rfl H (ContinuousMap.Homotopy.refl θ) H Tm₀ Tm₂ T C' T''
    K Γ₀ Γ₂ Γ₃ hε₀ hε₂ hε₃ hnormT hnormC' hnormT'' 𝓕 k
  have hid := homologyMap_dgMorseComplexUmkehrHom_id_eq_dgMorseComplexContinuationHom_of_augment_eq
    h₂ h₃ hf₂ hf₃ hc₂ hc₃ hdense₂ hdense₃ hθ₂ hθ₃ (ContinuousMap.Homotopy.refl θ) Tm₂ C' C' K Γ₂ Γ₃
    hε₂ hε₃ hnormC' hnormC' 𝓕 k
  have hshift : ∀ (b : ℤ) (hb : b = 0) (h : (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E + b =
      (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (X : CochainComplex (ModuleCat.{uM} R) ℤ),
      (shiftFunctorAdd' (CochainComplex (ModuleCat.{uM} R) ℤ) _ b _ h).hom.app X =
        (shiftFunctorZero' (CochainComplex (ModuleCat.{uM} R) ℤ) b hb).inv.app
          (X⟦(Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧) := by
    rintro b rfl h X
    rw [shiftFunctorAdd'_add_zero_hom_app, shiftFunctorZero'_eq_shiftFunctorZero]
  -- Compose both sides with the identifications of coefficients and shifts of the composition law;
  -- `id ∘ φ` and `id ∘ g` are `φ` and `g` by definition.
  refine homologyMap_eq_of_homologyMap_comp_eq _ (he := ?_) (hcomp.trans ?_)
  · refine IsIso.comp_isIso' ?_ inferInstance
    -- Instance search does not unfold the DG Morse complex functor to match the shifted
    -- complex, so the instance for the unshifted map is left as a goal.
    apply (config := { allowSynthFailures := true }) Functor.map_isIso
    exact Functor.map_isIso _ _
  -- `erw`: the identification lands in `g^* id^* 𝓕` from `(id ∘ g)^* 𝓕`, read as `g^* 𝓕`.
  erw [DGLocalSystem.pullbackComp_id_left_hom_app]
  rw [hshift _ (sub_self _), homologyMap_comp, hid]
  -- Move the identification of the shift by `n' - n'` to the end and the identification
  -- `𝓕 ≅ id^* 𝓕` past the Umkehr map of `T`, by naturality.
  refine (homologyMap_comp _ _ k).symm.trans (congrArg (fun f ↦ homologyMap f k) ?_)
  -- `simp` and `rw` cannot reassociate here: adjacent maps only match after unfolding the DG Morse
  -- complex functor, so the associativity steps are terms.
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine whisker_eq _ ((Category.assoc _ _ _).trans ?_)
  refine (whisker_eq _ ((shiftFunctorZero' (CochainComplex (ModuleCat.{uM} R) ℤ) _
    (sub_self _)).inv.naturality _).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (eq_whisker (dgMorseComplexUmkehrHom_naturality hX₀ φ hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀
    hdense₂ hθ₀ hθφ₀ hθ₂ g hg H Tm₀ T ((DGLocalSystem.pullbackId R).inv.app 𝓕)) _).trans
      (Category.assoc _ _ _)

include K Γ₀ Γ₁ Γ₃ hε₀ hε₁ hε₃ in
/-- **The DG Morse Umkehr map is natural under continuation on the source, over any ring.** Let
`T'` and `T''` be continuation chain systems along `φ` from `S₁` to `S₃` and from `S₀` to `S₃`, and
`C` one along the identity of `M` from `S₀` to `S₁`. Suppose that the DG Morse complexes of `f₀`,
`f₁` and `f₃` with coefficients in the loop chains are Brown models, through the cell chain systems
`Γ₀`, `Γ₁` and `Γ₃` on the Latour cells, and that `T'`, `T''` and `C` satisfy the degree-zero
condition at the critical points of index `0` of their source. Then, in every degree of DG Morse
homology, the Umkehr map `φ_!` from `-f₃` to `-f₀` built from `T''` is the Umkehr map from `-f₃`
to `-f₁` built from `T'` followed by the continuation map from `-f₁` to `-f₀` of the backward
reading of `C`, with coefficients in `g^* 𝓕` and shifted by `dim M' - dim M`. -/
theorem homologyMap_dgMorseComplexUmkehrHom_eq_comp_dgMorseComplexContinuationHom_of_augment_eq
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₁))]
    [Fintype (criticalPoints 𝓘(ℝ, E') (-f₃))]
    (hnormT' : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (hnormT'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (hnormC : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (C.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom φ hX₃ h₀ h₃ hf₀ hf₃ hc₀ hc₃ hdense₀ hdense₃ hθ₀ hθφ₀
        hθ₃ g hg H Tm₀ T'' 𝓕) k =
      homologyMap (hX₁.dgMorseComplexUmkehrHom φ hX₃ h₁ h₃ hf₁ hf₃ hc₁ hc₃ hdense₁ hdense₃ hθ₁ hθφ₁
        hθ₃ g hg H Tm₁ T' 𝓕 ≫
        ((hX₁.neg hf₁).dgMorseComplexContinuationHom (.id M) (hX₀.neg hf₀) (h₁.neg hf₁)
          (h₀.neg hf₀) hf₁.neg hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ₀ (ContinuousMap.id M x) = x₀))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ C)
          ((DGLocalSystem.pullback R g hg).obj 𝓕))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧') k := by
  -- The composition law for the identity of `M` followed by `φ`, whose first Umkehr map is the
  -- continuation map of `C`.
  have hcomp := homologyMap_dgMorseComplexUmkehrHom_comp_of_augment_eq (φ := ContinuousMap.id M)
    (ψ := φ) h₀ h₁ h₃ hf₀ hf₁ hf₃ hc₀ hc₁ hc₃ hdense₀ hdense₁ hdense₃ hθ₀ hθ₁ hθ₃ hθ₀ hθφ₁ hθφ₀
    (ContinuousMap.id Y₀) rfl g hg (ContinuousMap.Homotopy.refl θ₀) H H Tm₀ Tm₁ C T' T'' K Γ₀ Γ₁ Γ₃
    hε₀ hε₁ hε₃ hnormC hnormT' hnormT'' 𝓕 k
  have hid := fun j ↦
    homologyMap_dgMorseComplexUmkehrHom_id_eq_dgMorseComplexContinuationHom_of_augment_eq
      h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ (ContinuousMap.Homotopy.refl θ₀) Tm₀ C C K Γ₀ Γ₁
      hε₀ hε₁ hnormC hnormC ((DGLocalSystem.pullback R g hg).obj 𝓕) j
  have hshift : ∀ (b : ℤ) (hb : b = 0) (h : b + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) =
      (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (X : CochainComplex (ModuleCat.{uM} R) ℤ),
      (shiftFunctorAdd' (CochainComplex (ModuleCat.{uM} R) ℤ) b _ _ h).hom.app X =
        ((shiftFunctorZero' (CochainComplex (ModuleCat.{uM} R) ℤ) b hb).inv.app
          X)⟦(Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧' := by
    rintro b rfl h X
    rw [shiftFunctorAdd'_zero_add_hom_app, shiftFunctorZero'_eq_shiftFunctorZero]
  have hshiftMap : ∀ {A B : CochainComplex (ModuleCat.{uM} R) ℤ} (u v : A ⟶ B) (n : ℤ),
      (∀ j, homologyMap u j = homologyMap v j) → homologyMap (u⟦n⟧') k = homologyMap (v⟦n⟧') k := by
    intro A B u v n h
    rw [← cancel_mono
        (((HomologicalComplex.homologyFunctor _ _ 0).shiftIso n k (n + k) rfl).hom.app B),
      CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app,
      CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app, h]
  -- Compose both sides with the identifications of coefficients and shifts of the composition law;
  -- `φ ∘ id` and `g ∘ id` are `φ` and `g` by definition.
  refine homologyMap_eq_of_homologyMap_comp_eq _ (he := ?_) (hcomp.trans ?_)
  · refine IsIso.comp_isIso' ?_ inferInstance
    -- Instance search does not unfold the DG Morse complex functor to match the shifted
    -- complex, so the instance for the unshifted map is left as a goal.
    apply (config := { allowSynthFailures := true }) Functor.map_isIso
    exact Functor.map_isIso _ _
  -- `erw`: the identification lands in `id^* g^* 𝓕` from `(g ∘ id)^* 𝓕`, read as `g^* 𝓕`.
  erw [DGLocalSystem.pullbackComp_id_right_hom_app]
  rw [hshift _ (sub_self _), homologyMap_comp, hshiftMap _ _ _ hid]
  refine (homologyMap_comp _ _ k).symm.trans (congrArg (fun f ↦ homologyMap f k) ?_)
  exact (whisker_eq _ ((Functor.map_comp _ _ _).trans
    (whisker_eq _ (Functor.map_comp _ _ _)))).trans (Category.assoc _ _ _).symm

include K Γ₀ Γ₁ Γ₂ Γ₃ hε₀ hε₁ hε₂ hε₃ T'' in
/-- **DG Morse Umkehr maps commute with continuation maps, over any ring.** Let `T` and `T'` be
continuation chain systems along `φ` from `S₀` to `S₂` and from `S₁` to `S₃`, and `C` and `C'`
continuation chain systems along the identities of `M` and `M'` from `S₀` to `S₁` and from `S₂` to
`S₃`. Suppose that some continuation chain system `T''` along `φ` from `S₀` to `S₃` exists, that
the DG Morse complexes of `f₀`, `f₁`, `f₂` and `f₃` with coefficients in the loop chains are Brown
models, through the cell chain systems `Γ₀`, `Γ₁`, `Γ₂` and `Γ₃` on the Latour cells, and that
`T`, `T'`, `T''`, `C` and `C'` satisfy the degree-zero condition at the critical points of index
`0` of their source. Then, in every degree of DG Morse homology, the continuation map from `-f₃`
to `-f₂` of the backward reading of `C'` followed by the Umkehr map from `-f₂` to `-f₀` built from
`T` is the Umkehr map from `-f₃` to `-f₁` built from `T'` followed by the continuation map from
`-f₁` to `-f₀` of the backward reading of `C`, with coefficients in `g^* 𝓕` and shifted by
`dim M' - dim M`. -/
theorem homologyMap_dgMorseComplexContinuationHom_comp_dgMorseComplexUmkehrHom_of_augment_eq
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₁))]
    [Fintype (criticalPoints 𝓘(ℝ, E') (-f₂))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₃))]
    (hnormT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnormT' : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (hnormT'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (hnormC : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (C.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnormC' : ∀ x : criticalPoints 𝓘(ℝ, E') f₂, manifoldMorseIndex 𝓘(ℝ, E') f₂ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₂.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (C'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (k : ℤ) :
    homologyMap ((hX₃.neg hf₃).dgMorseComplexContinuationHom (.id M') (hX₂.neg hf₂) (h₃.neg hf₃)
          (h₂.neg hf₂) hf₃.neg hf₂.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₃)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₂)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₃
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₃) y) ((-f₃) x) ⊆ closure (range (-c₃))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₂
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₂) y) ((-f₂) x) ⊆ closure (range (-c₂))))
          (fun x ↦ (hθ₃ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M' x) = y₀))
          (fun x ↦ (hθ₂ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (hX₂.negMorseContinuationChainSystem hX₃ hf₂ hf₃ hc₂ hc₃ C') 𝓕 ≫
        hX₀.dgMorseComplexUmkehrHom φ hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθφ₀
        hθ₂ g hg H Tm₀ T 𝓕) k =
      homologyMap (hX₁.dgMorseComplexUmkehrHom φ hX₃ h₁ h₃ hf₁ hf₃ hc₁ hc₃ hdense₁ hdense₃ hθ₁ hθφ₁
        hθ₃ g hg H Tm₁ T' 𝓕 ≫
        ((hX₁.neg hf₁).dgMorseComplexContinuationHom (.id M) (hX₀.neg hf₀) (h₁.neg hf₁)
          (h₀.neg hf₀) hf₁.neg hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ₀ (ContinuousMap.id M x) = x₀))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ C)
          ((DGLocalSystem.pullback R g hg).obj 𝓕))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧') k :=
  (homologyMap_dgMorseComplexUmkehrHom_eq_dgMorseComplexContinuationHom_comp_of_augment_eq h₀ h₂ h₃
    hf₀ hf₂ hf₃ hc₀ hc₂ hc₃ hdense₀ hdense₂ hdense₃ hθ₀ hθ₂ hθ₃ hθφ₀ g hg H Tm₀ T T'' C' K Γ₀ Γ₂ Γ₃
    hε₀ hε₂ hε₃ hnormT hnormT'' hnormC' 𝓕 k).symm.trans
    (homologyMap_dgMorseComplexUmkehrHom_eq_comp_dgMorseComplexContinuationHom_of_augment_eq
      h₀ h₁ h₃ hf₀ hf₁ hf₃ hc₀ hc₁ hc₃ hdense₀ hdense₁ hdense₃ hθ₀ hθ₁ hθ₃ hθφ₀ hθφ₁ g hg H Tm₀ Tm₁
      T' T'' C K Γ₀ Γ₁ Γ₃ hε₀ hε₁ hε₃ hnormT' hnormT'' hnormC 𝓕 k)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
