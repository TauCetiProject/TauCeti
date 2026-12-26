/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.RankOne.BasepointChange.Tensor
public import TauCeti.Geometry.Manifold.Morse.DG.BasepointChange
public import TauCeti.Geometry.Manifold.Morse.DG.RankOneTwist
import TauCeti.Geometry.Manifold.Morse.DG.BasepointChange.Naturality

/-!
# Changing the basepoint of DG Morse complexes twisted by a rank-one local system

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient, and `S` a twisting chain system on its trajectory spaces. Let `θ₀, θ₁ : M → Y` be
collapse maps onto `y₀` and `y₁`, and `H` a homotopy from `θ₀` to `θ₁`. The change of basepoint
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexBasepointHom`) goes from the DG Morse complex of `S`
at `y₀` with coefficients in a DG local system `𝓕` to the one at `y₁` with coefficients in
`𝓕 ⊗ C_*(P_{y₀→y₁} Y)`.

A rank-one local system `L` at `y₀` twists the chain system `S` by its holonomy along the
trajectories, read through `θ₀` (`TauCeti.IsAdaptedPseudoGradient.rankOneTwist`). Let `δ` be a Moore
path from `y₀` to `y₁`, and `L'` the local system `L` moved along `δ`
(`TauCeti.RankOneLocalSystem.changeBasepoint`). This file gives the change of basepoint

`C(S^{L, θ₀}, θ₀; 𝓕) → C(S^{L', θ₁}, θ₁; 𝓕 ⊗ C_*(P_{y₀→y₁} Y))`

between the complexes of the two twisted chain systems
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTwistedBasepointHom`). It is the change of basepoint
of `S` with coefficients in `𝓕 ⊗ L`, with the twists moved between the chain systems and the
coefficients (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTensorIso`), and the coefficients
compared by the isomorphism `(𝓕 ⊗ L) ⊗ C_*(P_{y₀→y₁} Y) ≅ (𝓕 ⊗ C_*(P_{y₀→y₁} Y)) ⊗ L'` that scales
paths by the holonomy of `L` relative to `δ`
(`TauCeti.RankOneLocalSystem.tensorBasepointChangeIso`). The two twisted chain systems are different
in general, since the holonomies are read through different maps. For the orientation local systems
of a closed manifold these are the chain systems that enter Poincaré duality and the Umkehr maps.

The morphism is natural in `𝓕`, and it is a quasi-isomorphism under the Morse–Smale condition.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTwistedBasepointHom`: the change of basepoint of
  the DG Morse complexes of chain systems twisted by a rank-one local system.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTwistedBasepointHom_naturality`: the twisted change
  of basepoint is natural in the coefficients.
* `TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexTwistedBasepointHom`: under the
  Morse–Smale condition the twisted change of basepoint is a quasi-isomorphism.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3, Chapter 6 and Chapter 12.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.3.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ₀ θ₁ : C(M, Y)} {y₀ y₁ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₀ x = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₁ x = y₁)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (H : θ₀.Homotopy θ₁)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (T : S.MarkedHomotopy
    (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))

variable (δ : MoorePathBetween Y y₀ y₁) {L : RankOneLocalSystem Y y₀ R}
  {L' : RankOneLocalSystem Y y₁ R} (hL : RankOneLocalSystem.changeBasepoint R δ L = L')

/-- **The change of basepoint twisted by a rank-one local system.** Let `L` be a rank-one local
system at `y₀`, moved along a Moore path `δ` to `L'` at `y₁`. The twisted change of basepoint runs
from the DG Morse complex for `θ₀` of the chain system `S` twisted by `L`, with coefficients in a DG
local system `𝓕` at `y₀`, to the DG Morse complex for `θ₁` of `S` twisted by `L'`, with coefficients
in the basepoint change `𝓕 ⊗ C_*(P_{y₀→y₁} Y)`. It is the change of basepoint with coefficients in
`𝓕 ⊗ L`, with the twists moved between the chain systems and the coefficients. -/
def dgMorseComplexTwistedBasepointHom (𝓕 : DGLocalSystem.{max u v} Y y₀ R) :
    hX.dgMorseComplex hf hdense hθ₀ hc (hX.rankOneTwist hf hdense hθ₀ hc L S) 𝓕 ⟶
      hX.dgMorseComplex hf hdense hθ₁ hc (hX.rankOneTwist hf hdense hθ₁ hc L' S)
        ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕) :=
  (hX.dgMorseComplexTensorIso hf hdense hθ₀ hc S L 𝓕).inv ≫
    hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H T (L.tensor.obj 𝓕) ≫
    (hX.dgMorseComplexFunctor hf hdense hθ₁ hc S).map
      ((RankOneLocalSystem.tensorBasepointChangeIso δ L hL).hom.app 𝓕) ≫
    (hX.dgMorseComplexTensorIso hf hdense hθ₁ hc S L'
      ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕)).hom

/-- The twisted change of basepoint is the composite of the inverse of `dgMorseComplexTensorIso` for
`L`, the change of basepoint with coefficients in `𝓕 ⊗ L`, the comparison
`(𝓕 ⊗ L) ⊗ C_*(P_{y₀→y₁} Y) ≅ (𝓕 ⊗ C_*(P_{y₀→y₁} Y)) ⊗ L'` of the coefficients, and
`dgMorseComplexTensorIso` for `L'`. -/
theorem dgMorseComplexTwistedBasepointHom_def (𝓕 : DGLocalSystem.{max u v} Y y₀ R) :
    hX.dgMorseComplexTwistedBasepointHom hf hdense hθ₀ hθ₁ hc H T δ hL 𝓕 =
      (hX.dgMorseComplexTensorIso hf hdense hθ₀ hc S L 𝓕).inv ≫
        hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H T (L.tensor.obj 𝓕) ≫
        (hX.dgMorseComplexFunctor hf hdense hθ₁ hc S).map
          ((RankOneLocalSystem.tensorBasepointChangeIso δ L hL).hom.app 𝓕) ≫
        (hX.dgMorseComplexTensorIso hf hdense hθ₁ hc S L'
          ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕)).hom :=
  (rfl)

/-- **The twisted change of basepoint is natural in the coefficients.** -/
@[reassoc]
theorem dgMorseComplexTwistedBasepointHom_naturality {𝓕 𝓖 : DGLocalSystem.{max u v} Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    (hX.dgMorseComplexFunctor hf hdense hθ₀ hc (hX.rankOneTwist hf hdense hθ₀ hc L S)).map ψ ≫
        hX.dgMorseComplexTwistedBasepointHom hf hdense hθ₀ hθ₁ hc H T δ hL 𝓖 =
      hX.dgMorseComplexTwistedBasepointHom hf hdense hθ₀ hθ₁ hc H T δ hL 𝓕 ≫
        (hX.dgMorseComplexFunctor hf hdense hθ₁ hc (hX.rankOneTwist hf hdense hθ₁ hc L' S)).map
          ((DGLocalSystem.basepointChange R y₀ y₁).map ψ) := by
  rw [dgMorseComplexTwistedBasepointHom_def, dgMorseComplexTwistedBasepointHom_def]
  -- The goal pastes four naturality squares. Their middle objects agree only up to unfolding the
  -- coefficient functors, so the squares are pasted with `CommSq.horiz_comp`.
  exact (CommSq.horiz_comp
    (CommSq.mk (hX.dgMorseComplexTensorIso_inv_naturality hf hdense hθ₀ hc S L ψ).symm)
    (CommSq.horiz_comp
      (CommSq.mk (hX.dgMorseComplexBasepointHom_naturality hf hdense hθ₀ hθ₁ hc H T
        (L.tensor.map ψ)).symm)
      (CommSq.horiz_comp
        ((hX.dgMorseComplexFunctor hf hdense hθ₁ hc S).map_commSq
          (CommSq.mk ((RankOneLocalSystem.tensorBasepointChangeIso δ L hL).hom.naturality ψ).symm))
        (CommSq.mk (hX.dgMorseComplexTensorIso_hom_naturality hf hdense hθ₁ hc S L'
          ((DGLocalSystem.basepointChange R y₀ y₁).map ψ)).symm)))).w.symm

/-- **The twisted change of basepoint is a quasi-isomorphism**, under the Morse–Smale condition. -/
theorem quasiIso_dgMorseComplexTwistedBasepointHom (hMS : hX.IsMorseSmale)
    (𝓕 : DGLocalSystem.{max u v} Y y₀ R) :
    QuasiIso (hX.dgMorseComplexTwistedBasepointHom hf hdense hθ₀ hθ₁ hc H T δ hL 𝓕) := by
  have h₁ := hX.quasiIso_dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H hMS T (L.tensor.obj 𝓕)
  have h₂ : QuasiIso ((hX.dgMorseComplexFunctor hf hdense hθ₁ hc S).map
    ((RankOneLocalSystem.tensorBasepointChangeIso δ L hL).hom.app 𝓕)) := inferInstance
  rw [dgMorseComplexTwistedBasepointHom_def]
  -- The factors meet at objects which agree only up to unfolding the coefficient functors, where
  -- instance search does not see their composites, so the instances are given.
  have h₃ := @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ h₂ (inferInstance : QuasiIso
    (hX.dgMorseComplexTensorIso hf hdense hθ₁ hc S L'
      ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕)).hom)
  have h₄ := @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₃
  exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ inferInstance h₄

end IsAdaptedPseudoGradient

end TauCeti

end
