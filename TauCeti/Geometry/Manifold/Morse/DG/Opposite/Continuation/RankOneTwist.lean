/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Continuation.RankOneTwist
public import TauCeti.Geometry.Manifold.Morse.DG.Opposite.Continuation
public import TauCeti.Geometry.Manifold.Morse.DG.Opposite.OrientationTwist

/-!
# Continuation maps between twisted backward DG Morse complexes

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
adapted pseudo-gradients and chain systems `S₀` and `S₁` on their trajectory spaces, and let
`θ : M → Y` send the critical points of both to `y₀`. A continuation chain system `C` from `S₀` to
`S₁` along the identity of `M` can be read backwards, as a continuation chain system from the
backward reading of `S₁` to that of `S₀`
(`TauCeti.IsAdaptedPseudoGradient.negMorseContinuationChainSystem`). For a rank-one local system `L`
on `(Y, y₀)`, its twist by `L` runs between the backward chain systems twisted by `L`
(`TauCeti.IsAdaptedPseudoGradient.negMorseRankOneTwist`), and gives a continuation map

`C(-f₁, S₁ twisted by L; 𝓕) ⟶ C(-f₀, S₀ twisted by L; 𝓕)`

(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexNegTwistedContinuationHom`). For `Y = M` and `L` the
orientation local system of `M`, these are the complexes between which the Umkehr maps twisted by
the orientation local systems run. The isomorphisms
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTensorIso` identify this map with the untwisted
continuation map with coefficients in `𝓕 ⊗ L`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexNegTwistedContinuationHom`: the continuation map
  between the DG Morse complexes of the twisted backward chain systems.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexNegTwistedContinuationHom_def`: it is the continuation map of the twist by `L` of
  the backward reading of `C`.
* `dgMorseComplexTensorIso_hom_comp_dgMorseComplexNegTwistedContinuationHom`,
  `dgMorseComplexNegTwistedContinuationHom_comp_dgMorseComplexTensorIso_inv`: it is the continuation
  map with coefficients in `𝓕 ⊗ L`, through the isomorphisms `dgMorseComplexTensorIso`.
* `dgMorseComplexNegTwistedContinuationHom_naturality`: it is natural in the coefficients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 9.
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ x = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ x = y₀)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f₁))]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (L : RankOneLocalSystem Y y₀ R)
  (C : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- **The continuation map between the DG Morse complexes of the twisted backward chain systems.**
For a continuation chain system `C` from `S₀` to `S₁` along the identity of `M` and a rank-one local
system `L` on `(Y, y₀)`, the continuation map from the DG Morse complex of `-f₁`, for the backward
chain system of `S₁` twisted by `L`, to that of `-f₀`, for the backward chain system of `S₀` twisted
by `L`, given by the twist by `L` (`continuationRankOneTwist`) of the backward reading of `C`
(`negMorseContinuationChainSystem`). -/
noncomputable def dgMorseComplexNegTwistedContinuationHom (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ₁ hc₁ L S₁) 𝓕 ⟶
      (hX₀.neg hf₀).dgMorseComplex hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L S₀) 𝓕 :=
  -- The continuation map along `ContinuousMap.id M` has source complex at `θ.comp (.id M)`, and its
  -- source twist `continuationRankOneTwist` is `negMorseRankOneTwist` at `θ.comp (.id M)`. Since
  -- `θ.comp (ContinuousMap.id M)` is `θ` by definition (structure eta), this body has the declared
  -- type and the ascription `θ (ContinuousMap.id M x) = y₀` below is `hθ₁` as stated.
  (hX₁.neg hf₁).dgMorseComplexContinuationHom (.id M) (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀)
    hf₁.neg hf₀.neg _ _ _ _
    (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M x) = y₀)) _
    ((hX₁.neg hf₁).continuationRankOneTwist (.id M) (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀)
      hf₁.neg hf₀.neg _ _ _ _ _ _ L (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ C)) 𝓕

/-- The twisted backward continuation map is the continuation map of the twist by `L`
(`continuationRankOneTwist`) of the backward reading of `C` (`negMorseContinuationChainSystem`). -/
theorem dgMorseComplexNegTwistedContinuationHom_def (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX₀.dgMorseComplexNegTwistedContinuationHom hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ L
        C 𝓕 =
      (hX₁.neg hf₁).dgMorseComplexContinuationHom (.id M) (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀)
        hf₁.neg hf₀.neg _ _ _ _
        (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M x) = y₀)) _
        ((hX₁.neg hf₁).continuationRankOneTwist (.id M) (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀)
          hf₁.neg hf₀.neg _ _ _ _ _ _ L
          (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ C)) 𝓕 :=
  (rfl)

/-- **The twisted backward continuation map is the continuation map with coefficients in `𝓕 ⊗ L`**,
through the isomorphisms `dgMorseComplexTensorIso` which move the twist from the coefficients to
the chain systems. -/
@[reassoc]
theorem dgMorseComplexTensorIso_hom_comp_dgMorseComplexNegTwistedContinuationHom
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    ((hX₁.neg hf₁).dgMorseComplexTensorIso hf₁.neg _ _ _
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L 𝓕).hom ≫
        hX₀.dgMorseComplexNegTwistedContinuationHom hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθ₁ L C 𝓕 =
      (hX₁.neg hf₁).dgMorseComplexContinuationHom (.id M) (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀)
          hf₁.neg hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M x) = y₀))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ C) (L.tensor.obj 𝓕) ≫
        ((hX₀.neg hf₀).dgMorseComplexTensorIso hf₀.neg _ _ _
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L 𝓕).hom :=
  -- The untwisted lemma is stated with `dgMorseComplexTensorIso` at `θ.comp (.id M)`; this is the
  -- one at `θ` by definition, and the twisted map unfolds to its body, so the statement is applied
  -- as a term rather than rewritten.
  ((hX₁.neg hf₁).dgMorseComplexContinuationHom_comp_dgMorseComplexTensorIso_hom (.id M)
    (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀) hf₁.neg hf₀.neg _ _ _ _ _ _ L _ 𝓕).symm

/-- The form of `dgMorseComplexTensorIso_hom_comp_dgMorseComplexNegTwistedContinuationHom` for the
inverses. -/
@[reassoc]
theorem dgMorseComplexNegTwistedContinuationHom_comp_dgMorseComplexTensorIso_inv
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX₀.dgMorseComplexNegTwistedContinuationHom hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ L
          C 𝓕 ≫
        ((hX₀.neg hf₀).dgMorseComplexTensorIso hf₀.neg _ _ _
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L 𝓕).inv =
      ((hX₁.neg hf₁).dgMorseComplexTensorIso hf₁.neg _ _ _
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L 𝓕).inv ≫
        (hX₁.neg hf₁).dgMorseComplexContinuationHom (.id M) (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀)
          hf₁.neg hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M x) = y₀))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ C) (L.tensor.obj 𝓕) :=
  -- As above: `θ.comp (ContinuousMap.id M)` is `θ` by definition, so the untwisted lemma at
  -- `θ.comp (.id M)` is applied as a term rather than rewritten.
  ((hX₁.neg hf₁).dgMorseComplexTensorIso_inv_comp_dgMorseComplexContinuationHom (.id M)
    (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀) hf₁.neg hf₀.neg _ _ _ _ _ _ L _ 𝓕).symm

/-- **The twisted backward continuation map is natural in the coefficients**: for a morphism
`ψ : 𝓕 ⟶ 𝓖` of DG local systems on `(Y, y₀)`, it commutes with the morphisms of DG Morse complexes
induced by `ψ`. -/
@[reassoc]
theorem dgMorseComplexNegTwistedContinuationHom_naturality {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    ((hX₁.neg hf₁).dgMorseComplexFunctor hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ₁ hc₁ L S₁)).map ψ ≫
      hX₀.dgMorseComplexNegTwistedContinuationHom hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
        L C 𝓖 =
    hX₀.dgMorseComplexNegTwistedContinuationHom hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ L
        C 𝓕 ≫
      ((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L S₀)).map ψ :=
  -- The untwisted naturality is stated with `dgMorseComplexFunctor` at `θ.comp (.id M)` on the
  -- source side; as `θ.comp (ContinuousMap.id M)` is `θ` by definition, it is applied as a term.
  (hX₁.neg hf₁).dgMorseComplexContinuationHom_naturality (.id M) (hX₀.neg hf₀) (h₁.neg hf₁)
    (h₀.neg hf₀) hf₁.neg hf₀.neg _ _ _ _ _ _ _ ψ

end IsAdaptedPseudoGradient

end TauCeti
