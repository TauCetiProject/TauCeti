/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Homotopy.Lift
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Fibration
public import TauCeti.Topology.PathSpace.Moore.OverMap.Pullback
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing.Homotopy

/-!
# Homotopy lifts between saturated regions and maps of homotopy pullbacks

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'` with Morse–Smale
adapted pseudo-gradients, `W₀` and `W₁` regions saturated for their sublevels, and `θ₀ : W₀ → Y` and
`θ₁ : W₁ → Y` maps sending the critical points in the regions to one point `y₀`. Chains of the
Latour cells of `f₀`, evaluated into the pulled-back based path fibration `θ₀^* P_{y₀} Y`, give a
map to its chains from the free left module twisted by the Barraud–Cornea cocycle of `W₀`, and
likewise for `W₁`. Let `j` be a map over `Y` up to Moore paths from `θ₀` to `θ₁`, that is, a map
`φ : W₀ → W₁` with a family of paths `τ w` from `θ₀ w` to `θ₁ (φ w)`.

Consider a continuation cocycle `ν` between the two Barraud–Cornea cocycles which covers, up to
homotopy, the push-forward `C_*(θ₀^* P_{y₀} Y) → C_*(θ₁^* P_{y₀} Y)` along `j`
(`TauCeti.RowFiniteContinuationCocycle.IsHomotopyLift`). This file proves that its continuation map
is a map of total spaces: for every map `p : Z → Y`, with coefficients in the DG local system
`C_*(F')` of `p`, the square of fibration comparisons

```text
HM(W₀; C_*(F'))  ⟶  HM(W₁; C_*(F'))
       ↓                   ↓
 H(W₀ ×_Y Z')    ⟶    H(W₁ ×_Y Z')
```

commutes, where the lower map is induced by `(w, (z, γ)) ↦ (φ w, (z, γ ⋆ τ w))`
(`TauCeti.MooreOverMap.replacementPullbackMap`). Nothing is assumed about how `ν` was found: it can
be given by chains on spaces of continuation trajectories, or by the lifting property of semi-free
modules. In particular no orientations are needed, and the coefficient ring is arbitrary.

The reason is that both ways around the square pair the coefficients with chains of
`θ₁^* P_{y₀} Y`: one with the images under `j` of the chains of the Latour cells of `f₀`, the other
with the combinations by `ν` of those of `f₁`. The two families solve the same cocycle equation and
are homotopic by assumption, and pairings with homotopic solutions agree in homology.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `homologyMap_continuationHom_comp_dgMorseRegionFibrationHom_of_isHomotopyLift`: the square on the
  homology of the complexes.
* `homologyMap_continuationHom_dgMorseRegionFibrationHomologyMap_of_isHomotopyLift`: the square,
  with values in the homology of the homotopy pullbacks.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι ι' : Type*} [Countable ι] [Countable ι']
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ : ι → ℝ} {c₁ : ι' → ℝ}
  {W₀ : Set M} {W₁ : Set M'} (hW₀ : IsSublevelSaturated f₀ W₀) (hW₁ : IsSublevelSaturated f₁ W₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y : Type u} [TopologicalSpace Y] {θ₀ : C(W₀, Y)} {θ₁ : C(W₁, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀, θ₀ ⟨x, x.property⟩ = y₀)
  (hθ₁ : ∀ x : criticalPointsIn 𝓘(ℝ, E') f₁ W₁, θ₁ ⟨x, x.property⟩ = y₀)
  (j : MooreOverMap θ₀ θ₁)
  [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]
  {R : Type u} [CommRing R]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
  (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)

omit [CompactSpace M'] [T2Space M'] [DecidablePred (· ∈ W₁)] in
/-- The evaluated chains of the Latour cells of `W₀`, pushed forward along a map over `Y` to the
pulled-back path fibration of `W₁`, solve the cocycle equation of `W₀`. -/
private theorem linearCombination_pathMap_evaluatedChain (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) :
    Finsupp.linearCombination (normalizedCubicalChainAlgebra (MooreLoopSpace Y y₀) R)
        (cubicalChainModuleLinearMap (G' := Unit) R (j.pathMap y₀) ∘
          (hX₀.regionCellChainSystem hf₀ hdense₀ hW₀ hc₀ Γ₀).evaluatedChain
            (hX₀.regionCellEvaluation hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀) Unit)
        ((hX₀.regionBarraudCorneaCocycle hf₀ hdense₀ hW₀ hc₀ hθ₀ S₀).toRowFinite.m x) =
      cubicalChainModuleDifferential (MoorePathPullback θ₁ y₀) Unit R
        ((cubicalChainModuleLinearMap (G' := Unit) R (j.pathMap y₀) ∘
          (hX₀.regionCellChainSystem hf₀ hdense₀ hW₀ hc₀ Γ₀).evaluatedChain
            (hX₀.regionCellEvaluation hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀) Unit) x) := by
  rw [Function.comp_apply, cubicalChainModuleDifferential_linearMap,
    ← hX₀.linearCombination_evaluatedChain_regionCellEvaluation hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀ Unit
      Γ₀ x,
    cubicalChainModuleLinearMap_linearCombination _ j.pathMap_smul]

variable {ν : ContinuationCocycle (hX₀.regionBarraudCorneaCocycle hf₀ hdense₀ hW₀ hc₀ hθ₀ S₀)
    (hX₁.regionBarraudCorneaCocycle hf₁ hdense₁ hW₁ hc₁ hθ₁ S₁)}
  (hν : ν.toRowFinite.IsHomotopyLift
    (cubicalChainModuleGrading (MoorePathPullback θ₁ y₀) Unit R)
    (cubicalChainModuleDifferential (MoorePathPullback θ₁ y₀) Unit R)
    (cubicalChainModuleLinearMap R (j.pathMap y₀) ∘
      (hX₀.regionCellChainSystem hf₀ hdense₀ hW₀ hc₀ Γ₀).evaluatedChain
        (hX₀.regionCellEvaluation hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀) Unit)
    ((hX₁.regionCellChainSystem hf₁ hdense₁ hW₁ hc₁ Γ₁).evaluatedChain
      (hX₁.regionCellEvaluation hf₁ hdense₁ hW₁ hc₁ h₁ hθ₁) Unit))
  {Z : Type u} [TopologicalSpace Z] (p : C(Z, Y))

include hν

/-- **Homotopy lifts and maps of homotopy pullbacks**, on the homology of the reindexed chain
complexes. Let `ν` be a continuation cocycle between the Barraud–Cornea cocycles of two saturated
regions which covers, up to homotopy, the push-forward of chains along a map `j` over `Y`. Then the
continuation map of `ν` followed by the fibration comparison of `W₁`, and the fibration comparison
of `W₀` followed by the push-forward along the map of homotopy pullbacks of `j`, induce the same map
in homology. -/
theorem homologyMap_continuationHom_comp_dgMorseRegionFibrationHom_of_isHomotopyLift (i : ℤ) :
    homologyMap (ν.continuationHom (fibrationLocalSystem R p y₀).isDGRightModule ≫
        hX₁.dgMorseRegionFibrationHom hf₁ hdense₁ hW₁ hc₁ h₁ hθ₁ Γ₁ p) i =
      homologyMap (hX₀.dgMorseRegionFibrationHom hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀ Γ₀ p ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
          (j.replacementPullbackMap p))) ComplexShape.embeddingDownNat) i := by
  have hdeg' (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) :=
    cubicalChainModuleLinearMap_mem (G' := Unit) (R := R) (j.pathMap y₀)
      ((hX₀.regionCellChainSystem hf₀ hdense₀ hW₀ hc₀ Γ₀).evaluatedChain_mem (K := Unit)
        (e := hX₀.regionCellEvaluation hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀) x)
  have hc' := hX₀.linearCombination_pathMap_evaluatedChain hW₀ h₀ hf₀ hc₀ hdense₀ hθ₀ j Γ₀
  obtain ⟨k, hk_mem, hk⟩ := RowFiniteContinuationCocycle.isHomotopyLift_iff.1 hν
  have key := homologyMap_continuationHom_comp_coefficientPairingCochainMap_eq
    ν.toRowFinite hdeg' hc'
    ((hX₁.regionCellChainSystem hf₁ hdense₁ hW₁ hc₁ Γ₁).evaluatedChain_mem)
    (hX₁.linearCombination_evaluatedChain_regionCellEvaluation hf₁ hdense₁ hW₁ hc₁ h₁ hθ₁ Unit Γ₁)
    hk_mem hk (MooreReplacementPullback.appendFromMap_op_smul (p := p)) i
  -- Pairing with the mapped cells is pairing with the cells, followed by the map of pullbacks.
  have hpair := (coefficientPairingCochainMap_cubicalChainModuleLinearMap_comp _
    ((hX₀.regionCellChainSystem hf₀ hdense₀ hW₀ hc₀ Γ₀).evaluatedChain_mem)
    (hX₀.linearCombination_evaluatedChain_regionCellEvaluation hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀ Unit Γ₀)
    (j.pathMap y₀) hc' (MooreReplacementPullback.appendFromMap_op_smul (p := p))
    (fun a x y ↦ congrArg (j.replacementPullbackMap p)
      (MooreReplacementPullback.appendFromMap_op_smul a x y))
    (j.replacementPullbackMap_comp_appendFromMap p y₀).symm).trans
      (coefficientPairingCochainMap_comp_extendMap _ _ _
        MooreReplacementPullback.appendFromMap_op_smul _).symm
  rw [dgMorseRegionFibrationHom_def, dgMorseRegionFibrationHom_def]
  -- The DG Morse complexes are twisted complexes only up to unfolding `dgMorseRegionComplex`, so
  -- the squares are pasted as terms.
  exact (congrArg (homologyMap · i)
      (ContinuationCocycle.continuationHom_twistedCochainComplexIsoToRowFinite_hom_assoc
        _ _ _)).trans <|
    (homologyMap_comp _ _ _).trans <|
      (whisker_eq _ (key.trans (congrArg (homologyMap · i) hpair))).trans <|
        (homologyMap_comp _ _ _).symm.trans <|
          congrArg (homologyMap · i) (Category.assoc _ _ _).symm

/-- **Homotopy lifts and maps of homotopy pullbacks.** Let `ν` be a continuation cocycle between the
Barraud–Cornea cocycles of two saturated regions `W₀` and `W₁` which covers, up to homotopy, the
push-forward of chains along a map `j` over `Y`. Under the fibration comparisons, the map which `ν`
induces from the DG Morse homology of `W₀` in degree `-n` to that of `W₁`, with coefficients in the
DG local system of `p : Z → Y`, corresponds to the map `H_n(W₀ ×_Y Z') → H_n(W₁ ×_Y Z')` of homotopy
pullbacks induced by `j` (`TauCeti.MooreOverMap.replacementPullbackMap`). -/
theorem homologyMap_continuationHom_dgMorseRegionFibrationHomologyMap_of_isHomotopyLift (n : ℕ) :
    homologyMap (ν.continuationHom (fibrationLocalSystem R p y₀).isDGRightModule) (-n) ≫
        hX₁.dgMorseRegionFibrationHomologyMap hf₁ hdense₁ hW₁ hc₁ h₁ hθ₁ Γ₁ p n =
      hX₀.dgMorseRegionFibrationHomologyMap hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀ Γ₀ p n ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
          (j.replacementPullbackMap p))) n := by
  have hnat := (homologyMap_comp _ _ _).symm.trans <|
    (hX₀.homologyMap_continuationHom_comp_dgMorseRegionFibrationHom_of_isHomotopyLift hX₁ hf₁ hW₀
      hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ j Γ₀ Γ₁ hν p (-n)).trans
        (homologyMap_comp _ _ _)
  rw [dgMorseRegionFibrationHomologyMap_def, dgMorseRegionFibrationHomologyMap_def, Category.assoc,
    ← extendHomologyIso_hom_naturality]
  -- The source of the continuation map is the DG Morse complex only up to unfolding, so the squares
  -- are pasted as terms.
  exact (Category.assoc _ _ _).symm.trans <| (eq_whisker hnat _).trans (Category.assoc _ _ _)

end IsAdaptedPseudoGradient

end TauCeti
