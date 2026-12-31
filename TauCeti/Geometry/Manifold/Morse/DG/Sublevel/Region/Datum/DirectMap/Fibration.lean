/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Fibration
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.DirectMap.Fibration
import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.TotalSpace

/-!
# Direct maps between DG Morse data and maps of homotopy pullbacks

Let `D₀` and `D₁` be DG Morse data (`TauCeti.DGMorseRegionDatum`) of regions `W₀` and `W₁`, for maps
`φ₀ : W₀ → Y` and `φ₁ : W₁ → Y`, over a ring whose only unit is `1`. Let `g` be a map sending `W₀`
into `W₁`, with a homotopy from `φ₀` to `φ₁ ∘ g`. A direct map datum `T`
(`TauCeti.DGMorseRegionDatum.DirectMapDatum`) contains a Morse–Smale map `ψ` homotopic to `g` and
gives a homotopy `H` from the evaluation map `θ₀` of `D₀` to `θ₁ ∘ ψ`, where `θ₁` is the evaluation
map of `D₁`. Its direct map goes from the DG Morse homology of `D₀` to that of `D₁`.

With coefficients in the DG local system of a map `p : Z → Y`, the fibration comparison of a datum
for its cell chains (`TauCeti.DGMorseRegionDatum.CellChains.fibrationHomologyMap`) takes values in
the homology of the homotopy pullback of `p` and its evaluation map. This file proves that, for all
cell chains of `D₀` and `D₁`, the direct map corresponds to the map of homotopy pullbacks along `ψ`
and `H`,

`W₀ ×_Y Z' → W₁ ×_Y Z'`,  `(w, (z, γ)) ↦ (ψ w, (z, γ ⋆ H_w))`

(`TauCeti.DGMorseRegionDatum.DirectMapDatum.homologyMap_hom_app_fibrationHomologyMap`). When the
regions are unions of path components of strict sublevels of the Morse functions, the comparisons
are isomorphisms (`TauCeti.DGMorseRegionDatum.CellChains.isIso_fibrationHomologyMap`), so this
computes the direct map.

## Main results

In the namespace `TauCeti.DGMorseRegionDatum.DirectMapDatum`:

* `augment_cellChainSystem_eq_sum`: the condition on augmentations at the critical points of index
  `0`, for all cell chains of the two data.
* `homologyMap_hom_app_fibrationHomologyMap`: under the fibration comparisons, the direct map
  corresponds to the map of homotopy pullbacks.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1) and
  Chapter 13 (Proposition 13.2.5).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W₀ : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {W₁ : Set M'} {k : Type} [CommRing k] [Subsingleton kˣ]

namespace DirectMapDatum

section Augment

variable {Y : Type*} [TopologicalSpace Y] {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)} {y₀ : Y}
  {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k}
  {g : C(M, M')} {hg : MapsTo g W₀ W₁} {Hj : φ₀.Homotopy (φ₁.comp (g.mapsToRestrict hg))}
  (T : D₀.DirectMapDatum D₁ Hj) [DecidablePred (· ∈ W₁)]

/-- At a critical point `x` of index `0` in `W₀`, the chain of the Latour cell of `x` has the same
augmentation as the chains of the continuation spaces leaving `x`, followed by the chains of the
Latour cells of the critical points in `W₁`. This holds for all cell chains of `D₀` and `D₁`. -/
theorem augment_cellChainSystem_eq_sum (Γ₀ : D₀.CellChains) (Γ₁ : D₁.CellChains)
    (x : criticalPointsIn 𝓘(ℝ, E) D₀.morseFunction W₀)
    (hx : manifoldMorseIndex 𝓘(ℝ, E) D₀.morseFunction x = 0) :
    NormalizedCubicalChain.augment _ k (Γ₀.cellChainSystem.chain x 0) =
      ∑ r : criticalPointsIn 𝓘(ℝ, E') D₁.morseFunction W₁,
        NormalizedCubicalChain.augment _ k (T.continuation.chainSystem.chain x r 0) *
          NormalizedCubicalChain.augment _ k (Γ₁.cellChainSystem.chain r 0) := by
  classical
  obtain ⟨ν₀, hν₀, hΓ₀⟩ := Γ₀.exists_isRepresenting
  obtain ⟨ν₁, hν₁, hΓ₁⟩ := Γ₁.exists_isRepresenting
  obtain ⟨μ, hμ, hT⟩ := (D₀.isAdapted.continuationRepresentsFundamentalClasses_iff _ _ _ _ _).1
    T.continuation.representsFundamentalClasses
  refine (T.continuation.isMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_isRepresenting
    D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne
    T.continuation.chainSystem Γ₀.cellChainSystem Γ₁.cellChainSystem hT (fun x y _ ↦ hμ x y)
    (fun x _ ↦ hν₀ x) hΓ₀ (fun x _ ↦ hν₁ x) hΓ₁ hx).trans ?_
  -- No continuation trajectory goes from `W₀` to a critical point outside `W₁`.
  refine Finset.sum_congr_set (criticalPointsIn 𝓘(ℝ, E') D₁.morseFunction W₁) _ _
    (fun _ _ ↦ rfl) fun r hr ↦ ?_
  have := D₀.isAdapted.isEmpty_morseContinuationSpace_of_mem_of_notMem T.map D₁.isAdapted D₁.isMorse
    D₀.isSublevelSaturated D₁.isSublevelSaturated T.mapsTo D₀.isMorseSmale D₁.isMorseSmale
    D₀.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level D₁.subset_closure_range_level
    x r x.property hr
  rw [Subsingleton.elim (T.continuation.chainSystem.chain x r 0) 0, map_zero, zero_mul]

end Augment

variable {Y : Type} [TopologicalSpace Y] {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)} {y₀ : Y}
  {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k}
  {g : C(M, M')} {hg : MapsTo g W₀ W₁} {Hj : φ₀.Homotopy (φ₁.comp (g.mapsToRestrict hg))}
  (T : D₀.DirectMapDatum D₁ Hj) [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]
  {Z : Type} [TopologicalSpace Z] (p : C(Z, Y)) (n : ℕ)

/-- **The direct map between DG Morse data and the map of homotopy pullbacks.** Under the fibration
comparisons of `D₀` and `D₁`, for any cell chains `Γ₀` and `Γ₁` of the two data, the direct map of
`T` on DG Morse homology in degree `-n`, with coefficients in the DG local system of a map
`p : Z → Y`, corresponds to the map which the Morse–Smale map `ψ` of `T` and its homotopy `H` of
evaluation maps induce on the `n`-th homology of the homotopy pullbacks,
`(w, (z, γ)) ↦ (ψ w, (z, γ ⋆ H_w))`. -/
@[reassoc]
theorem homologyMap_hom_app_fibrationHomologyMap (Γ₀ : D₀.CellChains) (Γ₁ : D₁.CellChains) :
    homologyMap (T.hom.app (fibrationLocalSystem k p y₀)) (-n) ≫ Γ₁.fibrationHomologyMap p n =
      Γ₀.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom
          ((MooreOverMap.ofHomotopy _ T.evalHomotopy).replacementPullbackMap p))) n := by
  rw [CellChains.fibrationHomologyMap_def, CellChains.fibrationHomologyMap_def, hom_app,
    cocycle_def]
  -- The complexes `D₀.complexFunctor.obj _` and `D₁.complexFunctor.obj _` are the twisted complexes
  -- of the region cocycles only by unfolding `complexFunctor_def`,
  -- `dgMorseRegionComplexFunctor_obj` and `dgMorseRegionComplex_def`; rewriting them would change
  -- the types of the morphisms in the square, so the region-level square is supplied by `exact`.
  exact D₀.isAdapted.homologyMap_continuationHom_dgMorseRegionFibrationHomologyMap D₁.isAdapted
    D₁.isMorse D₀.isSublevelSaturated D₁.isSublevelSaturated D₀.isMorseSmale D₁.isMorseSmale
    D₀.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level D₁.subset_closure_range_level
    T.map T.mapsTo D₀.eval_eq D₁.eval_eq T.evalHomotopy T.continuation.chainSystem
    Γ₀.cellChainSystem Γ₁.cellChainSystem (T.augment_cellChainSystem_eq_sum Γ₀ Γ₁) p n

end DirectMapDatum

end TauCeti.DGMorseRegionDatum
