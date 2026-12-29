/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap
public import TauCeti.Topology.Homotopy.Homotopic.Homotopy
import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.DirectMap.Independence

/-!
# Independence of the direct map of a direct datum from the choices

Let `D₀` and `D₁` be DG Morse data (`TauCeti.DGMorseRegionDatum`) of regions `W₀` and `W₁` with
maps `φ₀ : W₀ → Y` and `φ₁ : W₁ → Y`, let `j : W₀ → W₁` be a map and let `K` be a homotopy from `φ₀`
to `φ₁ ∘ j`. The direct map of a direct datum `T` along `j`
(`TauCeti.DGMorseRegionDatum.DirectDatum.hom`) depends on a Morse–Smale map `ψ`, a homotopy from `j`
to `ψ`, a marked homotopy and a continuation chain system. This file shows that, with coefficients
in a ring whose only unit is `1`, such as `ZMod 2`, the last two choices do not matter up to chain
homotopy, and that the homotopies matter only up to homotopy relative to their ends.

Two direct data `T` and `T'` with the same Morse–Smale map have chain homotopic direct maps, for the
homotopies `K` and `K'`, as soon as the homotopies of evaluation maps that they define
(`TauCeti.DGMorseRegionDatum.DirectDatum.evalHomotopy`) are homotopic relative to their ends
(`TauCeti.DGMorseRegionDatum.DirectDatum.nonempty_homotopy_hom_app`), in particular if `K` is
homotopic to `K'` and the homotopy from `j` to `ψ` recorded by `T` to the one recorded by `T'`
(`TauCeti.DGMorseRegionDatum.DirectDatum.homotopic_evalHomotopy`). So they induce the same map in
homology (`TauCeti.DGMorseRegionDatum.DirectDatum.homologyMap_hom_app_eq`).

The dependence on the Morse–Smale map `ψ` within its homotopy class is not treated here.

## Main results

In the namespace `TauCeti.DGMorseRegionDatum.DirectDatum`:

* `homotopic_evalHomotopy`: the homotopy of evaluation maps depends on the recorded homotopies only
  up to homotopy relative to the ends.
* `nonempty_homotopy_hom_app`: direct data with the same Morse–Smale map and homotopic homotopies of
  evaluation maps have chain homotopic direct maps.
* `homologyMap_hom_app_eq`: so they induce the same map in homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6.
-/

public section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

universe uM

namespace DGMorseRegionDatum.DirectDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W₀ : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {W₁ : Set M'}
  {Y : Type*} [TopologicalSpace Y] {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)} {y₀ : Y} {k : Type} [CommRing k]
  {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k} {j : C(W₀, W₁)}
  [DecidablePred (· ∈ W₀)] {T T' : DirectDatum D₀ D₁ j} {K K' : φ₀.Homotopy (φ₁.comp j)}

/-- The restrictions to the regions of the Morse–Smale maps of two direct data agree if the
Morse–Smale maps do. -/
theorem mapsToRestrict_eq (hT : T.toMap = T'.toMap) :
    T.toMap.mapsToRestrict T.mapsTo = T'.toMap.mapsToRestrict T'.mapsTo := by
  congr 1

/-- **The homotopy of evaluation maps depends on the recorded homotopies only up to homotopy.** Let
`T` and `T'` be direct data with the same Morse–Smale map `ψ`. If the homotopies `K` and `K'` from
`φ₀` to `φ₁ ∘ j` are homotopic relative to their ends, and so are the homotopies from `j` to `ψ`
recorded by `T` and `T'`, then the homotopies between the evaluation maps of `D₀` and `D₁` that they
define are homotopic relative to their ends. -/
theorem homotopic_evalHomotopy (hT : T.toMap = T'.toMap)
    (hH : (T.homotopyMap.cast rfl (mapsToRestrict_eq hT)).Homotopic T'.homotopyMap)
    (hK : K.Homotopic K') :
    ((T.evalHomotopy K).cast rfl (congrArg D₁.eval.comp (mapsToRestrict_eq hT))).Homotopic
      (T'.evalHomotopy K') := by
  obtain ⟨ψ⟩ := T
  obtain ⟨ψ'⟩ := T'
  obtain rfl : ψ = ψ' := hT
  rw [evalHomotopy_def, evalHomotopy_def]
  exact .hcomp (.refl _) (.hcomp hK (.hcomp (hH.refl_comp φ₁) (.refl _)))

variable [DecidablePred (· ∈ W₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)]
  [Subsingleton kˣ]

/-- **The direct map does not depend on the chain-level choices, and depends on the homotopies only
up to homotopy.** Let the coefficient ring have `1` as its only unit, such as `ZMod 2`. Let `T` and
`T'` be direct data from `D₀` to `D₁` with the same Morse–Smale map, with any marked homotopies and
any continuation chain systems representing the fundamental classes. If the homotopies of evaluation
maps defined by `T` and `K` and by `T'` and `K'` are homotopic relative to their ends, then the two
direct maps are chain homotopic, for every DG local system. -/
theorem nonempty_homotopy_hom_app (hT : T.toMap = T'.toMap)
    (hK : ((T.evalHomotopy K).cast rfl
      (congrArg D₁.eval.comp (mapsToRestrict_eq hT))).Homotopic (T'.evalHomotopy K'))
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    Nonempty (Homotopy ((T.hom K).app 𝓕) ((T'.hom K').app 𝓕)) := by
  obtain ⟨ψ, hψ, hW, H, hy, Tm, hMS, C, hC⟩ := T
  obtain ⟨ψ', hψ', hW', H', hy', Tm', hMS', C', hC'⟩ := T'
  obtain rfl : ψ = ψ' := hT
  obtain ⟨ν, hν, hC⟩ :=
    (D₀.isAdapted.continuationRepresentsFundamentalClasses_iff ψ D₁.isAdapted D₁.isMorse _ _).1 hC
  obtain ⟨ν', hν', hC'⟩ :=
    (D₀.isAdapted.continuationRepresentsFundamentalClasses_iff ψ D₁.isAdapted D₁.isMorse _ _).1 hC'
  -- The fundamental classes are unique, so the two chain systems represent the same classes.
  obtain rfl : ν = ν' := funext₂ fun x y ↦
    (hMS.existsUnique_isFundamentalClassRel D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse hψ
      D₀.level_ne D₁.level_ne k (D₀.subset_closure_range_level x)
      fun w ↦ D₁.subset_closure_range_level w y).unique (hν x y) (hν' x y)
  obtain ⟨η⟩ := hMS.nonempty_parametrizedCocycle_regionCollapseCocycle_comp hψ
    D₀.isSublevelSaturated D₁.isSublevelSaturated hW D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse
    D₀.level_ne D₁.level_ne D₀.subset_closure_range_level D₁.subset_closure_range_level D₀.eval_eq
    hy D₁.eval_eq hC' hC Tm' Tm hK.symm
  have h := η.homotopy 𝓕.isDGRightModule
  rw [ContinuationCocycle.continuationHom_comp, ContinuationCocycle.continuationHom_comp] at h
  rw [hom_app, hom_app, IsAdaptedPseudoGradient.dgMorseRegionComplexCollapseHom_def,
    IsAdaptedPseudoGradient.dgMorseRegionComplexCollapseHom_def]
  -- The complexes of `h` are the twisted complexes of the Barraud–Cornea cocycles, which are the
  -- DG Morse complexes of `D₀` and `D₁` by `complexFunctor_eq_twistedCochainComplexFunctor` and
  -- `IsAdaptedPseudoGradient.dgMorseRegionComplex_def` (both `rfl`). The types of the goal and of
  -- `h` depend on these complexes, so the identification is made by `exact` rather than `rw`.
  exact ⟨h⟩

/-- **The direct maps of two direct data with the same Morse–Smale map agree in homology**, for
homotopies of evaluation maps which are homotopic relative to their ends and coefficients in a ring
whose only unit is `1`. -/
theorem homologyMap_hom_app_eq (hT : T.toMap = T'.toMap)
    (hK : ((T.evalHomotopy K).cast rfl
      (congrArg D₁.eval.comp (mapsToRestrict_eq hT))).Homotopic (T'.evalHomotopy K'))
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) (n : ℤ) :
    HomologicalComplex.homologyMap ((T.hom K).app 𝓕) n =
      HomologicalComplex.homologyMap ((T'.hom K').app 𝓕) n :=
  let ⟨h⟩ := nonempty_homotopy_hom_app hT hK 𝓕
  h.homologyMap_eq n

end DGMorseRegionDatum.DirectDatum

end TauCeti
