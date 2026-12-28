/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.DirectMap
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.FundamentalClasses

/-!
# Direct maps between DG Morse data with compatible evaluation maps

Let `W₀ ⊆ M` and `W₁ ⊆ M'` be regions of closed manifolds with DG Morse data `D₀` and `D₁`
(`TauCeti.DGMorseRegionDatum`) for maps `φ₀ : W₀ → Y` and `φ₁ : W₁ → Y`, and let `j : W₀ → W₁` be a
continuous map together with a homotopy `K` from `φ₀` to `φ₁ ∘ j`. A DG Morse model of the map
induced by `j`, with coefficients in the DG local systems on `Y`, is defined on the DG Morse
complexes after choosing

* a Morse–Smale map `ψ : M → M'` of class `C¹` sending `W₀` into `W₁`, and a homotopy from `j` to
  the restriction of `ψ`; the map `j` itself need not be Morse–Smale;
* a continuation chain system along `ψ` representing the fundamental classes of the continuation
  spaces.

Such a choice is a **direct-map datum** (`TauCeti.DGMorseRegionDatum.DirectDatum`). It gives a
natural transformation `TauCeti.DGMorseRegionDatum.DirectDatum.hom` between the DG Morse complex
functors of `D₀` and `D₁`: the change of evaluation map along the homotopy

`θ₀ ∼ φ₀ ∼ φ₁ ∘ j ∼ φ₁ ∘ ψ ∼ θ₁ ∘ ψ`

(`TauCeti.DGMorseRegionDatum.DirectDatum.evalHomotopy`), followed by the continuation map along
`ψ`. All the homotopies are recorded: a homotopy from `φ₀` to `φ₁ ∘ j` matters, and not only its
existence, because two such homotopies can differ by an action of loops in `Y` on the coefficients.
The direct map data of `TauCeti.DGMorseRegionDatum.DirectMapDatum` also change the evaluation map of
`D₁`, and are only defined over rings whose only unit is `1`. Here the evaluation map of `D₁` is
fixed, the coefficient ring is arbitrary, and the representation of fundamental classes is a
hypothesis on the chain system.

This file neither compares the direct map with a topologically defined map induced by `j` nor
proves that it is independent of the choices.

With coefficients in a ring whose only unit is `1`, such as `ZMod 2`, a direct-map datum exists
along every Morse–Smale map `ψ` of class `C¹` which sends `W₀` into `W₁` and whose restriction
`W₀ → W₁` is homotopic to `j`, provided the evaluation map of `D₁` also sends the images under `ψ`
of the critical points in `W₀` to the base point
(`TauCeti.DGMorseRegionDatum.DirectDatum.exists_toMap_eq`).

## Main definitions

* `TauCeti.DGMorseRegionDatum.DirectDatum`: a direct-map datum between DG Morse data.
* `TauCeti.DGMorseRegionDatum.DirectDatum.evalHomotopy`: the homotopy between the evaluation maps.
* `TauCeti.DGMorseRegionDatum.DirectDatum.hom`: the direct map, natural in the DG local system.

## Main results

* `TauCeti.DGMorseRegionDatum.DirectDatum.exists_toMap_eq`: existence of direct-map data.
* `TauCeti.DGMorseRegionDatum.DirectDatum.quasiIso_hom_app_iff`: the direct map is a
  quasi-isomorphism exactly when the continuation map along `ψ` is.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 9 and 13.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace DGMorseRegionDatum

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {W₀ : Set M} {W₁ : Set M'}

section

variable {Y : Type*} [TopologicalSpace Y] {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)} {y₀ : Y} {k : Type}
  [CommRing k]

/-- **A direct-map datum** along a map `j : W₀ → W₁` of regions with DG Morse data `D₀` and `D₁`: a
Morse–Smale map of class `C¹` between the manifolds which sends `W₀` into `W₁`, a homotopy from `j`
to its restriction, and a continuation chain system along it representing the fundamental classes
of the continuation spaces. The evaluation map of `D₁` is required to send the images of the
critical points in `W₀` to the base point. -/
structure DirectDatum (D₀ : DGMorseRegionDatum E φ₀ y₀ k) (D₁ : DGMorseRegionDatum E' φ₁ y₀ k)
    (j : C(W₀, W₁)) [DecidablePred (· ∈ W₀)] where
  /-- The Morse–Smale map. -/
  toMap : C(M, M')
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 toMap
  isMorseSmaleMap : IsAdaptedPseudoGradient.IsMorseSmaleMap D₀.isAdapted D₁.isAdapted toMap
  mapsTo : MapsTo toMap W₀ W₁
  /-- The homotopy from the given map of regions to the restriction of the Morse–Smale map. -/
  homotopyMap : j.Homotopy (toMap.mapsToRestrict mapsTo)
  eval_map_eq : ∀ x : criticalPointsIn 𝓘(ℝ, E) D₀.morseFunction W₀,
    D₁.eval.comp (toMap.mapsToRestrict mapsTo) ⟨x, x.property⟩ = y₀
  /-- The marked homotopy which makes the change of evaluation map act on chains. -/
  markedHomotopy : (D₀.isAdapted.regionChainSystem D₀.isMorse D₀.subset_closure_range_level
    D₀.isSublevelSaturated D₀.level_ne D₀.chainSystem).MarkedHomotopy
      (D₀.isAdapted.length_regionLevelPath_morseBrokenTrajectorySpaceComp D₀.isMorse
        D₀.subset_closure_range_level D₀.isSublevelSaturated D₀.level_ne)
  /-- The continuation chain system along the Morse–Smale map. -/
  chainSystem : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) D₀.morseFunction)
        (z : criticalPoints 𝓘(ℝ, E') D₁.morseFunction) ↦
      D₀.isAdapted.morseContinuationSpaceSourceComp toMap D₁.isAdapted D₁.isMorse D₀.level_ne x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) D₀.morseFunction)
        (y z : criticalPoints 𝓘(ℝ, E') D₁.morseFunction) ↦
      D₀.isAdapted.morseContinuationSpaceTargetComp toMap D₁.isAdapted D₁.isMorse D₁.level_ne x y z)
    D₀.chainSystem D₁.chainSystem
  representsFundamentalClasses : D₀.isAdapted.ContinuationRepresentsFundamentalClasses toMap
    D₁.isAdapted D₁.isMorse D₀.level_ne D₁.level_ne chainSystem

namespace DirectDatum

variable {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k} {j : C(W₀, W₁)}
  [DecidablePred (· ∈ W₀)]

/-- **Direct-map data exist along every Morse–Smale map** `ψ` of class `C¹` whose restriction to the
regions is homotopic to `j`, with coefficients in a ring whose only unit is `1`, as soon as the
evaluation map of the target sends the images under `ψ` of the critical points in the source region
to the base point. -/
theorem exists_toMap_eq [Subsingleton kˣ] {ψ : C(M, M')}
    (hψ : IsAdaptedPseudoGradient.IsMorseSmaleMap D₀.isAdapted D₁.isAdapted ψ)
    (hψ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ψ) (hW : MapsTo ψ W₀ W₁)
    (hj : j.Homotopic (ψ.mapsToRestrict hW))
    (hy : ∀ x : criticalPointsIn 𝓘(ℝ, E) D₀.morseFunction W₀,
      D₁.eval.comp (ψ.mapsToRestrict hW) ⟨x, x.property⟩ = y₀) :
    ∃ T : DirectDatum D₀ D₁ j, T.toMap = ψ := by
  obtain ⟨H⟩ := hj
  obtain ⟨Tm⟩ := D₀.isAdapted.nonempty_regionChainSystem_markedHomotopy D₀.isMorse
    D₀.subset_closure_range_level D₀.isSublevelSaturated D₀.level_ne (S := D₀.chainSystem)
  obtain ⟨T, hT⟩ := hψ.exists_continuationRepresentsFundamentalClasses D₁.isMorse D₀.level_ne
    D₁.level_ne D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse hψ' D₀.subset_closure_range_level
    D₁.subset_closure_range_level D₀.representsFundamentalClasses D₁.representsFundamentalClasses
  exact ⟨⟨ψ, hψ', hψ, hW, H, hy, Tm, T, hT⟩, rfl⟩

variable (T : DirectDatum D₀ D₁ j) (K : φ₀.Homotopy (φ₁.comp j))

/-- **The homotopy between the evaluation maps** of a direct-map datum, from the evaluation map of
the source to the one of the target composed with the Morse–Smale map `ψ`: the composite
`θ₀ ∼ φ₀ ∼ φ₁ ∘ j ∼ φ₁ ∘ ψ ∼ θ₁ ∘ ψ` of the recorded homotopies. -/
def evalHomotopy : D₀.eval.Homotopy (D₁.eval.comp (T.toMap.mapsToRestrict T.mapsTo)) :=
  D₀.evalHomotopy.symm.trans <| K.trans <|
    ((ContinuousMap.Homotopy.refl φ₁).comp T.homotopyMap).trans
      (D₁.evalHomotopy.compContinuousMap _)

/-- The homotopy between the evaluation maps is the composite of the recorded homotopies. -/
theorem evalHomotopy_def :
    T.evalHomotopy K =
      D₀.evalHomotopy.symm.trans (K.trans
        (((ContinuousMap.Homotopy.refl φ₁).comp T.homotopyMap).trans
          (D₁.evalHomotopy.compContinuousMap _))) :=
  (rfl)

variable [DecidablePred (· ∈ W₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)]

/-- **The direct map of a direct-map datum**, natural in the DG local system: the change of
evaluation map along `evalHomotopy`, followed by the continuation map along the Morse–Smale map.
Both complexes have coefficients in the same DG local system on `Y`, so no pullback along the
identity of `Y` occurs, in contrast to
`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplexDirectHom`. -/
def hom : D₀.complexFunctor.{uM} ⟶ D₁.complexFunctor.{uM} where
  app 𝓕 := D₀.isAdapted.dgMorseRegionComplexCollapseHom D₀.isMorse D₀.subset_closure_range_level
      D₀.isSublevelSaturated D₀.level_ne D₀.eval_eq T.eval_map_eq (T.evalHomotopy K)
      T.markedHomotopy 𝓕 ≫
    (D₀.isAdapted.regionContinuationCocycle T.toMap D₁.isAdapted D₁.isMorse D₀.isSublevelSaturated
      D₁.isSublevelSaturated T.mapsTo D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₀.level_ne
      D₁.level_ne D₀.subset_closure_range_level D₁.subset_closure_range_level T.eval_map_eq
      D₁.eval_eq T.chainSystem).continuationHom 𝓕.isDGRightModule
  naturality _ _ ψ :=
    (D₀.isAdapted.dgMorseRegionComplexCollapseHom_naturality_assoc _ _ _ _ _ _ _ _ ψ _).trans <|
      (Category.assoc _ _ _).trans <| (whisker_eq _
        (ContinuationCocycle.continuationHom_twistedCochainComplexMap _ _ _ ψ).symm).trans
          (Category.assoc _ _ _).symm

/-- The direct map at a DG local system is the change of evaluation map followed by the continuation
map along the Morse–Smale map. -/
theorem hom_app (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (T.hom K).app 𝓕 =
      D₀.isAdapted.dgMorseRegionComplexCollapseHom D₀.isMorse D₀.subset_closure_range_level
          D₀.isSublevelSaturated D₀.level_ne D₀.eval_eq T.eval_map_eq (T.evalHomotopy K)
          T.markedHomotopy 𝓕 ≫
        (D₀.isAdapted.regionContinuationCocycle T.toMap D₁.isAdapted D₁.isMorse
          D₀.isSublevelSaturated D₁.isSublevelSaturated T.mapsTo D₀.isMorseSmale D₁.isMorseSmale
          D₀.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
          D₁.subset_closure_range_level T.eval_map_eq D₁.eval_eq
          T.chainSystem).continuationHom 𝓕.isDGRightModule :=
  (rfl)

end DirectDatum

end

/-- **The direct map is a quasi-isomorphism exactly when the continuation map along the Morse–Smale
map is**: the change of evaluation map is a quasi-isomorphism. In particular this does not depend on
the homotopy `K`. -/
theorem DirectDatum.quasiIso_hom_app_iff {Y : Type} [TopologicalSpace Y] {φ₀ : C(W₀, Y)}
    {φ₁ : C(W₁, Y)} {y₀ : Y} {k : Type} [CommRing k] {D₀ : DGMorseRegionDatum E φ₀ y₀ k}
    {D₁ : DGMorseRegionDatum E' φ₁ y₀ k} {j : C(W₀, W₁)} [DecidablePred (· ∈ W₀)]
    [DecidablePred (· ∈ W₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)]
    (T : DirectDatum D₀ D₁ j) (K : φ₀.Homotopy (φ₁.comp j)) (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    QuasiIso ((T.hom K).app 𝓕) ↔
      QuasiIso ((D₀.isAdapted.regionContinuationCocycle T.toMap D₁.isAdapted D₁.isMorse
        D₀.isSublevelSaturated D₁.isSublevelSaturated T.mapsTo D₀.isMorseSmale D₁.isMorseSmale
        D₀.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
        D₁.subset_closure_range_level T.eval_map_eq D₁.eval_eq
        T.chainSystem).continuationHom 𝓕.isDGRightModule) := by
  have := D₀.isAdapted.quasiIso_dgMorseRegionComplexCollapseHom D₀.isMorse
    D₀.subset_closure_range_level D₀.isSublevelSaturated D₀.level_ne D₀.eval_eq T.eval_map_eq
    (T.evalHomotopy K) T.markedHomotopy D₀.isMorseSmale 𝓕
  rw [hom_app]
  -- The collapse map is typed into `dgMorseRegionComplex`, which unfolds to the
  -- `twistedCochainComplex` that is the source of the continuation map; instance search does not
  -- see through this wrapper, so the quasi-isomorphism instance is passed by name.
  exact quasiIso_iff_comp_left (hφ := this) _ _

end DGMorseRegionDatum

end TauCeti
