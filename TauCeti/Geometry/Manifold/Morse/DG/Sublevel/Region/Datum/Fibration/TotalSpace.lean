/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyPullback
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Fibration
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import TauCeti.Topology.PathSpace.Moore.OverMap.Pullback
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.Topology.Homotopy.SerreFibration.MooreReplacement

/-!
# DG Morse homology of a datum and the homology of total spaces

Let `W` be a region of a closed manifold with a map `φ : W → Y`, with a DG Morse datum `D` over a
commutative ring `k` and cell chains `Γ`, and let `p : Z → Y` be a map. The fibration comparison
`TauCeti.DGMorseRegionDatum.CellChains.fibrationHomologyMap` maps the DG Morse homology of `D` with
coefficients in the DG local system of `p` to the homology of the homotopy pullback of `p` and the
evaluation map of `D`. This file composes it with maps of total spaces. No condition on `k` is
needed, so this includes `k = ℤ`.

Followed by the projection to `Z`, it is the map to the homology of the total space `Z`
(`TauCeti.DGMorseRegionDatum.CellChains.totalSpaceHomologyMap`), an isomorphism when `W` is a
sublevel region and `φ` is a weak homotopy equivalence
(`TauCeti.DGMorseRegionDatum.CellChains.isIso_totalSpaceHomologyMap`). If `W` is a sublevel region
and `p` is a Serre fibration, the DG Morse
homology of `D` is the homology of the pullback `W ×_Y Z` of `p` along `φ`, the total space of the
pulled-back fibration (`TauCeti.DGMorseRegionDatum.CellChains.pullbackHomologyIso`).

## Main definitions

In the namespace `TauCeti.DGMorseRegionDatum.CellChains`:

* `totalSpaceHomologyMap`: the map from the DG Morse homology with coefficients in the DG local
  system of `p : Z → Y` to the homology of `Z`.
* `pullbackHomologyIso`: for a Serre fibration `p`, the isomorphism of the DG Morse homology with
  the homology of the pullback of `p` along the given map `φ : W → Y`.

## Main results

In the namespace `TauCeti.DGMorseRegionDatum.CellChains`:

* `homotopyPullbackHomologyMap_comp_homologyMap_proj_comp_pullbackSnd`: the map to the homology of
  `Z` factors through the homotopy pullback of the given map `φ` and `p`.
* `isIso_totalSpaceHomologyMap`: the fibration theorem over a sublevel region weakly equivalent to
  `Y`.
* `pullbackHomologyIso_hom_comp_homologyMap_incl`,
  `pullbackHomologyIso_hom_comp_homologyMap_pullbackSnd`: the characterizations of the isomorphism
  with the homology of the pulled-back total space.
* `homologyMap_complexFunctor_map_totalSpaceHomologyMap`,
  `homologyMap_complexFunctor_map_pullbackHomologyIso_hom`: naturality in maps over `Y`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum.CellChains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {k : Type} [CommRing k] {Y : Type} [TopologicalSpace Y] {y₀ : Y}
  {Z : Type} [TopologicalSpace Z]

/-! ### The map to the homology of the total space -/

section TotalSpace

variable {W : Set M} [DecidablePred (· ∈ W)] {φ : C(W, Y)} {D : DGMorseRegionDatum E φ y₀ k}
  (Γ : D.CellChains) (p : C(Z, Y)) (n : ℕ)

/-- **The map from DG Morse homology to the homology of the total space**: for a map `p : Z → Y`,
the fibration comparison from the DG Morse homology in degree `-n`, with coefficients in the DG
local system of `p`, to the homology of the homotopy pullback of `p`, followed by the projection to
`Z`. -/
def totalSpaceHomologyMap :
    (D.complexFunctor.obj (fibrationLocalSystem k p y₀)).homology (-n) ⟶
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology n :=
  Γ.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
    ((MooreReplacement.proj p).comp
      (ContinuousMap.pullbackSnd D.eval (MooreReplacement.endpoint p))))) n

/-- The map to the homology of the total space is the fibration comparison followed by the
projection. -/
theorem totalSpaceHomologyMap_def :
    Γ.totalSpaceHomologyMap p n =
      Γ.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
        ((MooreReplacement.proj p).comp
          (ContinuousMap.pullbackSnd D.eval (MooreReplacement.endpoint p))))) n :=
  (rfl)

/-- The comparison for the given map `φ`
(`TauCeti.DGMorseRegionDatum.CellChains.homotopyPullbackHomologyMap`), followed by the projection of
the homotopy pullback of `p` and `φ` to `Z`, is the map to the homology of the total space. -/
@[reassoc]
theorem homotopyPullbackHomologyMap_comp_homologyMap_proj_comp_pullbackSnd :
    Γ.homotopyPullbackHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom ((MooreReplacement.proj p).comp
          (ContinuousMap.pullbackSnd φ (MooreReplacement.endpoint p))))) n =
      Γ.totalSpaceHomologyMap p n := by
  rw [homotopyPullbackHomologyMap_def, Category.assoc,
    homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap,
    MooreReplacementPullback.homotopyEquivOfHomotopy_toFun,
    MooreOverMap.proj_comp_pullbackSnd_comp_pullbackMap, totalSpaceHomologyMap_def]

/-- **Naturality in maps over `Y`** of the map to the homology of the total space: for a map
`l : Z → Z'` over `Y`, the map of DG Morse homology induced by the morphism of DG local systems of
`l` corresponds to the map which `l` induces on homology. -/
@[reassoc]
theorem homologyMap_complexFunctor_map_totalSpaceHomologyMap {Z' : Type} [TopologicalSpace Z']
    {p : C(Z, Y)} {q : C(Z', Y)} (l : C(Z, Z')) (hl : q.comp l = p) :
    homologyMap (D.complexFunctor.map (fibrationLocalSystemMap k l hl)) (-n) ≫
        Γ.totalSpaceHomologyMap q n =
      Γ.totalSpaceHomologyMap p n ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l)) n := by
  have h : ((MooreReplacement.proj q).comp (ContinuousMap.pullbackSnd D.eval
      (MooreReplacement.endpoint q))).comp (MooreReplacementPullback.mapOver D.eval l hl) =
      l.comp ((MooreReplacement.proj p).comp
        (ContinuousMap.pullbackSnd D.eval (MooreReplacement.endpoint p))) :=
    ContinuousMap.ext fun y ↦ by simp
  rw [totalSpaceHomologyMap_def, totalSpaceHomologyMap_def,
    homologyMap_complexFunctor_map_fibrationHomologyMap_assoc, Category.assoc,
    homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap,
    homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap, h]

/-- **The fibration theorem over a sublevel region weakly equivalent to `Y`.** If `φ : W → Y` is a
weak homotopy equivalence, for instance the identity of a closed manifold, the map from DG Morse
homology with coefficients in the DG local system of `p : Z → Y` to the homology of `Z` is an
isomorphism, for every map `p` and over every commutative ring. -/
theorem isIso_totalSpaceHomologyMap (hD : D.IsSublevelRegion) (hφ : φ.IsWeakHomotopyEquivalence) :
    IsIso (Γ.totalSpaceHomologyMap p n) := by
  have heval : D.eval.IsWeakHomotopyEquivalence := hφ.of_homotopic ⟨D.evalHomotopy⟩
  have hsnd : (ContinuousMap.pullbackSnd D.eval
      (MooreReplacement.endpoint p)).IsWeakHomotopyEquivalence := by
    convert TopCat.isWeakHomotopyEquivalence_pullbackSnd (g := _root_.TopCat.ofHom D.eval)
      (MooreReplacement.mem_serreFibrations_endpoint p) heval using 1
    exact ContinuousMap.ext (congrFun (ContinuousMap.coe_pullbackSnd _ _))
  have := ((MooreReplacement.isWeakHomotopyEquivalence_proj p).comp
    hsnd).quasiIso_normalizedCubicalChainComplex_map (k := k)
  have := Γ.isIso_fibrationHomologyMap hD p n
  rw [totalSpaceHomologyMap_def]
  infer_instance

end TotalSpace

/-! ### Serre fibrations: the homology of the pulled-back total space -/

section Serre

variable {W : Set M} [DecidablePred (· ∈ W)] {φ : C(W, Y)} {D : DGMorseRegionDatum E φ y₀ k}
  (Γ : D.CellChains) {p : C(Z, Y)}

/-- **The DG Morse homology with coefficients in a Serre fibration is the homology of the total
space of the pulled-back fibration**, over every commutative ring. For a sublevel region `W` with a
map `φ : W → Y` and a Serre fibration `p : Z → Y`, this is the isomorphism from the DG Morse
homology in degree `-n`, with coefficients in the DG local system of `p`, to `H_n(W ×_Y Z)`. It is
determined by the fibration comparison (`pullbackHomologyIso_hom_comp_homologyMap_incl`). -/
def pullbackHomologyIso (hD : D.IsSublevelRegion)
    (hp : TopCat.serreFibrations (_root_.TopCat.ofHom p)) (n : ℕ) :
    (D.complexFunctor.obj (fibrationLocalSystem k p y₀)).homology (-n) ≅
      ((normalizedCubicalChainComplex k).obj (TopCat.of (Function.Pullback ⇑φ ⇑p))).homology n :=
  haveI := Γ.isIso_homotopyPullbackHomologyMap hD p n
  haveI := MooreReplacementPullback.quasiIso_normalizedCubicalChainComplex_map_incl k hp φ
  asIso (Γ.homotopyPullbackHomologyMap p n) ≪≫
    (asIso (homologyMap ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom (MooreReplacementPullback.incl p φ))) n)).symm

variable (hD : D.IsSublevelRegion) (hp : TopCat.serreFibrations (_root_.TopCat.ofHom p)) (n : ℕ)

/-- The isomorphism with the homology of the pulled-back total space, followed by the inclusion of
the pullback in the homotopy pullback, is the comparison for the given map `φ`
(`TauCeti.DGMorseRegionDatum.CellChains.homotopyPullbackHomologyMap`): the fibration comparison
followed by the map which the homotopy from the evaluation map to `φ` induces. -/
@[reassoc]
theorem pullbackHomologyIso_hom_comp_homologyMap_incl :
    (Γ.pullbackHomologyIso hD hp n).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (MooreReplacementPullback.incl p φ))) n =
      Γ.homotopyPullbackHomologyMap p n := by
  have := MooreReplacementPullback.quasiIso_normalizedCubicalChainComplex_map_incl k hp φ
  simp [pullbackHomologyIso]

/-- The isomorphism with the homology of the pulled-back total space, followed by the projection to
`Z`, is the map to the homology of `Z`. -/
@[reassoc (attr := simp)]
theorem pullbackHomologyIso_hom_comp_homologyMap_pullbackSnd :
    (Γ.pullbackHomologyIso hD hp n).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (ContinuousMap.pullbackSnd φ p))) n = Γ.totalSpaceHomologyMap p n := by
  rw [← MooreReplacementPullback.proj_comp_pullbackSnd_comp_incl,
    ← homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap,
    pullbackHomologyIso_hom_comp_homologyMap_incl_assoc,
    homotopyPullbackHomologyMap_comp_homologyMap_proj_comp_pullbackSnd]

/-- **Naturality in maps of Serre fibrations over `Y`** of the isomorphism with the homology of the
pulled-back total space. -/
@[reassoc]
theorem homologyMap_complexFunctor_map_pullbackHomologyIso_hom {Z' : Type} [TopologicalSpace Z']
    {q : C(Z', Y)} (hq : TopCat.serreFibrations (_root_.TopCat.ofHom q)) (l : C(Z, Z'))
    (hl : q.comp l = p) :
    homologyMap (D.complexFunctor.map (fibrationLocalSystemMap k l hl)) (-n) ≫
        (Γ.pullbackHomologyIso hD hq n).hom =
      (Γ.pullbackHomologyIso hD hp n).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (ContinuousMap.mapPullbackSnd ⇑φ l (congrArg (⇑) hl)))) n := by
  have := MooreReplacementPullback.quasiIso_normalizedCubicalChainComplex_map_incl k hq φ
  rw [← cancel_mono (homologyMap ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom (MooreReplacementPullback.incl q φ))) n), Category.assoc, Category.assoc,
    pullbackHomologyIso_hom_comp_homologyMap_incl,
    homologyMap_complexFunctor_map_homotopyPullbackHomologyMap,
    homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap,
    ← MooreReplacementPullback.mapOver_comp_incl l hl,
    ← homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap
      (MooreReplacementPullback.incl p φ),
    pullbackHomologyIso_hom_comp_homologyMap_incl_assoc]

end Serre

end TauCeti.DGMorseRegionDatum.CellChains
