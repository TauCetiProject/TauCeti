/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectLimit
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectMap.Fibration
public import TauCeti.Topology.PathSpace.Moore.OverMap.Sequence
import TauCeti.CategoryTheory.Limits.Sequential

/-!
# The fibration comparison on direct limits of the DG Morse homology of regions

Let `W₀, W₁, …` be regions of closed manifolds with maps `φₙ : Wₙ → Y` to a based space, let
`jₙ : Wₙ → Wₙ₊₁` be maps over `Y` up to Moore paths, and let `p : Z → Y` be a map, for instance a
fibration. The chains on the homotopy fibre of `p` over the basepoint form a DG local system on `Y`
(`TauCeti.fibrationLocalSystem`). This file compares the direct limit of the DG Morse homologies of
the regions with coefficients in it
(`TauCeti.DGMorseRegionDatum.CellChains.directLimitHomology`), over an arbitrary commutative ring,
with the homology of `Z`.

For a single region the DG Morse homology is the homology of the homotopy pullback `Wₙ ×_Y Z'`,
where `Z'` is the Moore-path replacement of `p`
(`TauCeti.DGMorseRegionDatum.CellChains.homotopyPullbackHomologyMap`). Direct maps correspond to the
maps of homotopy pullbacks, which lie over `Z`. So the composites

`HMₘ(Wₙ; C_*(fibre of p)) → Hₘ(Wₙ ×_Y Z') → Hₘ(Z)`

induce a map from the direct limit to `Hₘ(Z)`, the **fibration comparison**
`TauCeti.DGMorseRegionDatum.CellChains.directLimitFibrationHomologyMap`. It is natural in `Z` and
compatible with the maps induced by maps over `Y` between two sequences of regions; in particular it
does not depend on the DG Morse data and the cell chains.

The comparison is an isomorphism exactly when `Hₘ(Z)` is the colimit of the homologies of the
homotopy pullbacks `Wₙ ×_Y Z'`
(`TauCeti.DGMorseRegionDatum.CellChains.isIso_directLimitFibrationHomologyMap_iff`). This condition
involves only the regions and the maps `φₙ`, `jₙ` and `p`. It says that the regions approximate `Y`
as far as the homology of `Z` can see. For the regions of closed broken geodesics over a union `S`
of path components of the free loop space of a closed Riemannian manifold, a positive cut-off, and
maps `p` with values in `S`, it is verified in
`TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.Fibration`
(`TauCeti.Manifold.nonempty_isColimit_mapCocone_replacementPullbackCocone_freeLoopRegion`).

## Main definitions

* `TauCeti.DGMorseRegionDatum.CellChains.directLimitFibrationHomologyMap`: the comparison map.

## Main results

In the namespace `TauCeti.DGMorseRegionDatum.CellChains`:

* `toDirectLimitHomology_app_directLimitFibrationHomologyMap`: the comparison on a region.
* `directLimitHomology_map_directLimitFibrationHomologyMap`: naturality in maps over `Y`.
* `directLimitHomologyMap_app_directLimitFibrationHomologyMap`: compatibility with maps between two
  sequences of regions.
* `isIso_directLimitFibrationHomologyMap_iff`: when the comparison is an isomorphism.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1) and
  Chapter 13 (Propositions 13.2.3 and 13.2.5).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum.CellChains

variable {Y : Type} [TopologicalSpace Y] {y₀ : Y} {k : Type} [CommRing k]
  {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] {N : ℕ → Type} [∀ n, TopologicalSpace (N n)]
  [∀ n, ChartedSpace (E n) (N n)] [∀ n, IsManifold 𝓘(ℝ, E n) ∞ (N n)] [∀ n, CompactSpace (N n)]
  [∀ n, T2Space (N n)] {W : ∀ n, Set (N n)} [∀ n, DecidablePred (· ∈ W n)]
  {φ : ∀ n, C(W n, Y)} {D : ∀ n, DGMorseRegionDatum (E n) (φ n) y₀ k}
  (Γ : ∀ n, (D n).CellChains) (h : ∀ n, (D n).IsSublevelRegion)
  (j : ∀ n, MooreOverMap (φ n) (φ (n + 1))) {Z : Type} [TopologicalSpace Z] (p : C(Z, Y)) (m : ℕ)

/-! ### The comparison map -/

/-- **The fibration comparison of a sequence of regions.** For a map `p : Z → Y`, this is the map
from the direct limit of the DG Morse homologies of the regions, with coefficients in the DG local
system of `p`, to the homology of `Z`. On a region `W n` it is the comparison with the homology of
the homotopy pullback of `p` along `φ n`, followed by the projection to `Z`
(`toDirectLimitHomology_app_directLimitFibrationHomologyMap`). -/
def directLimitFibrationHomologyMap :
    (directLimitHomology Γ h j (-m)).obj (fibrationLocalSystem k p y₀) ⟶
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology m :=
  directLimitHomologyDescApp
    (fun n ↦ (Γ n).homotopyPullbackHomologyMap p m ≫
      homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
        ((MooreReplacement.proj p).comp
          (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p))))) m)
    fun n ↦ by
      rw [directHomologyMap_app_homotopyPullbackHomologyMap_assoc, ← homologyMap_comp,
        ← Functor.map_comp, ← TopCat.ofHom_comp,
        MooreOverMap.proj_comp_pullbackSnd_comp_replacementPullbackMap]

/-- On a region, the fibration comparison of a sequence is the comparison of the DG Morse datum with
the homology of the homotopy pullback, followed by the map induced by the projection to `Z`. -/
@[reassoc (attr := simp)]
theorem toDirectLimitHomology_app_directLimitFibrationHomologyMap (n : ℕ) :
    (toDirectLimitHomology Γ h j (-m) n).app (fibrationLocalSystem k p y₀) ≫
        directLimitFibrationHomologyMap Γ h j p m =
      (Γ n).homotopyPullbackHomologyMap p m ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
          ((MooreReplacement.proj p).comp
            (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p))))) m :=
  toDirectLimitHomology_app_descApp _ _ n

/-- **Naturality in maps over `Y`** of the fibration comparison: for a map `l : Z → Z'` over `Y`,
the map of direct limits induced by the morphism of DG local systems of `l` corresponds to the map
which `l` induces from the homology of `Z` to that of `Z'`. -/
@[reassoc]
theorem directLimitHomology_map_directLimitFibrationHomologyMap {Z' : Type} [TopologicalSpace Z']
    {p : C(Z, Y)} {q : C(Z', Y)} (l : C(Z, Z')) (hl : q.comp l = p) :
    (directLimitHomology Γ h j (-m)).map (fibrationLocalSystemMap k l hl) ≫
        directLimitFibrationHomologyMap Γ h j q m =
      directLimitFibrationHomologyMap Γ h j p m ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l)) m := by
  refine directLimitHomology_obj_hom_ext fun n ↦ ?_
  have H := (toDirectLimitHomology Γ h j (-m) n).naturality_assoc
    (fibrationLocalSystemMap k (b := y₀) l hl) (directLimitFibrationHomologyMap Γ h j q m)
  rw [Functor.comp_map, homologyFunctor_map] at H
  have hl' : ((MooreReplacement.proj q).comp (ContinuousMap.pullbackSnd _
      (MooreReplacement.endpoint q))).comp (MooreReplacementPullback.mapOver (φ n) l hl) =
      l.comp ((MooreReplacement.proj p).comp
        (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p))) :=
    ContinuousMap.ext fun y ↦ by simp
  rw [← H, toDirectLimitHomology_app_directLimitFibrationHomologyMap,
    toDirectLimitHomology_app_directLimitFibrationHomologyMap_assoc,
    homologyMap_complexFunctor_map_homotopyPullbackHomologyMap_assoc]
  simp only [← homologyMap_comp, ← Functor.map_comp, ← TopCat.ofHom_comp]
  rw [hl']

/-! ### Maps between two sequences of regions -/

section Map

variable {E' : ℕ → Type*} [∀ n, NormedAddCommGroup (E' n)] [∀ n, NormedSpace ℝ (E' n)]
  [∀ n, FiniteDimensional ℝ (E' n)] {N' : ℕ → Type} [∀ n, TopologicalSpace (N' n)]
  [∀ n, ChartedSpace (E' n) (N' n)] [∀ n, IsManifold 𝓘(ℝ, E' n) ∞ (N' n)]
  [∀ n, CompactSpace (N' n)] [∀ n, T2Space (N' n)] {W' : ∀ n, Set (N' n)}
  [∀ n, DecidablePred (· ∈ W' n)] {φ' : ∀ n, C(W' n, Y)}
  {D' : ∀ n, DGMorseRegionDatum (E' n) (φ' n) y₀ k}
  (Γ' : ∀ n, (D' n).CellChains) (h' : ∀ n, (D' n).IsSublevelRegion)
  {j' : ∀ n, MooreOverMap (φ' n) (φ' (n + 1))}

variable {j} in
/-- **The fibration comparisons are compatible with maps between two sequences of regions**: the map
of direct limits induced by maps `i n` over `Y` lies over the homology of `Z`. For the identities
of the regions, this says that the comparison does not depend on the DG Morse data and the cell
chains, by `TauCeti.DGMorseRegionDatum.CellChains.directLimitHomologyIso_hom`. -/
@[reassoc]
theorem directLimitHomologyMap_app_directLimitFibrationHomologyMap
    (i : ∀ n, MooreOverMap (φ n) (φ' n))
    (hi : ∀ n, ((i (n + 1)).comp (j n)).Homotopic ((j' n).comp (i n))) :
    (directLimitHomologyMap Γ Γ' h h' i hi (-m)).app (fibrationLocalSystem k p y₀) ≫
        directLimitFibrationHomologyMap Γ' h' j' p m =
      directLimitFibrationHomologyMap Γ h j p m := by
  refine directLimitHomology_obj_hom_ext fun n ↦ ?_
  rw [← Category.assoc, ← NatTrans.comp_app, toDirectLimitHomology_comp_map, NatTrans.comp_app,
    Category.assoc, toDirectLimitHomology_app_directLimitFibrationHomologyMap,
    toDirectLimitHomology_app_directLimitFibrationHomologyMap,
    directHomologyMap_app_homotopyPullbackHomologyMap_assoc, ← homologyMap_comp,
    ← Functor.map_comp, ← TopCat.ofHom_comp,
    MooreOverMap.proj_comp_pullbackSnd_comp_replacementPullbackMap]

end Map

/-! ### When the comparison is an isomorphism -/

/-- **The fibration theorem for a sequence of regions.** The fibration comparison is an isomorphism
from the direct limit of the DG Morse homologies of the regions, with coefficients in the DG local
system of `p : Z → Y`, to the homology of `Z` in degree `m` if and only if the latter is the colimit
of the homologies of the homotopy pullbacks of `p` along the maps `φ n`. The second condition does
not involve the DG Morse data. -/
theorem isIso_directLimitFibrationHomologyMap_iff :
    IsIso (directLimitFibrationHomologyMap Γ h j p m) ↔
      Nonempty (IsColimit ((normalizedCubicalChainComplex k ⋙
        HomologicalComplex.homologyFunctor _ _ m).mapCocone
          (MooreOverMap.replacementPullbackCocone j p))) := by
  refine (isColimitDirectLimitHomologyCocone Γ h j (-m)
    (fibrationLocalSystem k p y₀)).isIso_iff_nonempty_isColimit_of_nat
      ((normalizedCubicalChainComplex k ⋙ HomologicalComplex.homologyFunctor _ _ m).mapCocone
        (MooreOverMap.replacementPullbackCocone j p))
      (fun n ↦ @asIso _ _ _ _ ((Γ n).homotopyPullbackHomologyMap p m)
        ((Γ n).isIso_homotopyPullbackHomologyMap (h n) p m)) (fun n ↦ ?_)
      (directLimitFibrationHomologyMap Γ h j p m)
      (fun n ↦ (eq_whisker (directLimitHomologyCocone_ι_app n) _).trans
        (toDirectLimitHomology_app_directLimitFibrationHomologyMap Γ h j p m n))
  -- The maps of the two sequences are the direct map and the map of homotopy pullbacks by
  -- `Functor.ofSequence_map_homOfLE_succ`, whose types mention the objects of the sequences.
  refine (eq_whisker (NatTrans.congr_app (directHomologySequence_map_succ Γ h j (-m) n) _) _).trans
    (((Γ n).directHomologyMap_app_homotopyPullbackHomologyMap (Γ (n + 1)) (h (n + 1)) (j n) p
      m).trans (whisker_eq _ (congrArg (normalizedCubicalChainComplex k ⋙
        HomologicalComplex.homologyFunctor _ _ m).map
          (MooreOverMap.replacementPullbackSequence_map_succ j p n)).symm))

end TauCeti.DGMorseRegionDatum.CellChains
