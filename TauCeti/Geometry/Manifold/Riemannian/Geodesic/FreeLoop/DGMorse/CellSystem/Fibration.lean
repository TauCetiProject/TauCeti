/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectLimit.Fibration
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.CellSystem
import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomotopyEquiv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.Fibration

/-!
# The fibration theorem for the free loop space over every commutative ring

Let `M` be a closed Riemannian manifold, `𝓛M` its free loop space, `γ₀` a free loop, and `p : Z →
𝓛M` a map, for instance a fibration over `𝓛M`. The chains on the homotopy fibre of `p` over `γ₀`,
with coefficients in a commutative ring `k`, form a DG local system on `(𝓛M, γ₀)`
(`TauCeti.fibrationLocalSystem`). This file proves that the DG Morse homology of the free loop space
(`TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologyFunctor`) with coefficients in this DG local
system is the homology of the part of `Z` over the path component of `γ₀`,

`HMₘ(𝓛M; C_*(fibre of p)) ≅ Hₘ(p⁻¹(pathComponent γ₀))`

(`TauCeti.Manifold.FreeLoopDGMorseCellSystem.fibrationHomologyIso`), for every commutative ring,
such as `ℤ`. The restriction to the component is necessary, because the finite approximations `Wₙ`
of the free loop space by closed broken geodesics only see the component of `γ₀`. The right-hand
side does not involve the DG Morse data, the cell chains or the cut-off of the energy, so neither
does the left-hand side, up to isomorphism.

The isomorphism is induced by a comparison map to the homology of `Z`, defined for every `p`
(`TauCeti.Manifold.FreeLoopDGMorseCellSystem.fibrationHomologyMap`). It is the comparison
`TauCeti.DGMorseRegionDatum.CellChains.directLimitFibrationHomologyMap` for the sequence of regions
`Wₙ`, so the description on the regions, the naturality in `Z` and the independence of the DG Morse
data and the cell chains are proved for it there and apply here. By the fibration theorem for a
sequence of regions
(`TauCeti.DGMorseRegionDatum.CellChains.isIso_directLimitFibrationHomologyMap_iff`), the comparison
is an isomorphism when the homology of `Z` is the colimit of the homologies of the homotopy
pullbacks of `p` to the `Wₙ`. When `p` maps to the component of `γ₀` this holds because compact
families of loops are approximated by closed broken geodesics
(`TauCeti.Manifold.nonempty_isColimit_mapCocone_replacementPullbackCocone_freeLoopRegion`).

For a ring whose only unit is `1`, the same statements for the direct limit along counts of
continuation trajectories are deduced in
`TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.DirectLimit.Fibration`.

## Main definitions

* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.fibrationHomologyMap`: the comparison map.
* `TauCeti.Manifold.FreeLoopDGMorseCellSystem.fibrationHomologyIso`: the isomorphism of the DG Morse
  homology with the homology of the part of `Z` over the path component of `γ₀`.

## Main results

In the namespace `TauCeti.Manifold.FreeLoopDGMorseCellSystem`:

* `isIso_fibrationHomologyMap`: the comparison is an isomorphism when `p` maps to the path component
  of `γ₀`.
* `isIso_homologyFunctor_map_subtypeVal`: the DG Morse homology only depends on the part of `Z` over
  the path component of `γ₀`.
* `homologyFunctor_map_subtypeVal_comp_fibrationHomologyIso_hom`,
  `fibrationHomologyIso_hom_comp_homologyMap_subtypeVal` and
  `homologyFunctor_map_fibrationHomologyIso_hom`: the characterization of the isomorphism by the
  comparison map, and its naturality in maps over `𝓛M`.
* `homologyFunctorIso_hom_app_fibrationHomologyIso_hom`: the isomorphism does not depend on the DG
  Morse data and the cell chains.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1) and
  Chapter 13 (Propositions 13.2.3 and 13.2.5, Definition 13.3.1).
-/

public section

noncomputable section

open Bundle CategoryTheory HomologicalComplex Metric Set TauCeti.DGMorseRegionDatum.CellChains
open scoped ContDiff Manifold

namespace TauCeti.Manifold.FreeLoopDGMorseCellSystem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] {r : ℝ}
  {hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)} {c : ℝ} {hc : √(2 * c) < r}
  {γ₀ : MooreFreeLoopSpace M} {k : Type} [CommRing k]
  (S S' : FreeLoopDGMorseCellSystem hr hc γ₀ k)
  {Z : Type} [TopologicalSpace Z] (p : C(Z, MooreFreeLoopSpace M)) (m : ℕ)

/-! ### The comparison map -/

open scoped Classical in
/-- **The fibration comparison of the free loop space**, over every commutative ring. For a map
`p : Z → 𝓛M`, this is the map from the DG Morse homology of the free loop space, with coefficients
in the DG local system of `p` at `γ₀`, to the homology of `Z`. On a finite approximation it is the
map `TauCeti.DGMorseRegionDatum.CellChains.totalSpaceHomologyMap` of the DG Morse datum to the
homology of `Z`. This, the naturality in `Z` and the independence of the DG Morse data and the cell
chains are the lemmas `toDirectLimitHomology_app_directLimitFibrationHomologyMap`,
`directLimitHomology_map_directLimitFibrationHomologyMap` and
`directLimitHomologyIso_hom_app_directLimitFibrationHomologyMap` in the namespace
`TauCeti.DGMorseRegionDatum.CellChains`. -/
abbrev fibrationHomologyMap :
    (S.homologyFunctor m).obj (fibrationLocalSystem k p γ₀) ⟶
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology m :=
  directLimitFibrationHomologyMap S.cellChains S.isSublevelRegion _ p m

/-! ### The fibration theorem -/

variable {p} in
/-- **The fibration theorem for the free loop space**, over every commutative ring. Let `p : Z → 𝓛M`
map to the path component of `γ₀`. The fibration comparison is an isomorphism from the DG Morse
homology of the free loop space, with coefficients in the DG local system of `p`, to the homology of
`Z`. -/
theorem isIso_fibrationHomologyMap (hp : ∀ z, p z ∈ pathComponent γ₀) :
    IsIso (S.fibrationHomologyMap p m) := by
  classical
  exact (isIso_directLimitFibrationHomologyMap_iff ..).2 <|
    nonempty_isColimit_mapCocone_replacementPullbackCocone_freeLoopRegion hr hc
      (fun _ hγ ↦ (pathComponent_congr hγ).subset) hp k m S.cutoff_pos

/-- The map of DG Morse homology induced by the inclusion of the part of `Z` over the path component
of `γ₀` is an isomorphism. -/
instance isIso_homologyFunctor_map_subtypeVal :
    IsIso ((S.homologyFunctor m).map (fibrationLocalSystemMap k (b := γ₀) (p' := p)
      (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl)) := by
  classical
  exact isIso_directLimitHomology_map <|
    isQuasiIso_fibrationLocalSystemMap_subtypeVal k p γ₀ fun _ h ↦ mem_pathComponent_iff.2 h.symm

/-- **The DG Morse homology of the free loop space with coefficients in a fibration.** For a map
`p : Z → 𝓛M`, the DG Morse homology of the free loop space over the path component of `γ₀`, with
coefficients in the DG local system of `p`, is the homology of the part of `Z` over this component,
over every commutative ring. -/
def fibrationHomologyIso :
    (S.homologyFunctor m).obj (fibrationLocalSystem k p γ₀) ≅
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (p ⁻¹' pathComponent γ₀))).homology m :=
  have := S.isIso_fibrationHomologyMap
    (p := p.comp (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀))) m fun z ↦ z.property
  (asIso ((S.homologyFunctor m).map (fibrationLocalSystemMap k
    (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl))).symm ≪≫
      asIso (S.fibrationHomologyMap (p.comp (ContinuousMap.subtypeVal _)) m)

/-- The isomorphism `fibrationHomologyIso`, after the map induced by the inclusion of the part of
`Z` over the path component of `γ₀`, is the fibration comparison of the restriction of `p` to this
part. As that map is an isomorphism (`isIso_homologyFunctor_map_subtypeVal`), this determines
`fibrationHomologyIso`. -/
@[reassoc (attr := simp)]
theorem homologyFunctor_map_subtypeVal_comp_fibrationHomologyIso_hom :
    (S.homologyFunctor m).map (fibrationLocalSystemMap k
        (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl) ≫
      (S.fibrationHomologyIso p m).hom =
        S.fibrationHomologyMap (p.comp (ContinuousMap.subtypeVal _)) m := by
  rw [fibrationHomologyIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
    IsIso.hom_inv_id_assoc]

/-- The isomorphism `fibrationHomologyIso`, followed by the map induced by the inclusion of the part
of `Z` over the path component of `γ₀`, is the fibration comparison. -/
@[reassoc (attr := simp)]
theorem fibrationHomologyIso_hom_comp_homologyMap_subtypeVal :
    (S.fibrationHomologyIso p m).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)))) m =
      S.fibrationHomologyMap p m := by
  classical
  rw [← cancel_epi ((S.homologyFunctor m).map (fibrationLocalSystemMap k
      (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl)),
    homologyFunctor_map_subtypeVal_comp_fibrationHomologyIso_hom_assoc,
    directLimitHomology_map_directLimitFibrationHomologyMap]

/-- **Naturality in maps over `𝓛M`** of the isomorphism `fibrationHomologyIso`: for a map
`l : Z → Z'` over `𝓛M`, the map of DG Morse homology induced by the morphism of DG local systems of
`l` corresponds to the map which `l` induces on the homology of the parts of `Z` and `Z'` over the
path component of `γ₀`. -/
@[reassoc]
theorem homologyFunctor_map_fibrationHomologyIso_hom {Z' : Type} [TopologicalSpace Z']
    {q : C(Z', MooreFreeLoopSpace M)} {p : C(Z, MooreFreeLoopSpace M)} (l : C(Z, Z'))
    (hl : q.comp l = p) :
    (S.homologyFunctor m).map (fibrationLocalSystemMap k l hl) ≫ (S.fibrationHomologyIso q m).hom =
      (S.fibrationHomologyIso p m).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (l.mapsToRestrict (show MapsTo l (p ⁻¹' pathComponent γ₀)
          (q ⁻¹' pathComponent γ₀) from fun z hz ↦
            mem_preimage.2 ((DFunLike.congr_fun hl z).symm ▸ hz))))) m := by
  classical
  have h : MapsTo l (p ⁻¹' pathComponent γ₀) (q ⁻¹' pathComponent γ₀) := fun z hz ↦
    mem_preimage.2 ((DFunLike.congr_fun hl z).symm ▸ hz)
  have hl' : (q.comp (ContinuousMap.subtypeVal _)).comp (l.mapsToRestrict h) =
      p.comp (ContinuousMap.subtypeVal _) := by
    rw [ContinuousMap.comp_assoc, ContinuousMap.subtypeVal_comp_mapsToRestrict,
      ← ContinuousMap.comp_assoc, hl]
  have hmap : fibrationLocalSystemMap k (b := γ₀) (ContinuousMap.subtypeVal _) rfl ≫
        fibrationLocalSystemMap k l hl =
      fibrationLocalSystemMap k (l.mapsToRestrict h) hl' ≫
        fibrationLocalSystemMap k (ContinuousMap.subtypeVal _) rfl := by
    simp only [← fibrationLocalSystemMap_comp, ContinuousMap.subtypeVal_comp_mapsToRestrict]
  rw [← cancel_epi ((S.homologyFunctor m).map (fibrationLocalSystemMap k
      (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl)), ← Functor.map_comp_assoc, hmap,
    Functor.map_comp_assoc, homologyFunctor_map_subtypeVal_comp_fibrationHomologyIso_hom,
    homologyFunctor_map_subtypeVal_comp_fibrationHomologyIso_hom_assoc,
    directLimitHomology_map_directLimitFibrationHomologyMap]

/-- **The isomorphism `fibrationHomologyIso` does not depend on the choices**: the isomorphism
between the DG Morse homologies of two DG Morse cell systems with the same cut-off carries the
isomorphism of one to that of the other. -/
@[reassoc (attr := simp)]
theorem homologyFunctorIso_hom_app_fibrationHomologyIso_hom :
    (S.homologyFunctorIso S' m).hom.app (fibrationLocalSystem k p γ₀) ≫
      (S'.fibrationHomologyIso p m).hom = (S.fibrationHomologyIso p m).hom := by
  classical
  rw [← cancel_epi ((S.homologyFunctor m).map (fibrationLocalSystemMap k
      (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl)), NatTrans.naturality_assoc,
    homologyFunctor_map_subtypeVal_comp_fibrationHomologyIso_hom,
    homologyFunctor_map_subtypeVal_comp_fibrationHomologyIso_hom,
    directLimitHomologyIso_hom_app_directLimitFibrationHomologyMap]

end TauCeti.Manifold.FreeLoopDGMorseCellSystem
