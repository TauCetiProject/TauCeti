/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.CellSystem.Fibration
import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomotopyEquiv

/-!
# The fibration theorem for the free loop space along counts of continuation trajectories

Let `M` be a closed Riemannian manifold, `𝓛M` its free loop space, `γ₀` a free loop, and `p : Z →
𝓛M` a map, for instance a fibration over `𝓛M`. The chains on the homotopy fibre of `p` over `γ₀`
form a DG local system on `(𝓛M, γ₀)` (`TauCeti.fibrationLocalSystem`). This file proves that the DG
Morse homology of the free loop space (`TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctor`)
with coefficients in this DG local system is the homology of the part of `Z` over the path component
of `γ₀`,

`HMₘ(𝓛M; C_*(fibre of p)) ≅ Hₘ(p⁻¹(pathComponent γ₀))`

(`TauCeti.Manifold.FreeLoopDGMorseSystem.fibrationHomologyIso`). The restriction to the component is
necessary, because the finite approximations `Wₙ` of a DG Morse system only see the component of
`γ₀`. As for DG Morse systems, the coefficients are in a ring whose only unit is `1`, such as
`ZMod 2`.

The isomorphism is induced by a comparison map to the homology of `Z`, defined for every `p`
(`TauCeti.Manifold.FreeLoopDGMorseSystem.fibrationHomologyMap`). The DG Morse homology is the direct
limit of the DG Morse homologies of the approximations. On `Wₙ` the comparison is the composite

`HMₘ(Wₙ; C_*(fibre of p)) → Hₘ(Wₙ ×_{𝓛M} Z') → Hₘ(Z)`,

where `Z'` is the Moore-path replacement of `p` by a fibration, `Wₙ` maps to `𝓛M` by closed broken
geodesics, the first map is the fibration comparison of the DG Morse datum on `Wₙ`
(`TauCeti.DGMorseRegionDatum.CellChains.homotopyPullbackHomologyMap`) for the chosen cell chains
(`TauCeti.DGMorseRegionDatum.latourCellChains`), and the second is induced by the projection. The
composite is the map `TauCeti.DGMorseRegionDatum.CellChains.totalSpaceHomologyMap` of the datum.

These statements are deduced from those for DG Morse cell systems, which hold over every commutative
ring (`TauCeti.Manifold.FreeLoopDGMorseCellSystem.fibrationHomologyMap`,
`TauCeti.Manifold.FreeLoopDGMorseCellSystem.fibrationHomologyIso`), through the isomorphism of the
DG Morse homology of a DG Morse system with that of its cell system
(`TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctorIsoCellSystem`).

## Main definitions

* `TauCeti.Manifold.FreeLoopDGMorseSystem.fibrationHomologyMap`: the comparison map.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.fibrationHomologyIso`: the isomorphism of the DG Morse
  homology with the homology of the part of `Z` over the path component of `γ₀`.

## Main results

In the namespace `TauCeti.Manifold.FreeLoopDGMorseSystem`:

* `homologyFunctorIsoCellSystem_hom_app_fibrationHomologyMap`: the comparison is that of the cell
  system.
* `homologyFunctorIsoCellSystem_hom_app_fibrationHomologyIso_hom`: the isomorphism is that of the
  cell system.
* `toHomology_app_fibrationHomologyMap`: the comparison on the finite approximations.
* `homologyFunctor_map_fibrationHomologyMap`: the comparison is natural in maps over `𝓛M`.
* `isIso_homotopyPullbackHomologyMap`: the comparison of a finite approximation with the homotopy
  pullback of `p` is an isomorphism.
* `isIso_fibrationHomologyMap`: the comparison is an isomorphism when `p` maps to the path component
  of `γ₀`.
* `isIso_homologyFunctor_map_subtypeVal`: the DG Morse homology only depends on the part of `Z` over
  the path component of `γ₀`.
* `homologyFunctor_map_subtypeVal_comp_fibrationHomologyIso_hom`,
  `fibrationHomologyIso_hom_comp_homologyMap_subtypeVal` and
  `homologyFunctor_map_fibrationHomologyIso_hom`: the characterization of the isomorphism by the
  comparison map, and its naturality in maps over `𝓛M`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1) and
  Chapter 13 (Propositions 13.2.3 and 13.2.5, Definition 13.3.1).
-/

public section

noncomputable section

open Bundle CategoryTheory HomologicalComplex Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold.FreeLoopDGMorseSystem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] {r : ℝ}
  {hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)} {k : Type} [CommRing k] [Subsingleton kˣ]
  {γ₀ : MooreFreeLoopSpace M} (S : FreeLoopDGMorseSystem hr k γ₀)
  {Z : Type} [TopologicalSpace Z] (p : C(Z, MooreFreeLoopSpace M)) (m : ℕ)

/-! ### The comparison map -/

/-- **The fibration comparison of the free loop space.** For a map `p : Z → 𝓛M`, this is the map
from the DG Morse homology of the free loop space, with coefficients in the DG local system of `p`
at `γ₀`, to the homology of `Z`. On a finite approximation `Wₙ` it is the map to the homology of `Z`
of the DG Morse datum on `Wₙ`
(`TauCeti.Manifold.FreeLoopDGMorseSystem.toHomology_app_fibrationHomologyMap`). -/
def fibrationHomologyMap :
    (S.homologyFunctor m).obj (fibrationLocalSystem k p γ₀) ⟶
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology m :=
  (S.homologyFunctorIsoCellSystem m).hom.app _ ≫ S.toCellSystem.fibrationHomologyMap p m

/-- The fibration comparison of a DG Morse system is that of its cell system, under the isomorphism
of their DG Morse homologies. -/
@[reassoc (attr := simp)]
theorem homologyFunctorIsoCellSystem_hom_app_fibrationHomologyMap :
    (S.homologyFunctorIsoCellSystem m).hom.app (fibrationLocalSystem k p γ₀) ≫
      S.toCellSystem.fibrationHomologyMap p m = S.fibrationHomologyMap p m :=
  (rfl)

open scoped Classical in
/-- On a finite approximation, the fibration comparison of the free loop space is the map from the
DG Morse homology of the datum to the homology of the total space `Z`
(`TauCeti.DGMorseRegionDatum.CellChains.totalSpaceHomologyMap`). -/
@[reassoc (attr := simp)]
theorem toHomology_app_fibrationHomologyMap (n : ℕ) :
    (S.toHomology n m).app (fibrationLocalSystem k p γ₀) ≫ S.fibrationHomologyMap p m =
      (S.datum n).latourCellChains.totalSpaceHomologyMap p m := by
  rw [fibrationHomologyMap, ← Category.assoc, ← NatTrans.comp_app,
    toHomology_comp_homologyFunctorIsoCellSystem_hom,
    DGMorseRegionDatum.CellChains.toDirectLimitHomology_app_directLimitFibrationHomologyMap]

/-- **Naturality in maps over `𝓛M`** of the fibration comparison: for a map `l : Z → Z'` over `𝓛M`,
the map of DG Morse homology induced by the morphism of DG local systems of `l` corresponds to the
map which `l` induces from the homology of `Z` to that of `Z'`. -/
@[reassoc]
theorem homologyFunctor_map_fibrationHomologyMap {Z' : Type} [TopologicalSpace Z']
    {q : C(Z', MooreFreeLoopSpace M)} {p : C(Z, MooreFreeLoopSpace M)} (l : C(Z, Z'))
    (hl : q.comp l = p) :
    (S.homologyFunctor m).map (fibrationLocalSystemMap k l hl) ≫ S.fibrationHomologyMap q m =
      S.fibrationHomologyMap p m ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l)) m := by
  classical
  rw [fibrationHomologyMap, fibrationHomologyMap, NatTrans.naturality_assoc, Category.assoc,
    DGMorseRegionDatum.CellChains.directLimitHomology_map_directLimitFibrationHomologyMap]

/-! ### The fibration theorem -/

open scoped Classical in
/-- **The fibration theorem on a finite approximation**: the comparison of the DG Morse datum of the
region with `n + 1` vertices with the homology of the homotopy pullback of `p` along the closed
broken geodesics is an isomorphism, for every `p`. -/
theorem isIso_homotopyPullbackHomologyMap (n : ℕ) :
    IsIso ((S.datum n).latourCellChains.homotopyPullbackHomologyMap p m) :=
  (S.datum n).latourCellChains.isIso_homotopyPullbackHomologyMap
    ((S.datum n).isSublevelRegion_freeLoopRegion hr S.sqrt_two_mul_cutoff_lt
      (fun _ hγ ↦ (pathComponent_congr hγ).subset) (S.setOf_morseFunction_lt_cutoff n)) p m

variable {p} in
/-- **The fibration theorem for the free loop space.** Let `p : Z → 𝓛M` map to the path component of
`γ₀`. Over a ring whose only unit is `1`, the fibration comparison is an isomorphism from the DG
Morse homology of the free loop space, with coefficients in the DG local system of `p`, to the
homology of `Z`. -/
theorem isIso_fibrationHomologyMap (hp : ∀ z, p z ∈ pathComponent γ₀) :
    IsIso (S.fibrationHomologyMap p m) := by
  have := S.toCellSystem.isIso_fibrationHomologyMap m hp
  rw [fibrationHomologyMap]
  infer_instance

/-- The map of DG Morse homology induced by the inclusion of the part of `Z` over the path component
of `γ₀` is an isomorphism. -/
instance isIso_homologyFunctor_map_subtypeVal :
    IsIso ((S.homologyFunctor m).map (fibrationLocalSystemMap k (b := γ₀) (p' := p)
      (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl)) :=
  have h : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemMap k (b := γ₀) (p' := p)
      (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl) :=
    isQuasiIso_fibrationLocalSystemMap_subtypeVal k p γ₀ fun _ h ↦ mem_pathComponent_iff.2 h.symm
  S.isIso_homologyFunctor_map h m

/-- **The DG Morse homology of the free loop space with coefficients in a fibration.** For a map
`p : Z → 𝓛M`, the DG Morse homology of the free loop space over the path component of `γ₀`, with
coefficients in the DG local system of `p`, is the homology of the part of `Z` over this component,
over a ring whose only unit is `1`. -/
def fibrationHomologyIso :
    (S.homologyFunctor m).obj (fibrationLocalSystem k p γ₀) ≅
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (p ⁻¹' pathComponent γ₀))).homology m :=
  (S.homologyFunctorIsoCellSystem m).app _ ≪≫ S.toCellSystem.fibrationHomologyIso p m

/-- The isomorphism `fibrationHomologyIso` of a DG Morse system is that of its cell system, under
the isomorphism of their DG Morse homologies. -/
@[reassoc (attr := simp)]
theorem homologyFunctorIsoCellSystem_hom_app_fibrationHomologyIso_hom :
    (S.homologyFunctorIsoCellSystem m).hom.app (fibrationLocalSystem k p γ₀) ≫
      (S.toCellSystem.fibrationHomologyIso p m).hom = (S.fibrationHomologyIso p m).hom :=
  (rfl)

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
  rw [fibrationHomologyIso, Iso.trans_hom, Iso.app_hom, NatTrans.naturality_assoc,
    FreeLoopDGMorseCellSystem.homologyFunctor_map_subtypeVal_comp_fibrationHomologyIso_hom,
    homologyFunctorIsoCellSystem_hom_app_fibrationHomologyMap]

/-- The isomorphism `fibrationHomologyIso`, followed by the map induced by the inclusion of the part
of `Z` over the path component of `γ₀`, is the fibration comparison. -/
@[reassoc (attr := simp)]
theorem fibrationHomologyIso_hom_comp_homologyMap_subtypeVal :
    (S.fibrationHomologyIso p m).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)))) m =
      S.fibrationHomologyMap p m := by
  rw [fibrationHomologyIso, Iso.trans_hom, Iso.app_hom, Category.assoc,
    FreeLoopDGMorseCellSystem.fibrationHomologyIso_hom_comp_homologyMap_subtypeVal,
    homologyFunctorIsoCellSystem_hom_app_fibrationHomologyMap]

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
  rw [fibrationHomologyIso, fibrationHomologyIso, Iso.trans_hom, Iso.trans_hom, Iso.app_hom,
    Iso.app_hom, NatTrans.naturality_assoc, Category.assoc,
    FreeLoopDGMorseCellSystem.homologyFunctor_map_fibrationHomologyIso_hom]

end TauCeti.Manifold.FreeLoopDGMorseSystem
