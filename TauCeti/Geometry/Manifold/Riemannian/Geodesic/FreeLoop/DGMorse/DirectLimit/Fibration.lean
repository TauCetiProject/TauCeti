/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.CellSystem.Fibration

/-!
# The fibration theorem for DG Morse systems of the free loop space

Let `M` be a closed Riemannian manifold, `𝓛M` its free loop space, `γ₀` a free loop, and `p : Z →
𝓛M` a map, for instance a fibration over `𝓛M`. Over a ring whose only unit is `1`, such as
`ZMod 2`, the DG Morse homology of `𝓛M` can be defined by a DG Morse system
(`TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctor`), whose maps between the finite
approximations count continuation trajectories. This file states the fibration theorem for this
definition: with coefficients in the chains on the homotopy fibre of `p` over `γ₀`, it is the
homology of the part of `Z` over the path component of `γ₀`,

`HMₘ(𝓛M; C_*(fibre of p)) ≅ Hₘ(p⁻¹(pathComponent γ₀))`

(`TauCeti.Manifold.FreeLoopDGMorseSystem.fibrationHomologyIso`).

The theorem is the one for DG Morse cell systems over every commutative ring
(`TauCeti.Manifold.FreeLoopDGMorseCellSystem.fibrationHomologyIso`), transported along the
isomorphism between the two definitions of the DG Morse homology
(`TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctorIsoCellSystem`). What is particular to DG
Morse systems is the description of the comparison map on the finite approximations `Wₙ` in terms of
the maps `TauCeti.Manifold.FreeLoopDGMorseSystem.toHomology`: it is the fibration comparison of the
DG Morse datum on `Wₙ` for the chosen cell chains (`TauCeti.DGMorseRegionDatum.latourCellChains`),
followed by the projection to `Z`.

## Main definitions

* `TauCeti.Manifold.FreeLoopDGMorseSystem.fibrationHomologyMap`: the comparison map.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.fibrationHomologyIso`: the isomorphism of the DG Morse
  homology with the homology of the part of `Z` over the path component of `γ₀`.

## Main results

* `TauCeti.Manifold.FreeLoopDGMorseSystem.toHomology_app_fibrationHomologyMap`: the comparison on
  the finite approximations.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctor_map_fibrationHomologyMap`: the comparison
  is natural in maps over `𝓛M`.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.isIso_fibrationHomologyMap`: the comparison is an
  isomorphism when `p` maps to the path component of `γ₀`.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.isIso_homologyFunctor_map_subtypeVal`: the DG Morse
  homology only depends on the part of `Z` over the path component of `γ₀`.
* `homologyFunctor_map_subtypeVal_comp_fibrationHomologyIso_hom` and
  `homologyFunctor_map_fibrationHomologyIso_hom`, in the namespace
  `TauCeti.Manifold.FreeLoopDGMorseSystem`: the characterization of the isomorphism by the
  comparison map, and its naturality in maps over `𝓛M`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1) and
  Chapter 13 (Propositions 13.2.3 and 13.2.5, Definition 13.3.1).
-/

public section

noncomputable section

open Bundle CategoryTheory HomologicalComplex Metric Set
open TauCeti.DGMorseRegionDatum.CellChains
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
at `γ₀`, to the homology of `Z`. It is the comparison for the cell system of `S`
(`TauCeti.Manifold.FreeLoopDGMorseCellSystem.fibrationHomologyMap`). On a finite approximation `Wₙ`
it is the comparison with the homology of the homotopy pullback of `p` along the closed broken
geodesics, followed by the projection to `Z`
(`TauCeti.Manifold.FreeLoopDGMorseSystem.toHomology_app_fibrationHomologyMap`). -/
def fibrationHomologyMap :
    (S.homologyFunctor m).obj (fibrationLocalSystem k p γ₀) ⟶
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology m :=
  (S.homologyFunctorIsoCellSystem m).hom.app _ ≫ S.toCellSystem.fibrationHomologyMap p m

/-- The isomorphism with the DG Morse homology of the cell system carries the fibration comparison
of the cell system to that of the DG Morse system. -/
@[reassoc (attr := simp)]
theorem homologyFunctorIsoCellSystem_hom_app_fibrationHomologyMap :
    (S.homologyFunctorIsoCellSystem m).hom.app (fibrationLocalSystem k p γ₀) ≫
      S.toCellSystem.fibrationHomologyMap p m = S.fibrationHomologyMap p m :=
  (rfl)

open scoped Classical in
/-- On a finite approximation, the fibration comparison of the free loop space is the comparison of
the DG Morse datum with the homology of the homotopy pullback of `p` along the closed broken
geodesics, followed by the map induced by the projection to `Z`. -/
@[reassoc (attr := simp)]
theorem toHomology_app_fibrationHomologyMap (n : ℕ) :
    (S.toHomology n m).app (fibrationLocalSystem k p γ₀) ≫ S.fibrationHomologyMap p m =
      (S.datum n).latourCellChains.homotopyPullbackHomologyMap p m ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
          ((MooreReplacement.proj p).comp
            (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p))))) m := by
  rw [← homologyFunctorIsoCellSystem_hom_app_fibrationHomologyMap, ← NatTrans.comp_app_assoc,
    toHomology_comp_homologyFunctorIsoCellSystem_hom,
    toDirectLimitHomology_app_directLimitFibrationHomologyMap]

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
  rw [← homologyFunctorIsoCellSystem_hom_app_fibrationHomologyMap,
    ← homologyFunctorIsoCellSystem_hom_app_fibrationHomologyMap, NatTrans.naturality_assoc,
    directLimitHomology_map_directLimitFibrationHomologyMap, Category.assoc]

/-! ### The fibration theorem -/

variable {p} in
/-- **The fibration theorem for the free loop space.** Let `p : Z → 𝓛M` map to the path component of
`γ₀`. Over a ring whose only unit is `1`, the fibration comparison is an isomorphism from the DG
Morse homology of the free loop space, with coefficients in the DG local system of `p`, to the
homology of `Z`. -/
theorem isIso_fibrationHomologyMap (hp : ∀ z, p z ∈ pathComponent γ₀) :
    IsIso (S.fibrationHomologyMap p m) := by
  have := S.toCellSystem.isIso_fibrationHomologyMap m hp
  rw [← homologyFunctorIsoCellSystem_hom_app_fibrationHomologyMap]
  infer_instance

/-- The map of DG Morse homology induced by the inclusion of the part of `Z` over the path component
of `γ₀` is an isomorphism. -/
instance isIso_homologyFunctor_map_subtypeVal :
    IsIso ((S.homologyFunctor m).map (fibrationLocalSystemMap k (b := γ₀) (p' := p)
      (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl)) :=
  (NatIso.isIso_map_iff (S.homologyFunctorIsoCellSystem m) _).2
    (S.toCellSystem.isIso_homologyFunctor_map_subtypeVal p m)

/-- **The DG Morse homology of the free loop space with coefficients in a fibration.** For a map
`p : Z → 𝓛M`, the DG Morse homology of the free loop space over the path component of `γ₀`, with
coefficients in the DG local system of `p`, is the homology of the part of `Z` over this component,
over a ring whose only unit is `1`. -/
def fibrationHomologyIso :
    (S.homologyFunctor m).obj (fibrationLocalSystem k p γ₀) ≅
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (p ⁻¹' pathComponent γ₀))).homology m :=
  (S.homologyFunctorIsoCellSystem m).app _ ≪≫ S.toCellSystem.fibrationHomologyIso p m

/-- The isomorphism with the DG Morse homology of the cell system carries the isomorphism of the
fibration theorem for the cell system to that for the DG Morse system. -/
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
  rw [← homologyFunctorIsoCellSystem_hom_app_fibrationHomologyIso_hom, NatTrans.naturality_assoc,
    FreeLoopDGMorseCellSystem.homologyFunctor_map_subtypeVal_comp_fibrationHomologyIso_hom,
    homologyFunctorIsoCellSystem_hom_app_fibrationHomologyMap]

/-- The isomorphism `fibrationHomologyIso`, followed by the map induced by the inclusion of the part
of `Z` over the path component of `γ₀`, is the fibration comparison. -/
@[reassoc (attr := simp)]
theorem fibrationHomologyIso_hom_comp_homologyMap_subtypeVal :
    (S.fibrationHomologyIso p m).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)))) m =
      S.fibrationHomologyMap p m := by
  rw [← homologyFunctorIsoCellSystem_hom_app_fibrationHomologyIso_hom, Category.assoc,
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
  rw [← homologyFunctorIsoCellSystem_hom_app_fibrationHomologyIso_hom,
    ← homologyFunctorIsoCellSystem_hom_app_fibrationHomologyIso_hom, NatTrans.naturality_assoc,
    FreeLoopDGMorseCellSystem.homologyFunctor_map_fibrationHomologyIso_hom, Category.assoc]

end TauCeti.Manifold.FreeLoopDGMorseSystem
