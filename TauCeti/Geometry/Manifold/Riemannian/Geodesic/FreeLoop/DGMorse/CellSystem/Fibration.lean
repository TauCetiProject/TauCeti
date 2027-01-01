/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectLimit.Fibration
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.CellSystem
import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomotopyEquiv
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.MooreReplacement
import TauCeti.CategoryTheory.Limits.Sequential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.Fibration
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Fibration

/-!
# The fibration theorem for the free loop space over every commutative ring

Let `M` be a closed Riemannian manifold, `𝓛M` its free loop space, `γ₀` a free loop, and `p : Z →
𝓛M` a map, for instance a fibration over `𝓛M`. The chains on the homotopy fibre of `p` over `γ₀`
form a DG local system on `(𝓛M, γ₀)` (`TauCeti.fibrationLocalSystem`). This file proves that, over
every commutative ring, such as `ℤ`, the DG Morse homology of the free loop space
(`TauCeti.Manifold.FreeLoopDGMorseCellSystem.homologyFunctor`) with coefficients in this DG local
system is the homology of the part of `Z` over the path component of `γ₀`,

`HMₘ(𝓛M; C_*(fibre of p)) ≅ Hₘ(p⁻¹(pathComponent γ₀))`

(`TauCeti.Manifold.FreeLoopDGMorseCellSystem.fibrationHomologyIso`). The restriction to the
component is necessary, because the finite approximations `Wₙ` of a DG Morse cell system only see
the component of `γ₀`. The right-hand side involves no choice, so up to isomorphism the left-hand
side does not depend on the radius, the energy cut-off, or the DG Morse data and cell chains.

The isomorphism is induced by a comparison map to the homology of `Z`, defined for every `p`
(`TauCeti.Manifold.FreeLoopDGMorseCellSystem.fibrationHomologyMap`), which is the fibration
comparison of the sequence of the regions `Wₙ`
(`TauCeti.DGMorseRegionDatum.CellChains.directLimitFibrationHomologyMap`). On `Wₙ` it is the
composite

`HMₘ(Wₙ; C_*(fibre of p)) → Hₘ(Wₙ ×_{𝓛M} Z') → Hₘ(Z)`,

where `Z'` is the Moore-path replacement of `p` by a fibration and `Wₙ` maps to `𝓛M` by closed
broken geodesics. The first map is an isomorphism by the fibration theorem for a region of a closed
manifold. When `p` maps to the component of `γ₀`, the homotopy pullbacks to the `Wₙ` are those to
the whole energy carriers (`TauCeti.Manifold.freeLoopRegionPullbackIso`), whose homologies have
colimit `Hₘ(Z') ≅ Hₘ(Z)`, because compact families of loops are approximated by closed broken
geodesics (`TauCeti.Manifold.isColimitMapCoconeCubicalHomologyPullbackCyclicDiscreteEnergyCocone`).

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
* `homologyFunctor_map_subtypeVal_comp_fibrationHomologyIso_hom` and
  `homologyFunctor_map_fibrationHomologyIso_hom`: the characterization of the isomorphism by the
  comparison map, and its naturality in maps over `𝓛M`.
* `homologyFunctorIso_hom_app_fibrationHomologyIso_hom`: the isomorphisms for two DG Morse cell
  systems with the same cut-off agree.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1) and
  Chapter 13 (Propositions 13.2.3 and 13.2.5, Definition 13.3.1).
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory CategoryTheory.Limits HomologicalComplex Metric Set
open TauCeti.DGMorseRegionDatum.CellChains
open scoped ContDiff Manifold

namespace TauCeti.Manifold.FreeLoopDGMorseCellSystem

/-- Normalized cubical homology in degree `m`, as a functor. -/
private abbrev cubicalHomology (k : Type) [CommRing k] (m : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} k :=
  normalizedCubicalChainComplex k ⋙ HomologicalComplex.homologyFunctor _ _ m

/-- The functor `cubicalHomology` sends a map of spaces to the map of homology of the map which it
induces on normalized cubical chains. -/
private theorem cubicalHomology_map (k : Type) [CommRing k] (m : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (cubicalHomology k m).map f = homologyMap ((normalizedCubicalChainComplex k).map f) m := by
  rw [Functor.comp_map, homologyFunctor_map]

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
in the DG local system of `p` at `γ₀`, to the homology of `Z`. It is the fibration comparison of the
direct limit of the regions of closed broken geodesics, whose lemmas apply to it: its values on the
finite approximations are given by
`TauCeti.DGMorseRegionDatum.CellChains.toDirectLimitHomology_app_directLimitFibrationHomologyMap`,
and its naturality in `Z` is
`TauCeti.DGMorseRegionDatum.CellChains.directLimitHomology_map_directLimitFibrationHomologyMap`. -/
abbrev fibrationHomologyMap :
    (S.homologyFunctor m).obj (fibrationLocalSystem k p γ₀) ⟶
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology m :=
  directLimitFibrationHomologyMap S.cellChains S.isSublevelRegion _ p m

/-! ### The fibration theorem -/

section Component

variable {p}

variable (n : ℕ)

omit [CompactSpace M] in
/-- A path component is a union of path components. -/
private theorem pathComponent_subset_of_mem (γ : MooreFreeLoopSpace M) (h : γ ∈ pathComponent γ₀) :
    pathComponent γ ⊆ pathComponent γ₀ :=
  (pathComponent_congr h).subset

open scoped Classical in
/-- The comparison at a stage, as an isomorphism to the homology of the stage of the topological
colimit. -/
private def stageHomologyIso (hp : ∀ z, p z ∈ pathComponent γ₀) :
    ((S.datum n).complexFunctor.obj (fibrationLocalSystem k p γ₀)).homology (-m) ≅
      (((cyclicDiscreteEnergyCocone hr hc).pullbackFunctor
        (cyclicDiscreteEnergyCoconeEndpoint hr hc p)) ⋙ cubicalHomology k m).obj n :=
  have := (S.cellChains n).isIso_homotopyPullbackHomologyMap (S.isSublevelRegion n) p m
  asIso ((S.cellChains n).homotopyPullbackHomologyMap p m) ≪≫
    (cubicalHomology k m).mapIso
      (freeLoopRegionPullbackIso hr hc n pathComponent_subset_of_mem hp)

open scoped Classical in
private theorem stageHomologyIso_hom (hp : ∀ z, p z ∈ pathComponent γ₀) :
    (S.stageHomologyIso m n hp).hom = (S.cellChains n).homotopyPullbackHomologyMap p m ≫
      (cubicalHomology k m).map (freeLoopRegionPullbackIso hr hc n
        pathComponent_subset_of_mem hp).hom :=
  rfl

open scoped Classical in
/-- Followed by the projection of the stage to the replacement, the comparison at a stage is the
comparison of the DG Morse datum followed by the projection of the homotopy pullback. -/
private theorem stageHomologyIso_hom_comp_ι (hp : ∀ z, p z ∈ pathComponent γ₀) :
    (S.stageHomologyIso m n hp).hom ≫ ((cubicalHomology k m).mapCocone
        ((cyclicDiscreteEnergyCocone hr hc).pullback
          (cyclicDiscreteEnergyCoconeEndpoint hr hc p))).ι.app n =
      (S.cellChains n).homotopyPullbackHomologyMap p m ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
          (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p)))) m := by
  rw [stageHomologyIso_hom, Category.assoc, Functor.mapCocone_ι_app, ← Functor.map_comp,
    freeLoopRegionPullbackIso_hom_comp_ι]
  -- The target on the left is the apex of the cocone, which is the homology of the replacement by
  -- definition only, so `rw [cubicalHomology_map]` fails here.
  exact congrArg (fun f ↦ (S.cellChains n).homotopyPullbackHomologyMap p m ≫ f)
    (cubicalHomology_map k m _)

open scoped Classical in
/-- The comparisons at the stages carry the direct maps to the maps of the topological sequence. -/
private theorem stageHomologyIso_hom_comp_map (hp : ∀ z, p z ∈ pathComponent γ₀) :
    ((S.cellChains n).directHomologyMap (S.cellChains (n + 1)) (S.isSublevelRegion (n + 1))
        (.ofHomotopy _ (repeatFirstVertexHomotopy hr hc n (pathComponent γ₀))) (-m)).app
          (fibrationLocalSystem k p γ₀) ≫ (S.stageHomologyIso m (n + 1) hp).hom =
      (S.stageHomologyIso m n hp).hom ≫
        (((cyclicDiscreteEnergyCocone hr hc).pullbackFunctor
          (cyclicDiscreteEnergyCoconeEndpoint hr hc p)) ⋙
            cubicalHomology k m).map (homOfLE n.le_succ) := by
  have h : (cubicalHomology k m).map (TopCat.ofHom ((MooreOverMap.ofHomotopy _
      (repeatFirstVertexHomotopy hr hc n (pathComponent γ₀))).replacementPullbackMap p)) =
      (cubicalHomology k m).map (TopCat.ofHom (ContinuousMap.mapPullbackFst _
        (congrArg (⇑) (freeLoopRegionMap_comp_repeatFirstVertex hr hc n (pathComponent γ₀)))
          (MooreReplacement.endpoint p))) := by
    rw [cubicalHomology_map, cubicalHomology_map]
    -- The tracks of the constant homotopy can be left out.
    exact TopCat.Homotopy.congr_homologyMap_normalizedCubicalChainComplex
      (MooreOverMap.homotopic_replacementPullbackMap_ofHomotopy (.refl _) _ (fun x ↦ by
        rw [repeatFirstVertexHomotopy_apply, ← freeLoopRegionMap_comp_repeatFirstVertex,
          ContinuousMap.comp_apply, ContinuousMap.Homotopy.refl_apply]) p).some m
  rw [stageHomologyIso_hom, stageHomologyIso_hom,
    directHomologyMap_app_homotopyPullbackHomologyMap_assoc,
    Category.assoc, ← cubicalHomology_map, Functor.comp_map _ (cubicalHomology k m), h,
    ← Functor.map_comp, ← Functor.map_comp, freeLoopRegionPullbackIso_hom_comp_map]

/-- **The fibration theorem for the free loop space**, over every commutative ring. Let
`p : Z → 𝓛M` map to the path component of `γ₀`. The fibration comparison is an isomorphism from the
DG Morse homology of the free loop space, with coefficients in the DG local system of `p`, to the
homology of `Z`. -/
theorem isIso_fibrationHomologyMap (hp : ∀ z, p z ∈ pathComponent γ₀) :
    IsIso (S.fibrationHomologyMap p m) := by
  classical
  have := quasiIso_normalizedCubicalChainComplex_map_proj k p
  -- By definition, the apex of `Cocone.pullback` is the total space, here the replacement of `p`,
  -- and that of `mapCocone` is its image. The type of `q` has this apex, as in the criterion.
  let q : ((cubicalHomology k m).mapCocone ((cyclicDiscreteEnergyCocone hr hc).pullback
      (cyclicDiscreteEnergyCoconeEndpoint hr hc p))).pt ≅
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology m :=
    isoOfQuasiIsoAt ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom (MooreReplacement.proj p))) m
  refine (isColimitMapCoconeCubicalHomologyPullbackCyclicDiscreteEnergyCocone hr m hc S.cutoff_pos
      (serreFibrations_cyclicDiscreteEnergyCoconeEndpoint hr _ p) k).isIso_of_nat
    _ (fun n ↦ (S.toHomology n m).app (fibrationLocalSystem k p γ₀))
    (fun n ↦ NatTrans.congr_app (directHomologyMap_comp_toDirectLimitHomology S.cellChains
      S.isSublevelRegion _ (-m) n) _) (fun h ↦ directLimitHomology_obj_hom_ext h)
    (fun n ↦ S.stageHomologyIso m n hp) (fun n ↦ S.stageHomologyIso_hom_comp_map m n hp) _
    q fun n ↦ ?_
  have hq : q.hom = homologyMap ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom (MooreReplacement.proj p))) m := isoOfQuasiIsoAt_hom _ _
  rw [toDirectLimitHomology_app_directLimitFibrationHomologyMap, TopCat.ofHom_comp,
    Functor.map_comp, homologyMap_comp, ← Category.assoc, ← stageHomologyIso_hom_comp_ι, ← hq]
  -- The object in the middle is the apex of the cocone in one factor and the homology of the
  -- replacement in the other. They agree by definition only, so `rw [Category.assoc]` fails here.
  exact Category.assoc _ _ _

end Component

/-- The map of DG Morse homology induced by the inclusion of the part of `Z` over the path component
of `γ₀` is an isomorphism. -/
instance isIso_homologyFunctor_map_subtypeVal :
    IsIso ((S.homologyFunctor m).map (fibrationLocalSystemMap k (b := γ₀) (p' := p)
      (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl)) := by
  classical
  exact isIso_directLimitHomology_map (isQuasiIso_fibrationLocalSystemMap_subtypeVal k p γ₀
    fun _ h ↦ mem_pathComponent_iff.2 h.symm)

/-- **The DG Morse homology of the free loop space with coefficients in a fibration**, over every
commutative ring. For a map `p : Z → 𝓛M`, the DG Morse homology of the free loop space over the path
component of `γ₀`, with coefficients in the DG local system of `p`, is the homology of the part of
`Z` over this component. -/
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

/-- **The isomorphism of the fibration theorem does not depend on the choices**: the isomorphism
between the DG Morse homologies of two DG Morse cell systems with the same cut-off carries one
isomorphism `fibrationHomologyIso` to the other. -/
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
