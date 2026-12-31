/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap.Fibration
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.DirectLimit
import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomotopyEquiv
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.MooreReplacement
import TauCeti.CategoryTheory.Limits.Sequential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.Fibration
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Fibration

/-!
# The fibration theorem for the free loop space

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
(`TauCeti.DGMorseRegionDatum.latourCellChains`), and the second is induced by the projection.
The first map is an isomorphism by the fibration theorem for a region of a closed manifold. When `p`
maps to the component of `γ₀`, the homotopy pullbacks to the `Wₙ` are those to the whole energy
carriers (`TauCeti.Manifold.freeLoopRegionPullbackIso`), whose homologies have
colimit `Hₘ(Z') ≅ Hₘ(Z)`, because compact families of loops are approximated by closed broken
geodesics (`TauCeti.Manifold.isColimitMapCoconeCubicalHomologyPullbackCyclicDiscreteEnergyCocone`).

## Main definitions

* `TauCeti.Manifold.FreeLoopDGMorseSystem.fibrationHomologyMap`: the comparison map.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.fibrationHomologyIso`: the isomorphism of the DG Morse
  homology with the homology of the part of `Z` over the path component of `γ₀`.

## Main results

* `TauCeti.Manifold.FreeLoopDGMorseSystem.toHomology_app_fibrationHomologyMap`: the comparison on
  the finite approximations.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.homologyFunctor_map_fibrationHomologyMap`: the comparison
  is natural in maps over `𝓛M`.
* `TauCeti.Manifold.FreeLoopDGMorseSystem.isIso_homotopyPullbackHomologyMap`: the comparison of a
  finite approximation with the homotopy pullback of `p` is an isomorphism.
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

open AlgebraicTopology Bundle CategoryTheory CategoryTheory.Limits HomologicalComplex Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold.FreeLoopDGMorseSystem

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
  {hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)} {k : Type} [CommRing k] [Subsingleton kˣ]
  {γ₀ : MooreFreeLoopSpace M} (S : FreeLoopDGMorseSystem hr k γ₀)
  {Z : Type} [TopologicalSpace Z] (p : C(Z, MooreFreeLoopSpace M)) (m : ℕ)

/-! ### The comparison map -/

open scoped Classical in
/-- The comparison at the stage `n`: from the DG Morse homology of the region with `n + 1` vertices
to the homology of the total space `Z`, through the homotopy pullback of `p` along the closed broken
geodesics. -/
private def stageHomologyMap (n : ℕ) :
    ((S.datum n).complexFunctor.obj (fibrationLocalSystem k p γ₀)).homology (-m) ⟶
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology m :=
  (S.datum n).latourCellChains.homotopyPullbackHomologyMap p m ≫
    homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom ((MooreReplacement.proj p).comp
      (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p))))) m

open scoped Classical in
/-- The comparisons at the stages are compatible with the direct maps. -/
private theorem homologyMap_hom_comp_stageHomologyMap (n : ℕ) :
    homologyMap ((S.directMapDatum n).hom.app (fibrationLocalSystem k p γ₀)) (-m) ≫
      S.stageHomologyMap p m (n + 1) = S.stageHomologyMap p m n := by
  have h : ((MooreReplacement.proj p).comp (ContinuousMap.pullbackSnd _
      (MooreReplacement.endpoint p))).comp (MooreReplacementPullback.mapTrack p
        (repeatFirstVertexHomotopy hr S.sqrt_two_mul_cutoff_lt n (pathComponent γ₀))) =
      (MooreReplacement.proj p).comp (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p)) :=
    ContinuousMap.ext fun y ↦ by simp
  rw [stageHomologyMap, stageHomologyMap,
    DGMorseRegionDatum.DirectMapDatum.homologyMap_hom_app_homotopyPullbackHomologyMap_assoc,
    ← homologyMap_comp, ← Functor.map_comp, ← TopCat.ofHom_comp, h]

/-- **The fibration comparison of the free loop space.** For a map `p : Z → 𝓛M`, this is the map
from the DG Morse homology of the free loop space, with coefficients in the DG local system of `p`
at `γ₀`, to the homology of `Z`. On a finite approximation `Wₙ` it is the comparison with the
homology of the homotopy pullback of `p` along the closed broken geodesics, followed by the
projection to `Z` (`TauCeti.Manifold.FreeLoopDGMorseSystem.toHomology_app_fibrationHomologyMap`). -/
def fibrationHomologyMap :
    (S.homologyFunctor m).obj (fibrationLocalSystem k p γ₀) ⟶
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology m :=
  S.desc (S.stageHomologyMap p m) (S.homologyMap_hom_comp_stageHomologyMap p m)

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
            (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p))))) m :=
  S.toHomology_desc _ _ n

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
  refine S.hom_ext fun n ↦ ?_
  have h := (S.toHomology n m).naturality_assoc (fibrationLocalSystemMap k (b := γ₀) l hl)
    (S.fibrationHomologyMap q m)
  rw [Functor.comp_map, homologyFunctor_map] at h
  have hl' : ((MooreReplacement.proj q).comp (ContinuousMap.pullbackSnd _
      (MooreReplacement.endpoint q))).comp (MooreReplacementPullback.mapOver
        (freeLoopRegionMap hr S.sqrt_two_mul_cutoff_lt n (pathComponent γ₀)) l hl) =
      l.comp ((MooreReplacement.proj p).comp
        (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p))) :=
    ContinuousMap.ext fun y ↦ by simp
  rw [← h, toHomology_app_fibrationHomologyMap, toHomology_app_fibrationHomologyMap_assoc,
    DGMorseRegionDatum.CellChains.homologyMap_complexFunctor_map_homotopyPullbackHomologyMap_assoc]
  simp only [← homologyMap_comp, ← Functor.map_comp, ← TopCat.ofHom_comp]
  rw [hl']

/-! ### The fibration theorem -/

section Component

variable {p}

variable (n : ℕ)

omit [CompactSpace M] in
/-- A path component is a union of path components. -/
private theorem pathComponent_subset_of_mem (γ : MooreFreeLoopSpace M) (h : γ ∈ pathComponent γ₀) :
    pathComponent γ ⊆ pathComponent γ₀ :=
  (pathComponent_congr h).subset

variable (p) in
open scoped Classical in
/-- **The fibration theorem on a finite approximation**: the comparison of the DG Morse datum of the
region with `n + 1` vertices with the homology of the homotopy pullback of `p` along the closed
broken geodesics is an isomorphism, for every `p`. -/
theorem isIso_homotopyPullbackHomologyMap :
    IsIso ((S.datum n).latourCellChains.homotopyPullbackHomologyMap p m) :=
  (S.datum n).latourCellChains.isIso_homotopyPullbackHomologyMap
    (DGMorseRegionDatum.isSublevelRegion_iff.2 ⟨_, S.setOf_morseFunction_lt_cutoff n ▸ fun _ hq ↦
      ((mem_freeLoopRegion hr S.sqrt_two_mul_cutoff_lt).1 hq).choose,
    fun _ hq _ hq' ↦ mem_freeLoopRegion_of_joinedIn hr S.sqrt_two_mul_cutoff_lt
      pathComponent_subset_of_mem (S.setOf_morseFunction_lt_cutoff n ▸ hq') hq⟩) p m

open scoped Classical in
/-- The comparison at a stage, as an isomorphism to the homology of the stage of the topological
colimit. -/
private def stageHomologyIso (hp : ∀ z, p z ∈ pathComponent γ₀) :
    ((S.datum n).complexFunctor.obj (fibrationLocalSystem k p γ₀)).homology (-m) ≅
      (((cyclicDiscreteEnergyCocone hr S.sqrt_two_mul_cutoff_lt).pullbackFunctor
        (cyclicDiscreteEnergyCoconeEndpoint hr S.sqrt_two_mul_cutoff_lt p)) ⋙
          cubicalHomology k m).obj n :=
  have := S.isIso_homotopyPullbackHomologyMap p m n
  asIso ((S.datum n).latourCellChains.homotopyPullbackHomologyMap p m) ≪≫
    (cubicalHomology k m).mapIso
      (freeLoopRegionPullbackIso hr S.sqrt_two_mul_cutoff_lt n pathComponent_subset_of_mem hp)

open scoped Classical in
private theorem stageHomologyIso_hom (hp : ∀ z, p z ∈ pathComponent γ₀) :
    (S.stageHomologyIso m n hp).hom = (S.datum n).latourCellChains.homotopyPullbackHomologyMap p m ≫
      (cubicalHomology k m).map (freeLoopRegionPullbackIso hr S.sqrt_two_mul_cutoff_lt n
        pathComponent_subset_of_mem hp).hom :=
  rfl

open scoped Classical in
/-- Followed by the projection of the stage to the replacement, the comparison at a stage is the
comparison of the DG Morse datum followed by the projection of the homotopy pullback. -/
private theorem stageHomologyIso_hom_comp_ι (hp : ∀ z, p z ∈ pathComponent γ₀) :
    (S.stageHomologyIso m n hp).hom ≫ ((cubicalHomology k m).mapCocone
        ((cyclicDiscreteEnergyCocone hr S.sqrt_two_mul_cutoff_lt).pullback
          (cyclicDiscreteEnergyCoconeEndpoint hr S.sqrt_two_mul_cutoff_lt p))).ι.app n =
      (S.datum n).latourCellChains.homotopyPullbackHomologyMap p m ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
          (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p)))) m := by
  rw [stageHomologyIso_hom, Category.assoc, Functor.mapCocone_ι_app, ← Functor.map_comp,
    freeLoopRegionPullbackIso_hom_comp_ι]
  -- The target on the left is the apex of the cocone, which is the homology of the replacement by
  -- definition only, so `rw [cubicalHomology_map]` fails here.
  exact congrArg (fun f ↦ (S.datum n).latourCellChains.homotopyPullbackHomologyMap p m ≫ f)
    (cubicalHomology_map k m _)

open scoped Classical in
/-- The comparisons at the stages carry the direct maps to the maps of the topological sequence. -/
private theorem stageHomologyIso_hom_comp_map (hp : ∀ z, p z ∈ pathComponent γ₀) :
    homologyMap ((S.directMapDatum n).hom.app (fibrationLocalSystem k p γ₀)) (-m) ≫
      (S.stageHomologyIso m (n + 1) hp).hom = (S.stageHomologyIso m n hp).hom ≫
        (((cyclicDiscreteEnergyCocone hr S.sqrt_two_mul_cutoff_lt).pullbackFunctor
          (cyclicDiscreteEnergyCoconeEndpoint hr S.sqrt_two_mul_cutoff_lt p)) ⋙
            cubicalHomology k m).map (homOfLE n.le_succ) := by
  have h : (cubicalHomology k m).map (TopCat.ofHom (MooreReplacementPullback.mapTrack p
      (repeatFirstVertexHomotopy hr S.sqrt_two_mul_cutoff_lt n (pathComponent γ₀)))) =
      (cubicalHomology k m).map (TopCat.ofHom (ContinuousMap.mapPullbackFst _
        (congrArg (⇑) (freeLoopRegionMap_comp_repeatFirstVertex hr S.sqrt_two_mul_cutoff_lt n
          (pathComponent γ₀))) (MooreReplacement.endpoint p))) := by
    rw [cubicalHomology_map, cubicalHomology_map]
    -- The tracks of the constant homotopy can be left out.
    exact TopCat.Homotopy.congr_homologyMap_normalizedCubicalChainComplex
      (MooreReplacementPullback.homotopic_mapTrack_mapPullbackFst p (.refl _) _ (fun x ↦ by
        rw [repeatFirstVertexHomotopy_apply, ← freeLoopRegionMap_comp_repeatFirstVertex,
          ContinuousMap.comp_apply, ContinuousMap.Homotopy.refl_apply])).some m
  rw [stageHomologyIso_hom, stageHomologyIso_hom,
    DGMorseRegionDatum.DirectMapDatum.homologyMap_hom_app_homotopyPullbackHomologyMap_assoc,
    Category.assoc, ← cubicalHomology_map, Functor.comp_map _ (cubicalHomology k m), h,
    ← Functor.map_comp, ← Functor.map_comp, freeLoopRegionPullbackIso_hom_comp_map]

/-- **The fibration theorem for the free loop space.** Let `p : Z → 𝓛M` map to the path component of
`γ₀`. Over a ring whose only unit is `1`, the fibration comparison is an isomorphism from the DG
Morse homology of the free loop space, with coefficients in the DG local system of `p`, to the
homology of `Z`. -/
theorem isIso_fibrationHomologyMap (hp : ∀ z, p z ∈ pathComponent γ₀) :
    IsIso (S.fibrationHomologyMap p m) := by
  classical
  have := quasiIso_normalizedCubicalChainComplex_map_proj k p
  -- By definition, the apex of `Cocone.pullback` is the total space, here the replacement of `p`,
  -- and that of `mapCocone` is its image. The type of `q` has this apex, as in the criterion.
  let q : ((cubicalHomology k m).mapCocone ((cyclicDiscreteEnergyCocone hr
      S.sqrt_two_mul_cutoff_lt).pullback (cyclicDiscreteEnergyCoconeEndpoint hr
        S.sqrt_two_mul_cutoff_lt p))).pt ≅
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology m :=
    isoOfQuasiIsoAt ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom (MooreReplacement.proj p))) m
  refine (isColimitMapCoconeCubicalHomologyPullbackCyclicDiscreteEnergyCocone hr m
      S.sqrt_two_mul_cutoff_lt S.cutoff_pos
      (serreFibrations_cyclicDiscreteEnergyCoconeEndpoint hr _ p) k).isIso_of_nat
    _ (fun n ↦ (S.toHomology n m).app (fibrationLocalSystem k p γ₀))
    (fun n ↦ S.homologyMap_hom_comp_toHomology n m _) (fun h ↦ S.hom_ext h)
    (fun n ↦ S.stageHomologyIso m n hp) (fun n ↦ S.stageHomologyIso_hom_comp_map m n hp) _
    q fun n ↦ ?_
  have hq : q.hom = homologyMap ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom (MooreReplacement.proj p))) m := isoOfQuasiIsoAt_hom _ _
  rw [toHomology_app_fibrationHomologyMap, TopCat.ofHom_comp, Functor.map_comp, homologyMap_comp,
    ← Category.assoc, ← stageHomologyIso_hom_comp_ι, ← hq]
  -- The object in the middle is the apex of the cocone in one factor and the homology of the
  -- replacement in the other. They agree by definition only, so `rw [Category.assoc]` fails here.
  exact Category.assoc _ _ _

end Component

omit [CompactSpace M] [Subsingleton kˣ] in
/-- The map of DG local systems at `γ₀` induced by the inclusion of the part of `Z` over the path
component of `γ₀` is a quasi-isomorphism. -/
private theorem isQuasiIso_fibrationLocalSystemMap_subtypeVal_pathComponent :
    DGRightModuleCat.IsQuasiIso (fibrationLocalSystemMap k (b := γ₀) (p' := p)
      (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl) :=
  isQuasiIso_fibrationLocalSystemMap_subtypeVal k p γ₀ fun _ h ↦ mem_pathComponent_iff.2 h.symm

/-- The map of DG Morse homology induced by the inclusion of the part of `Z` over the path component
of `γ₀` is an isomorphism. -/
instance isIso_homologyFunctor_map_subtypeVal :
    IsIso ((S.homologyFunctor m).map (fibrationLocalSystemMap k (b := γ₀) (p' := p)
      (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl)) :=
  S.isIso_homologyFunctor_map (isQuasiIso_fibrationLocalSystemMap_subtypeVal_pathComponent p) m

/-- **The DG Morse homology of the free loop space with coefficients in a fibration.** For a map
`p : Z → 𝓛M`, the DG Morse homology of the free loop space over the path component of `γ₀`, with
coefficients in the DG local system of `p`, is the homology of the part of `Z` over this component,
over a ring whose only unit is `1`. -/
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
  rw [← cancel_epi ((S.homologyFunctor m).map (fibrationLocalSystemMap k
      (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl)),
    homologyFunctor_map_subtypeVal_comp_fibrationHomologyIso_hom_assoc,
    homologyFunctor_map_fibrationHomologyMap]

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
    homologyFunctor_map_fibrationHomologyMap]

end TauCeti.Manifold.FreeLoopDGMorseSystem
