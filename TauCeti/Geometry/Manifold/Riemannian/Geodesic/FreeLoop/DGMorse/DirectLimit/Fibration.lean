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
import TauCeti.AlgebraicTopology.Singular.Fibration.CompactApproximation
import TauCeti.Topology.Homotopy.SerreFibration.MooreReplacement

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
(`TauCeti.DGMorseRegionDatum.homotopyPullbackHomologyMap`), and the second is induced by the
projection. The first map is an isomorphism by the fibration theorem for a region of a closed
manifold. When `p` maps to the component of `γ₀`, the homologies of the homotopy pullbacks have
colimit `Hₘ(Z') ≅ Hₘ(Z)`, because compact families of loops are approximated by closed broken
geodesics.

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

/-- Let `X` receive compatible maps `t n` from a sequence `A 0 ⟶ A 1 ⟶ ⋯` which determine the maps
out of `X`, and let the sequence be isomorphic to one with colimit `c`. A map `f : X ⟶ Y` is an
isomorphism if it restricts on each `A n` to the leg of `c` followed by an isomorphism `q`. -/
private theorem isIso_of_isColimit_nat {C : Type*} [Category C] {F : ℕ ⥤ C} {c : Cocone F}
    (hc : IsColimit c) {A : ℕ → C} (a : ∀ n, A n ⟶ A (n + 1)) {X Y : C} (t : ∀ n, A n ⟶ X)
    (ht : ∀ n, a n ≫ t (n + 1) = t n)
    (hext : ∀ {g h : X ⟶ X}, (∀ n, t n ≫ g = t n ≫ h) → g = h) (e : ∀ n, A n ≅ F.obj n)
    (he : ∀ n, a n ≫ (e (n + 1)).hom = (e n).hom ≫ F.map (homOfLE n.le_succ)) (f : X ⟶ Y)
    (q : c.pt ⟶ Y) (hq : IsIso q) (hf : ∀ n, t n ≫ f = (e n).hom ≫ c.ι.app n ≫ q) : IsIso f := by
  let d : Cocone F :=
    { pt := X
      ι := NatTrans.ofSequence (fun n ↦ (e n).inv ≫ t n) fun n ↦ by
        refine Eq.trans ?_ (Category.comp_id _).symm
        rw [Iso.eq_inv_comp, ← reassoc_of% he, Iso.hom_inv_id_assoc, ht] }
  have hd (n : ℕ) : c.ι.app n ≫ hc.desc d = (e n).inv ≫ t n := hc.fac d n
  refine ⟨inv q ≫ hc.desc d, hext fun n ↦ ?_, ?_⟩
  · rw [reassoc_of% hf, IsIso.hom_inv_id_assoc, hd, Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [Category.assoc, IsIso.inv_comp_eq, Category.comp_id]
    exact hc.hom_ext fun n ↦ by rw [reassoc_of% hd, hf, Iso.inv_hom_id_assoc]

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
  (S.datum n).homotopyPullbackHomologyMap p m ≫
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
      (S.datum n).homotopyPullbackHomologyMap p m ≫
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
  have hl' : ((MooreReplacement.proj q).comp (ContinuousMap.pullbackSnd _
      (MooreReplacement.endpoint q))).comp (MooreReplacementPullback.mapOver
        (freeLoopRegionMap hr S.sqrt_two_mul_cutoff_lt n (pathComponent γ₀)) l hl) =
      l.comp ((MooreReplacement.proj p).comp
        (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p))) :=
    ContinuousMap.ext fun y ↦ by simp
  refine h.symm.trans ?_
  rw [toHomology_app_fibrationHomologyMap, toHomology_app_fibrationHomologyMap_assoc]
  refine (DGMorseRegionDatum.homologyMap_complexFunctor_map_homotopyPullbackHomologyMap_assoc
    _ l hl m _).trans ?_
  rw [← homologyMap_comp, ← homologyMap_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← TopCat.ofHom_comp, ← TopCat.ofHom_comp, hl']

/-! ### The fibration theorem -/

section Component

variable {p}

omit [CompactSpace M] in
/-- If `p` maps to the path component of `γ₀`, the paths of the Moore-path replacement of `p` end in
it. -/
private theorem endpoint_mem (hp : ∀ z, p z ∈ pathComponent γ₀) (x : MooreReplacement p) :
    MooreReplacement.endpoint p x ∈ pathComponent γ₀ := by
  have h := (x.path.joinedIn_source_apply (F := univ) (fun _ ↦ mem_univ _) x.path.length).joined
  rw [MooreReplacement.source_path, ← MoorePath.target_def, ← MooreReplacement.endpoint_apply] at h
  exact (mem_pathComponent_iff.1 (hp x.point)).trans h

variable {c : ℝ} (hc : √(2 * c) < r) (n : ℕ)

/-- The end point map of the Moore-path replacement of `p`, as a map to the apex of the cocone of
closed broken geodesics. -/
private def endpointHom (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) {c : ℝ}
    (hc : √(2 * c) < r) (p : C(Z, MooreFreeLoopSpace M)) :
    TopCat.of (MooreReplacement p) ⟶ (cyclicDiscreteEnergyCocone hr hc).pt :=
  TopCat.ofHom (MooreReplacement.endpoint p)

omit [CompactSpace M] in
/-- The homotopy pullback of `p` along the closed broken geodesics of `Wₙ` is its homotopy pullback
to the whole energy carrier, if `p` maps to the path component of `γ₀`: every point of the carrier
over a point of the replacement lies in `Wₙ`. The coordinates of the carrier are those of `Mⁿ⁺¹`,
and the ones of `Wₙ` are those of the boundaryless model. -/
private def stageHomeomorph (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
    (hp : ∀ z, p z ∈ pathComponent γ₀) :
    MooreReplacementPullback p (freeLoopRegionMap hr hc n (pathComponent γ₀)) ≃ₜ
      {x : cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c ×
          MooreReplacement p //
        ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom x.1 = MooreReplacement.endpoint p x.2} :=
  have hmem (x : {x : cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c ×
      MooreReplacement p // ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom x.1 =
        MooreReplacement.endpoint p x.2}) : BoundarylessModel.homeomorph
          (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (Fin (n + 1) → M) x.val.1.val ∈
            freeLoopRegion hr hc n (pathComponent γ₀) := by
    rw [freeLoopRegion_eq_image]
    exact ⟨x.val.1, (congrArg (· ∈ pathComponent γ₀) x.property).mpr (endpoint_mem hp _), rfl⟩
  { toFun y := ⟨(⟨(BoundarylessModel.homeomorph _ _).symm y.val.1.val,
      ((mem_freeLoopRegion hr hc).1 y.val.1.property).choose⟩, y.val.2),
      (freeLoopRegionMap_apply hr hc _ _).symm.trans y.property⟩
    invFun x := ⟨(⟨_, hmem x⟩, x.val.2), by
      rw [freeLoopRegionMap_apply hr hc _ (by
        rw [Homeomorph.symm_apply_apply]; exact x.val.1.property)]
      refine Eq.trans ?_ x.property
      congr 2
      exact Homeomorph.symm_apply_apply _ _⟩
    left_inv y := Subtype.ext (Prod.ext (Subtype.ext (Homeomorph.apply_symm_apply _ _)) rfl)
    right_inv x := Subtype.ext (Prod.ext (Subtype.ext (Homeomorph.symm_apply_apply _ _)) rfl)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- The homology of the Moore-path replacement of `p` is the colimit of the homologies of its
restrictions to the energy carriers, in normalized cubical chains. -/
private def isColimitCubicalHomology (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
    (hc' : 0 < c) (p : C(Z, MooreFreeLoopSpace M)) :
    IsColimit ((cubicalHomology k m).mapCocone
      ((cyclicDiscreteEnergyCocone hr hc).pullback
        (endpointHom hr hc p))) :=
  have (n : ℕ) : T1Space ((cyclicDiscreteEnergyFunctor M c).obj n) :=
    inferInstanceAs (T1Space (cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c))
  IsColimit.mapCoconeEquiv (singularCubicalHomologyNatIso k m)
    (isColimitMapCoconeSingularHomologyPullbackOfIsCoherentCompactApprox (ModuleCat.of k k) m
      (isClosedEmbedding_cyclicDiscreteEnergyFunctor_map_succ c)
      (isCoherentCompactApprox_cyclicDiscreteEnergyCocone hr hc hc')
      (MooreReplacement.mem_serreFibrations_endpoint p))

/-- The homotopy pullback of `p` along the broken geodesics of the region is a stage of the
topological colimit. -/
private def stageIso (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
    (hp : ∀ z, p z ∈ pathComponent γ₀) :
    TopCat.of (MooreReplacementPullback p (freeLoopRegionMap hr hc n (pathComponent γ₀))) ≅
      ((cyclicDiscreteEnergyCocone hr hc).pullbackFunctor
        (endpointHom hr hc p)).obj n :=
  TopCat.isoOfHomeo (stageHomeomorph hc n hr hp)

omit [CompactSpace M] in
/-- The identifications with the stages of the topological colimit carry the map repeating the base
vertex to the maps of the sequence. -/
private theorem stageIso_hom_comp_map (hp : ∀ z, p z ∈ pathComponent γ₀) :
    (stageIso hc n hr hp).hom ≫ ((cyclicDiscreteEnergyCocone hr hc).pullbackFunctor
        (endpointHom hr hc p)).map (homOfLE n.le_succ) =
      TopCat.ofHom (ContinuousMap.mapPullbackFst _
        (congrArg (⇑) (freeLoopRegionMap_comp_repeatFirstVertex hr hc n (pathComponent γ₀)))
          (MooreReplacement.endpoint p)) ≫ (stageIso hc (n + 1) hr hp).hom := by
  ext y
  have h := ContinuousMap.coe_mapPullbackFst_apply _
    (congrArg (⇑) (freeLoopRegionMap_comp_repeatFirstVertex hr hc n (pathComponent γ₀)))
      (MooreReplacement.endpoint p) y
  refine Subtype.ext ((Cocone.coe_pullbackFunctor_map_apply _ _ _ _).trans
    (Prod.ext (Subtype.ext ?_) ?_))
  · refine (coe_cyclicDiscreteEnergyFunctor_map_succ_apply (X := M) c n _).trans ?_
    refine (homeomorph_symm_repeatFirstVertex I M y.fst.val).symm.trans ?_
    exact congrArg (BoundarylessModel.homeomorph _ _).symm
      ((ContinuousMap.coe_mapsToRestrict_apply _ _ _).symm.trans
        (congrArg (fun q ↦ q.1.val) h).symm)
  · exact (congrArg Prod.snd h).symm

omit [CompactSpace M] in
/-- The projections of the stages of the topological colimit to the replacement are those of the
homotopy pullbacks. -/
private theorem stageIso_hom_comp_ι (hp : ∀ z, p z ∈ pathComponent γ₀) :
    (stageIso hc n hr hp).hom ≫ ((cyclicDiscreteEnergyCocone hr hc).pullback
        (endpointHom hr hc p)).ι.app n =
      TopCat.ofHom (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p)) := by
  ext y
  exact (congrFun (ContinuousMap.coe_pullbackSnd _ _) y).symm

open scoped Classical in
/-- The comparison at a stage, as an isomorphism to the homology of the stage of the topological
colimit. -/
private def stageHomologyIso (hp : ∀ z, p z ∈ pathComponent γ₀) :
    ((S.datum n).complexFunctor.obj (fibrationLocalSystem k p γ₀)).homology (-m) ≅
      (((cyclicDiscreteEnergyCocone hr S.sqrt_two_mul_cutoff_lt).pullbackFunctor
        (endpointHom hr S.sqrt_two_mul_cutoff_lt p)) ⋙ cubicalHomology k m).obj n :=
  have := (S.datum n).isIso_homotopyPullbackHomologyMap
    (S.setOf_morseFunction_lt_cutoff n ▸ fun _ hq ↦
      ((mem_freeLoopRegion hr S.sqrt_two_mul_cutoff_lt).1 hq).choose)
    (fun _ hq _ hq' ↦ mem_freeLoopRegion_of_joinedIn hr S.sqrt_two_mul_cutoff_lt
      (fun _ hγ ↦ (pathComponent_congr hγ).subset) (S.setOf_morseFunction_lt_cutoff n ▸ hq') hq) p m
  asIso ((S.datum n).homotopyPullbackHomologyMap p m) ≪≫
    (cubicalHomology k m).mapIso
      (stageIso S.sqrt_two_mul_cutoff_lt n hr hp)

open scoped Classical in
private theorem stageHomologyIso_hom (hp : ∀ z, p z ∈ pathComponent γ₀) :
    (S.stageHomologyIso m n hp).hom = (S.datum n).homotopyPullbackHomologyMap p m ≫
      (cubicalHomology k m).map (stageIso S.sqrt_two_mul_cutoff_lt n hr hp).hom :=
  rfl

open scoped Classical in
/-- Followed by the projection of the stage to the replacement, the comparison at a stage is the
comparison of the DG Morse datum followed by the projection of the homotopy pullback. -/
private theorem stageHomologyIso_hom_comp_ι (hp : ∀ z, p z ∈ pathComponent γ₀) :
    (S.stageHomologyIso m n hp).hom ≫ ((cubicalHomology k m).mapCocone
        ((cyclicDiscreteEnergyCocone hr S.sqrt_two_mul_cutoff_lt).pullback
          (endpointHom hr S.sqrt_two_mul_cutoff_lt p))).ι.app n =
      (S.datum n).homotopyPullbackHomologyMap p m ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
          (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p)))) m := by
  rw [stageHomologyIso_hom, Category.assoc]
  refine congrArg _ (((cubicalHomology k m).map_comp _ _).symm.trans ?_)
  exact congrArg (cubicalHomology k m).map (stageIso_hom_comp_ι _ n hp)

open scoped Classical in
/-- The comparisons at the stages carry the direct maps to the maps of the topological sequence. -/
private theorem stageHomologyIso_hom_comp_map (hp : ∀ z, p z ∈ pathComponent γ₀) :
    homologyMap ((S.directMapDatum n).hom.app (fibrationLocalSystem k p γ₀)) (-m) ≫
      (S.stageHomologyIso m (n + 1) hp).hom = (S.stageHomologyIso m n hp).hom ≫
        (((cyclicDiscreteEnergyCocone hr S.sqrt_two_mul_cutoff_lt).pullbackFunctor
          (endpointHom hr S.sqrt_two_mul_cutoff_lt p)) ⋙ cubicalHomology k m).map
            (homOfLE n.le_succ) := by
  have h : (cubicalHomology k m).map (TopCat.ofHom (MooreReplacementPullback.mapTrack p
      (repeatFirstVertexHomotopy hr S.sqrt_two_mul_cutoff_lt n (pathComponent γ₀)))) =
      (cubicalHomology k m).map (TopCat.ofHom (ContinuousMap.mapPullbackFst _
        (congrArg (⇑) (freeLoopRegionMap_comp_repeatFirstVertex hr S.sqrt_two_mul_cutoff_lt n
          (pathComponent γ₀))) (MooreReplacement.endpoint p))) :=
    -- The tracks of the constant homotopy can be left out.
    TopCat.Homotopy.congr_homologyMap_normalizedCubicalChainComplex
      (MooreReplacementPullback.homotopic_mapTrack_mapPullbackFst p (.refl _) _ (fun x ↦ by
        rw [repeatFirstVertexHomotopy_apply, ← freeLoopRegionMap_comp_repeatFirstVertex]
        rfl) _).some m
  rw [stageHomologyIso_hom, stageHomologyIso_hom,
    DGMorseRegionDatum.DirectMapDatum.homologyMap_hom_app_homotopyPullbackHomologyMap_assoc,
    Category.assoc]
  refine congrArg _ ((congrArg
    (· ≫ (cubicalHomology k m).map
      (stageIso S.sqrt_two_mul_cutoff_lt (n + 1) hr hp).hom) h).trans ?_)
  refine ((cubicalHomology k m).map_comp _ _).symm.trans (Eq.trans ?_
    ((cubicalHomology k m).map_comp _ _))
  exact congrArg (cubicalHomology k m).map (stageIso_hom_comp_map _ n hp).symm

/-- **The fibration theorem for the free loop space.** Let `p : Z → 𝓛M` map to the path component of
`γ₀`. Over a ring whose only unit is `1`, the fibration comparison is an isomorphism from the DG
Morse homology of the free loop space, with coefficients in the DG local system of `p`, to the
homology of `Z`. -/
theorem isIso_fibrationHomologyMap (hp : ∀ z, p z ∈ pathComponent γ₀) :
    IsIso (S.fibrationHomologyMap p m) := by
  classical
  have := quasiIso_normalizedCubicalChainComplex_map_proj k p
  let q := homologyMap ((normalizedCubicalChainComplex k).map
    (TopCat.ofHom (MooreReplacement.proj p))) m
  have hq : IsIso q := inferInstanceAs (IsIso (homologyMap _ m))
  refine isIso_of_isColimit_nat
    (isColimitCubicalHomology (k := k) m S.sqrt_two_mul_cutoff_lt hr S.cutoff_pos p)
    _ (fun n ↦ (S.toHomology n m).app (fibrationLocalSystem k p γ₀))
    (fun n ↦ S.homologyMap_hom_comp_toHomology n m _) (fun h ↦ S.hom_ext h)
    (fun n ↦ S.stageHomologyIso m n hp) (fun n ↦ S.stageHomologyIso_hom_comp_map m n hp) _
    q hq fun n ↦ ?_
  rw [toHomology_app_fibrationHomologyMap, TopCat.ofHom_comp, Functor.map_comp, homologyMap_comp]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (CategoryStruct.comp · q) (S.stageHomologyIso_hom_comp_ι m n hp).symm).trans
      (Category.assoc _ _ _))

end Component

omit [CompactSpace M] [Subsingleton kˣ] in
/-- The map of DG local systems at `γ₀` induced by the inclusion of the part of `Z` over the path
component of `γ₀` is a quasi-isomorphism. -/
private theorem isQuasiIso_fibrationLocalSystemMap_component :
    DGRightModuleCat.IsQuasiIso (fibrationLocalSystemMap k (b := γ₀) (p' := p)
      (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)) rfl) :=
  isQuasiIso_fibrationLocalSystemMap_subtypeVal k p γ₀ fun _ h ↦ mem_pathComponent_iff.2 h.symm

/-- **The DG Morse homology of the free loop space with coefficients in a fibration.** For a map
`p : Z → 𝓛M`, the DG Morse homology of the free loop space over the path component of `γ₀`, with
coefficients in the DG local system of `p`, is the homology of the part of `Z` over this component,
over a ring whose only unit is `1`. -/
def fibrationHomologyIso :
    (S.homologyFunctor m).obj (fibrationLocalSystem k p γ₀) ≅
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (p ⁻¹' pathComponent γ₀))).homology m :=
  (@asIso _ _ _ _ _ (S.isIso_homologyFunctor_map
    (isQuasiIso_fibrationLocalSystemMap_component (k := k) (γ₀ := γ₀) p) m)).symm ≪≫
    @asIso _ _ _ _ (S.fibrationHomologyMap (p.comp (ContinuousMap.subtypeVal _)) m)
      (S.isIso_fibrationHomologyMap m fun z ↦ z.property)

/-- The isomorphism `fibrationHomologyIso`, followed by the map induced by the inclusion of the part
of `Z` over the path component of `γ₀`, is the fibration comparison. -/
@[reassoc (attr := simp)]
theorem fibrationHomologyIso_hom_comp_homologyMap :
    (S.fibrationHomologyIso p m).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (p ⁻¹' pathComponent γ₀)))) m =
      S.fibrationHomologyMap p m := by
  have := S.isIso_homologyFunctor_map
    (isQuasiIso_fibrationLocalSystemMap_component (k := k) (γ₀ := γ₀) p) m
  rw [fibrationHomologyIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc,
    IsIso.inv_comp_eq, homologyFunctor_map_fibrationHomologyMap]

end TauCeti.Manifold.FreeLoopDGMorseSystem
