/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Fibration
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Fibration
public import TauCeti.Topology.PathSpace.Moore.OverMap.Sequence
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.MooreReplacement
import TauCeti.CategoryTheory.Limits.Sequential

/-!
# The fibration theorem on the finite approximations of the free loop space

Let `M` be a closed Riemannian manifold, `r` a radius at which every tangent ball of `M` is a normal
domain, and `c` a cut-off with `√(2c) < r`. The finite-dimensional approximations of the free loop
space `𝓛M` are the energy carriers `{E < c} ⊆ Mⁿ⁺¹`. The bound on `c` makes each tuple in the
carrier the tuple of vertices of a closed broken geodesic, which maps the carrier to `𝓛M`. When `c`
is moreover a regular value of the energy, and over a ring whose only unit is `1`, the part of the
carrier over the path component of a loop `γ₀`, such as the contractible loops when `M` is
connected, has a DG Morse datum whose Morse function has the carrier as strict sublevel at `c`
(`TauCeti.Manifold.exists_dgMorseRegionDatum_freeLoopRegion`).

This file takes as input a DG Morse datum `D` on the part of the carrier over any union `S` of path
components of `𝓛M`, whose Morse function has the carrier as a strict sublevel. The evaluation of `D`
sends the critical points to `γ₀` and is homotopic to the closed broken geodesic map, so such a
datum can exist only when the broken geodesics through its critical points lie in the path
component of `γ₀`. For cell chains of `D` (`TauCeti.DGMorseRegionDatum.CellChains`), over any
commutative ring, and for each map `p : Z → 𝓛M`, for instance an evaluation fibration over `𝓛M`,
this file proves that the fibration comparison of `D` identifies the DG Morse homology of `D` with
coefficients in the DG local system of `p` with the homology of the homotopy pullback of `p` to the
approximation. The DG Morse homology of `𝓛M` is a colimit over
the approximations, so this is the fibration theorem at each of its stages whose Morse function has
the carrier as a strict sublevel.

The passage to the colimit uses the homotopy pullbacks of `p` to the whole energy carriers, whose
homologies have, for a cut-off `c > 0`, the homology of `Z` as colimit
(`TauCeti.Manifold.isColimitMapCoconeCubicalHomologyPullbackCyclicDiscreteEnergyCocone`). If `p`
maps to `S`, the homotopy pullback of `p` to the part of a carrier over `S` is the homotopy pullback
to the whole carrier (`TauCeti.Manifold.freeLoopRegionPullbackIso`), compatibly with the maps
repeating the base vertex and with the projections to the replacement of `p`. This does not involve
a DG Morse datum, and holds for every Riemannian manifold with the given normal domains. Hence,
for `c > 0`, the homology of `Z` is the colimit of the homologies of the homotopy pullbacks of `p`
to the regions over `S`
(`TauCeti.Manifold.nonempty_isColimit_mapCocone_replacementPullbackCocone_freeLoopRegion`).

## Main definitions

* `TauCeti.Manifold.freeLoopRegionPullbackIso`: for a map `p` to `S`, the homotopy pullback of `p`
  to the region over `S` is the one to the energy carrier.

## Main results

* `TauCeti.Manifold.freeLoopRegionPullbackIso_hom_comp_map`,
  `TauCeti.Manifold.freeLoopRegionPullbackIso_hom_comp_ι`: its compatibility with the maps repeating
  the base vertex and with the projections.
* `TauCeti.Manifold.nonempty_isColimit_mapCocone_replacementPullbackCocone_freeLoopRegion`: for
  a cut-off `c > 0` with `√(2c) < r`, the homology of the source of a map to `S` is the colimit over
  the regions.
* `TauCeti.Manifold.isIso_fibrationHomologyMap_freeLoopRegion`: for a cut-off `c` with `√(2c) < r`,
  the fibration comparison (`TauCeti.DGMorseRegionDatum.CellChains.fibrationHomologyMap`), for any
  cell chains, of a DG Morse datum on a finite approximation of `𝓛M`, whose Morse function has the
  energy carrier `{E < c}` as a strict sublevel, is an isomorphism from the DG Morse homology with
  coefficients in the DG local system of a map over `𝓛M` to the homology of the homotopy pullback.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953.
-/

public section

noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

/-! ### Homotopy pullbacks to the region and to the energy carrier -/

section Pullback

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
  {c : ℝ} (hc : √(2 * c) < r) (n : ℕ) {S : Set (MooreFreeLoopSpace M)}
  (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) {Z : Type u} [TopologicalSpace Z]
  {p : C(Z, MooreFreeLoopSpace M)} (hp : ∀ z, p z ∈ S)

include hS hp in
/-- A tuple of the energy carrier whose broken geodesic is the end point of a point of the
replacement of `p` lies in the region over `S`. -/
private theorem homeomorph_mem_freeLoopRegion
    (x : ((cyclicDiscreteEnergyCocone hr hc).pullbackFunctor
      (cyclicDiscreteEnergyCoconeEndpoint hr hc p)).obj n) :
    BoundarylessModel.homeomorph (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (Fin (n + 1) → M)
      x.val.1.val ∈ freeLoopRegion hr hc n S := by
  rw [freeLoopRegion_eq_image]
  exact ⟨x.val.1, (congrArg (· ∈ S)
    (x.property.trans (cyclicDiscreteEnergyCoconeEndpoint_apply hr hc p x.val.2))).mpr <|
      hS _ (hp _) (MooreReplacement.joined_endpoint x.val.2), rfl⟩

/-- **The homotopy pullback to the region over `S` is the one to the energy carrier**, for a map
`p : Z → 𝓛M` to a union `S` of path components: every point of the carrier over a point of the
Moore-path replacement of `p` lies in the region over `S`. The coordinates of the carrier are those
of `Mⁿ⁺¹`, and the ones of the region are those of the boundaryless model. -/
def freeLoopRegionPullbackIso :
    TopCat.of (MooreReplacementPullback p (freeLoopRegionMap hr hc n S)) ≅
      ((cyclicDiscreteEnergyCocone hr hc).pullbackFunctor
        (cyclicDiscreteEnergyCoconeEndpoint hr hc p)).obj n :=
  TopCat.isoOfHomeo
  { toFun y := ⟨(⟨(BoundarylessModel.homeomorph _ _).symm y.val.1.val,
      ((mem_freeLoopRegion hr hc).1 y.val.1.property).choose⟩, y.val.2),
      (freeLoopRegionMap_apply hr hc _ _).symm.trans
        (y.property.trans (cyclicDiscreteEnergyCoconeEndpoint_apply hr hc p y.val.2).symm)⟩
    invFun x := ⟨(⟨_, homeomorph_mem_freeLoopRegion hr hc n hS hp x⟩, x.val.2), by
      rw [freeLoopRegionMap_apply hr hc _ (by
        rw [Homeomorph.symm_apply_apply]; exact x.val.1.property)]
      refine Eq.trans ?_
        (x.property.trans (cyclicDiscreteEnergyCoconeEndpoint_apply hr hc p x.val.2))
      congr 2
      exact Homeomorph.symm_apply_apply _ _⟩
    left_inv y := Subtype.ext (Prod.ext (Subtype.ext (Homeomorph.apply_symm_apply _ _)) rfl)
    right_inv x := Subtype.ext (Prod.ext (Subtype.ext (Homeomorph.symm_apply_apply _ _)) rfl)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- The identification `freeLoopRegionPullbackIso` keeps the tuple of vertices. -/
@[simp]
theorem coe_fst_freeLoopRegionPullbackIso_hom_apply
    (y : MooreReplacementPullback p (freeLoopRegionMap hr hc n S)) :
    ((freeLoopRegionPullbackIso hr hc n hS hp).hom y).val.1.val =
      (BoundarylessModel.homeomorph _ _).symm y.fst.val :=
  (rfl)

/-- The identification `freeLoopRegionPullbackIso` keeps the point of the replacement. -/
@[simp]
theorem snd_freeLoopRegionPullbackIso_hom_apply
    (y : MooreReplacementPullback p (freeLoopRegionMap hr hc n S)) :
    ((freeLoopRegionPullbackIso hr hc n hS hp).hom y).val.2 = y.snd :=
  (rfl)

/-- The inverse of the identification `freeLoopRegionPullbackIso` keeps the tuple of vertices. -/
@[simp]
theorem coe_fst_freeLoopRegionPullbackIso_inv_apply
    (x : ((cyclicDiscreteEnergyCocone hr hc).pullbackFunctor
      (cyclicDiscreteEnergyCoconeEndpoint hr hc p)).obj n) :
    ((freeLoopRegionPullbackIso hr hc n hS hp).inv x).fst.val =
      BoundarylessModel.homeomorph _ _ x.val.1.val :=
  (rfl)

/-- The inverse of the identification `freeLoopRegionPullbackIso` keeps the point of the
replacement. -/
@[simp]
theorem snd_freeLoopRegionPullbackIso_inv_apply
    (x : ((cyclicDiscreteEnergyCocone hr hc).pullbackFunctor
      (cyclicDiscreteEnergyCoconeEndpoint hr hc p)).obj n) :
    ((freeLoopRegionPullbackIso hr hc n hS hp).inv x).snd = x.val.2 :=
  (rfl)

/-- The identifications `freeLoopRegionPullbackIso` carry the base change of the map repeating the
base vertex to the maps of the sequence of homotopy pullbacks to the energy carriers. -/
@[reassoc]
theorem freeLoopRegionPullbackIso_hom_comp_map :
    (freeLoopRegionPullbackIso hr hc n hS hp).hom ≫
        ((cyclicDiscreteEnergyCocone hr hc).pullbackFunctor
          (cyclicDiscreteEnergyCoconeEndpoint hr hc p)).map (homOfLE n.le_succ) =
      TopCat.ofHom (ContinuousMap.mapPullbackFst _
        (congrArg (⇑) (freeLoopRegionMap_comp_repeatFirstVertex hr hc n S))
          (MooreReplacement.endpoint p)) ≫ (freeLoopRegionPullbackIso hr hc (n + 1) hS hp).hom := by
  ext y
  have h := ContinuousMap.coe_mapPullbackFst_apply _
    (congrArg (⇑) (freeLoopRegionMap_comp_repeatFirstVertex hr hc n S))
      (MooreReplacement.endpoint p) y
  -- The types of the stages depend on the points, so the coordinates of the two identifications are
  -- replaced by explicit steps rather than by rewriting.
  refine Subtype.ext ((Cocone.coe_pullbackFunctor_map_apply _ _ _ _).trans
    (Prod.ext (Subtype.ext ?_) ?_))
  · refine (coe_cyclicDiscreteEnergyFunctor_map_succ_apply (X := M) c n _).trans ?_
    refine (congrArg (fun q : Fin (n + 1) → M ↦ (Fin.cons (q 0) q : Fin (n + 2) → M))
      (coe_fst_freeLoopRegionPullbackIso_hom_apply hr hc n hS hp y)).trans ?_
    refine Eq.trans ?_ (coe_fst_freeLoopRegionPullbackIso_hom_apply hr hc (n + 1) hS hp _).symm
    refine (homeomorph_symm_repeatFirstVertex I M y.fst.val).symm.trans ?_
    exact congrArg (BoundarylessModel.homeomorph _ _).symm
      ((ContinuousMap.coe_mapsToRestrict_apply _ _ _).symm.trans
        (congrArg (fun q ↦ q.1.val) h).symm)
  · exact (snd_freeLoopRegionPullbackIso_hom_apply hr hc n hS hp y).trans <|
      (congrArg Prod.snd h).symm.trans
        (snd_freeLoopRegionPullbackIso_hom_apply hr hc (n + 1) hS hp _).symm

/-- The identification `freeLoopRegionPullbackIso`, followed by the projection of the homotopy
pullback to the energy carrier onto the replacement of `p`, is the projection of the homotopy
pullback to the region. -/
@[reassoc]
theorem freeLoopRegionPullbackIso_hom_comp_ι :
    (freeLoopRegionPullbackIso hr hc n hS hp).hom ≫ ((cyclicDiscreteEnergyCocone hr hc).pullback
        (cyclicDiscreteEnergyCoconeEndpoint hr hc p)).ι.app n =
      TopCat.ofHom (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p)) := by
  ext y
  -- The leg of the base change is the second projection. The type of the stage depends on it, so it
  -- is rewritten at the point rather than in the composite.
  rw [ConcreteCategory.comp_apply]
  exact (ConcreteCategory.congr_hom (Cocone.pullback_ι_app _ _ n) _).trans <|
    (TopCat.pullbackSnd_apply _ _ _).trans <|
      (snd_freeLoopRegionPullbackIso_hom_apply hr hc n hS hp y).trans
        (congrFun (ContinuousMap.coe_pullbackSnd _ _) y).symm

/-! ### The homology of the source as a colimit over the regions -/

variable (R : Type u) [CommRing R] (m : ℕ)

/-- Normalized cubical homology in degree `m`, as a functor. -/
private abbrev cubicalHomology : TopCat.{u} ⥤ ModuleCat.{u} R :=
  normalizedCubicalChainComplex R ⋙ HomologicalComplex.homologyFunctor _ _ m

/-- The maps which the maps repeating the base vertex induce in the homology of the homotopy
pullbacks to the regions are those of the base changes: the homotopy is constant, so its tracks can
be left out. -/
private theorem cubicalHomology_map_replacementPullbackSequence_map_succ :
    (cubicalHomology R m).map ((MooreOverMap.replacementPullbackSequence (fun n ↦
        .ofHomotopy _ (repeatFirstVertexHomotopy hr hc n S)) p).map (homOfLE n.le_succ)) =
      (cubicalHomology R m).map (TopCat.ofHom (ContinuousMap.mapPullbackFst _
        (congrArg (⇑) (freeLoopRegionMap_comp_repeatFirstVertex hr hc n S))
          (MooreReplacement.endpoint p))) := by
  rw [MooreOverMap.replacementPullbackSequence_map_succ]
  exact TopCat.Homotopy.congr_homologyMap_normalizedCubicalChainComplex
    (MooreOverMap.homotopic_replacementPullbackMap_ofHomotopy (.refl _) _ (fun x ↦ by
      rw [repeatFirstVertexHomotopy_apply, ← freeLoopRegionMap_comp_repeatFirstVertex,
        ContinuousMap.comp_apply, ContinuousMap.Homotopy.refl_apply]) p).some m

include hS hp in
/-- **The homology of a space over the free loop space is the colimit over the regions.** Let
`c > 0` be a cut-off with `√(2c) < r`, and `S` a union of path components of `𝓛M`. For every map
`p : Z → 𝓛M` with values in `S`, the homology of `Z` is the colimit of the homologies of the
homotopy pullbacks of `p` along the closed broken geodesic maps of the regions over `S`, with the
maps repeating the base vertex. -/
theorem nonempty_isColimit_mapCocone_replacementPullbackCocone_freeLoopRegion (hpos : 0 < c) :
    Nonempty (IsColimit ((normalizedCubicalChainComplex R ⋙
      HomologicalComplex.homologyFunctor _ _ m).mapCocone (MooreOverMap.replacementPullbackCocone
        (fun n ↦ .ofHomotopy _ (repeatFirstVertexHomotopy hr hc n S)) p))) := by
  have := quasiIso_normalizedCubicalChainComplex_map_proj R p
  have hq : IsIso ((cubicalHomology R m).map (TopCat.ofHom (MooreReplacement.proj p))) := by
    rw [Functor.comp_map, HomologicalComplex.homologyFunctor_map]
    infer_instance
  refine ((isColimitMapCoconeCubicalHomologyPullbackCyclicDiscreteEnergyCocone hr m hc hpos
    (serreFibrations_cyclicDiscreteEnergyCoconeEndpoint hr hc p)
      R).isIso_iff_nonempty_isColimit_of_nat
        ((cubicalHomology R m).mapCocone (MooreOverMap.replacementPullbackCocone
          (fun n ↦ .ofHomotopy _ (repeatFirstVertexHomotopy hr hc n S)) p))
        (fun n ↦ (cubicalHomology R m).mapIso (freeLoopRegionPullbackIso hr hc n hS hp).symm)
        (fun n ↦ ?_) ((cubicalHomology R m).map (TopCat.ofHom (MooreReplacement.proj p)))
        fun n ↦ ?_).1 hq
  -- The terms and the apexes of the two cocones are the spaces in the statements `h` by definition
  -- only, so the functoriality steps are matched by `exact` instead of `rw`.
  · have h : ((cyclicDiscreteEnergyCocone hr hc).pullbackFunctor
        (cyclicDiscreteEnergyCoconeEndpoint hr hc p)).map (homOfLE n.le_succ) ≫
          (freeLoopRegionPullbackIso hr hc (n + 1) hS hp).inv =
        (freeLoopRegionPullbackIso hr hc n hS hp).inv ≫ TopCat.ofHom
          (ContinuousMap.mapPullbackFst _
            (congrArg (⇑) (freeLoopRegionMap_comp_repeatFirstVertex hr hc n S))
              (MooreReplacement.endpoint p)) := by
      rw [Iso.comp_inv_eq, Category.assoc, ← freeLoopRegionPullbackIso_hom_comp_map,
        Iso.inv_hom_id_assoc]
    exact ((Functor.map_comp _ _ _).symm.trans
      ((congrArg (cubicalHomology R m).map h).trans (Functor.map_comp _ _ _))).trans
        (whisker_eq _ (cubicalHomology_map_replacementPullbackSequence_map_succ hr hc n R m).symm)
  · have h : ((cyclicDiscreteEnergyCocone hr hc).pullback
        (cyclicDiscreteEnergyCoconeEndpoint hr hc p)).ι.app n ≫
          TopCat.ofHom (MooreReplacement.proj p) =
        (freeLoopRegionPullbackIso hr hc n hS hp).inv ≫ TopCat.ofHom ((MooreReplacement.proj p).comp
          (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p))) := by
      rw [Iso.eq_inv_comp, TopCat.ofHom_comp, ← freeLoopRegionPullbackIso_hom_comp_ι hr hc n hS hp]
      exact (Category.assoc _ _ _).symm
    exact (Functor.map_comp _ _ _).symm.trans
      ((congrArg (cubicalHomology R m).map h).trans (Functor.map_comp _ _ _))

end Pullback

/-! ### The fibration theorem -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] {r : ℝ}
  (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) {k : Type} [CommRing k]

open Classical in
/-- **The fibration theorem on a finite approximation of the free loop space.** Let `c` be a
cut-off with `√(2c) < r`, where every tangent ball of radius `r` is a normal domain. Let `S` be a
union of path components of `𝓛M`, and `D` a DG Morse datum on the part of the energy carrier
`{E < c}` over `S`, whose Morse function has the energy carrier as strict sublevel at some level.
For all cell chains `Γ` of `D`, the fibration comparison of `D` is an isomorphism from the DG
Morse homology of `D` with coefficients in the DG local system of a map `p : Z → 𝓛M` to the homology
of the homotopy pullback of `p` and the evaluation map of `D`, which is homotopic to the closed
broken geodesic map. -/
theorem isIso_fibrationHomologyMap_freeLoopRegion {c : ℝ}
    (hc : √(2 * c) < r) {n : ℕ} {S : Set (MooreFreeLoopSpace M)}
    (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) {γ₀ : MooreFreeLoopSpace M}
    (D : DGMorseRegionDatum (Fin (n + 1) → E) (freeLoopRegionMap hr hc n S) γ₀ k) {b : ℝ}
    (hD : {q | D.morseFunction q < b} =
      (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c)
    (Γ : D.CellChains) {Z : Type} [TopologicalSpace Z] (p : C(Z, MooreFreeLoopSpace M)) (m : ℕ) :
    IsIso (Γ.fibrationHomologyMap p m) :=
  Γ.isIso_fibrationHomologyMap (D.isSublevelRegion_freeLoopRegion hr hc hS hD) p m

end TauCeti.Manifold
