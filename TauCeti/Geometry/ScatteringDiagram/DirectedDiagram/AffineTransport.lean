/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude Code
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Assembly
public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.AffineTransport
public import TauCeti.Geometry.ScatteringDiagram.Path.Affine
public import TauCeti.Geometry.ScatteringDiagram.Path.Common
-- Expose `DirectedWall.image.support` privately so transported level supports compute.
import all TauCeti.Geometry.ScatteringDiagram.DirectedWall.AffineTransport
import TauCeti.Combinatorics.Network.Walk
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Uniqueness
import TauCeti.Geometry.ScatteringDiagram.Path.Restriction.Consistency
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Affine transport of directed scattering diagrams

Compatible spatial and algebraic coordinate changes transport directed diagrams, preserving finite
activity, incomingness and outgoingness. Target-active walls at order `k` lie in those active at
any source cutoff `a ≥ E.degreeMap.modulus k` (with equality when the degree functions match).
Finite-order and all-order paths transport compatibly, path products commute with the induced BCH
maps, and consistency, transport equivalence and outgoing completions are preserved and reflected.
As a check, the determinant `-1` plane swap `(x, y) ↦ (y, x)` preserves labels and path products.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/AffineTransport/{Basic,Swap}.lean`,
`DirectedDiagram/Pushforward/{Basic,Consistency,Completion}.lean` and
`Convex/Polyhedron/Path/AffineTransport.lean` at Mei commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0), following T. Mandel
([arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), §2) and Leung–Ma–Young
([arXiv:2208.05750](https://arxiv.org/abs/2208.05750), §1).
-/

public section
noncomputable section
open CategoryTheory Opposite Set TauCeti.CompletedGroup TauCeti.WallComplement
namespace TauCeti

section PathHelpers
variable {V V' ι G K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

private theorem wallPathProduct_affineMap [Finite ι] [Group G] [Group K] {W : ι → Set V}
    (e : V ≃ᴬ[ℝ] V') (ν : ι → V →ₗ[ℝ] ℝ) (ν' : ι → V' →ₗ[ℝ] ℝ)
    (hν : ∀ i, (ν' i).comp e.toAffineEquiv.linear.toLinearMap = ν i)
    (label : ι → G) (label' : ι → K)
    (hc : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j))
    (hc' : ∀ i j, affineSpan ℝ (e '' W i) = affineSpan ℝ (e '' W j) →
      Commute (label' i) (label' j))
    (f : G →* K) (hl : ∀ i, label' i = f (label i)) {x y : WallComplement W}
    (p : AdmissiblePLPath x y) :
    (e.wallComplementPrefunctor.mapPath p).wallPathProduct ν' label' hc' =
      f (p.wallPathProduct ν label hc) := by
  classical
  induction p with
  | nil => simp
  | @cons u v p a ih =>
    rw [Prefunctor.mapPath_cons, Quiver.Path.wallPathProduct_cons,
      Quiver.Path.wallPathProduct_cons, ih, map_mul]; congr 1
    have hord : orderedCrossingTimes (e.wallComplementPrefunctor.map a) = orderedCrossingTimes a :=
      (pairwise_orderedCrossingTimes _).eq_of_mem_iff (pairwise_orderedCrossingTimes a) fun _ => by
        simp only [mem_orderedCrossingTimes, crossings_map]
    rw [segmentPathProduct_def, segmentPathProduct_def, hord, map_list_prod, List.map_map]
    refine congrArg List.prod <| List.map_congr_left fun t _ => ?_
    dsimp only [Function.comp_def]
    rw [crossingEventProduct_eq_noncommProd ν' label' hc' (e.wallComplementPrefunctor.map a) t
        (signedCrossingEvent_pairwise ν' label' hc' (e.wallComplementPrefunctor.map a) t),
      crossingEventProduct_eq_noncommProd ν label hc a t
        (signedCrossingEvent_pairwise ν label hc a t), Finset.map_noncommProd]
    have hev : signedCrossingEvent ν' (u.map e) (v.map e) t = signedCrossingEvent ν u v t := by
      ext ⟨i, s⟩
      have hv : ν' i (e v.val - e u.val) = ν i (v.val - u.val) := by
        have hsub := e.toAffineEquiv.toAffineMap.linear_apply_vsub v.val u.val
        simp only [AffineEquiv.linear_toAffineMap, AffineEquiv.coe_toAffineMap,
          LinearEquiv.coe_toLinearMap, vsub_eq_sub] at hsub
        rw [← ContinuousAffineEquiv.coe_coe, ← hsub]; exact LinearMap.congr_fun (hν i) _
      simp only [mem_signedCrossingEvent, crossings_map, hv]
    exact Finset.noncommProd_congr hev (fun _ _ => by simp only [hl, map_zpow]) _

private theorem isConsistent_congr [Finite ι] [Group G] {W₁ W₂ : ι → Set V} (hW : W₁ = W₂)
    {ν : ι → V →ₗ[ℝ] ℝ} {label : ι → G}
    {hc₁ : ∀ i j, affineSpan ℝ (W₁ i) = affineSpan ℝ (W₁ j) → Commute (label i) (label j)}
    {hc₂ : ∀ i j, affineSpan ℝ (W₂ i) = affineSpan ℝ (W₂ j) → Commute (label i) (label j)}
    (h : WallComplement.IsConsistent ν label hc₁) : WallComplement.IsConsistent ν label hc₂ := by
  subst hW; exact h

private theorem isConsistent_affineMap [Finite ι] [Group G] {W : ι → Set V} (e : V ≃ᴬ[ℝ] V')
    {ν : ι → V →ₗ[ℝ] ℝ} {ν' : ι → V' →ₗ[ℝ] ℝ}
    (hν : ∀ i, (ν' i).comp e.toAffineEquiv.linear.toLinearMap = ν i) {label label' : ι → G}
    {hc : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j)}
    (hc' : ∀ i j, affineSpan ℝ (e '' W i) = affineSpan ℝ (e '' W j) →
      Commute (label' i) (label' j))
    (hl : ∀ i, label' i = label i) (h : WallComplement.IsConsistent ν label hc) :
    WallComplement.IsConsistent ν' label' hc' := by
  have hW : W = fun i => e.symm '' (e '' W i) := funext fun i => (e.toEquiv.symm_image_image _).symm
  have hν' (i : ι) : (ν i).comp e.symm.toAffineEquiv.linear.toLinearMap = ν' i := by
    rw [← hν i]; ext v; simp
  have hc'' : ∀ i j, affineSpan ℝ (e.symm '' (e '' W i)) = affineSpan ℝ (e.symm '' (e '' W j)) →
      Commute (label i) (label j) := fun i j hij =>
    hc i j (by rw [congrFun hW i, congrFun hW j]; exact hij)
  have h' : WallComplement.IsConsistent (W := fun i => e.symm '' (e '' W i)) ν label hc'' :=
    isConsistent_congr hW h
  refine (WallComplement.isConsistent_iff _ _ _).mpr fun x y p q => ?_
  have hmap (r : AdmissiblePLPath x y) :
      r.wallPathProduct ν' label' hc' =
        (e.symm.wallComplementPrefunctor.mapPath r).wallPathProduct ν label hc'' :=
    (wallPathProduct_affineMap e.symm ν' ν hν' label' label hc' hc'' (MonoidHom.id G)
      (fun i => (hl i).symm) r).symm
  rw [hmap p, hmap q]; exact h'.wallPathProduct_eq _ _

private def castCommonPath {J : Type*} {κ : J → Type*} {W : ∀ j, κ j → Set V}
    {u₁ v₁ u₂ v₂ : CommonWallComplement W} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (p : Quiver.Path u₁ v₁) : Quiver.Path u₂ v₂ := hu ▸ hv ▸ p
private theorem vertices_castCommonPath {J : Type*} {κ : J → Type*} {W : ∀ j, κ j → Set V}
    {u₁ v₁ u₂ v₂ : CommonWallComplement W} (hu : u₁ = u₂) (hv : v₁ = v₂) (p : Quiver.Path u₁ v₁) :
    (castCommonPath hu hv p).vertices.map CommonWallComplement.val =
      p.vertices.map CommonWallComplement.val := by subst hu hv; rfl
private theorem commonPath_ext_vertices {J : Type*} {κ : J → Type*} {W : ∀ j, κ j → Set V}
    {u v : CommonWallComplement W} {p q : Quiver.Path u v}
    (h : p.vertices.map CommonWallComplement.val = q.vertices.map CommonWallComplement.val) :
    p = q := by
  let : ∀ a b : CommonWallComplement W, Subsingleton (a ⟶ b) :=
    fun _ _ => ⟨fun _ _ => PLift.ext (Subsingleton.elim _ _)⟩
  exact ArrowWalk.vertices_injective (Q := fun a b : CommonWallComplement W => a ⟶ b)
    ((List.map_injective_iff.mpr fun _ _ => CommonWallComplement.ext) h)
end PathHelpers

namespace DirectedDiagram

section AllOrder
variable {Γ Λ R V L ι : Type*} [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L}
  {d : PositiveDegrees Γ} [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  (D : DirectedDiagram (d := d) h H ι)

/-- Points avoiding every wall active at any cutoff. -/
abbrev Point := CommonWallComplement D.levelSupport
private def castPoint {D₁ D₂ : DirectedDiagram (d := d) h H ι} (hD : D₁ = D₂) :
    D₁.Point ⥤q D₂.Point := hD ▸ Prefunctor.id D₁.Point
private theorem castPoint_obj_val {D₁ D₂ : DirectedDiagram (d := d) h H ι} (hD : D₁ = D₂)
    (x : D₁.Point) : ((castPoint hD).obj x).val = x.val := by subst hD; rfl
private theorem project_path_restrict {x y : D.Point} (p : Quiver.Path x y) {k l : ℕ}
    (hkl : k ≤ l) :
    (restrictPrefunctor (D.levelSupport l) (Set.inclusion (D.active_mono hkl))).mapPath
        ((CommonWallComplement.projectPrefunctor l).mapPath p) =
      (CommonWallComplement.projectPrefunctor k).mapPath p := by
  induction p with | nil => rfl | cons p a ih => simp only [Prefunctor.mapPath_cons, ih]; rfl
/-- The completed path product along an all-order admissible path. -/
def pathProduct {x y : D.Point} (p : Quiver.Path x y) :
    d.completedBCHGroup (fun n => (ℒ n).restrictScalars ℚ) :=
  ⟨fun k => D.levelPathProduct k ((CommonWallComplement.projectPrefunctor k).mapPath p),
    (mem_completedGroup_iff _ _).mpr fun k l hkl => by
      have hp := D.truncationMap_levelPathProduct hkl
        ((CommonWallComplement.projectPrefunctor l).mapPath p)
      rwa [D.project_path_restrict p hkl] at hp⟩
@[simp] theorem projection_pathProduct (k : ℕ) {x y : D.Point} (p : Quiver.Path x y) :
    projection k (D.pathProduct p) =
      D.levelPathProduct k ((CommonWallComplement.projectPrefunctor k).mapPath p) := by
  rw [projection_apply]; rfl
end AllOrder

private theorem symm_degree_comp {Γ Γ' : Type*} [AddCommGroup Γ] [AddCommGroup Γ']
    {d : PositiveDegrees Γ} {d' : PositiveDegrees Γ'} {T : Γ ≃+ Γ'}
    (hdeg : d'.degree.comp (T : Γ →+ Γ') = d.degree) :
    d.degree.comp (T.symm : Γ' →+ Γ) = d'.degree :=
  AddMonoidHom.ext fun n => by simpa using (DFunLike.congr_fun hdeg (T.symm n)).symm

section Transport
variable {Γ Γ' Λ Λ' R V V' L L' ι κ : Type*} [AddCommGroup Γ] [AddCommGroup Γ']
  [DecidableEq Γ] [DecidableEq Γ'] [AddCommGroup Λ] [AddCommGroup Λ'] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'} {ℒ : Γ → Submodule R L} {ℳ : Γ' → Submodule R L'}
  {d : PositiveDegrees Γ} {d' : PositiveDegrees Γ'}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] [GradedLieAlgebra ℳ] [IsPositiveGrading d' ℳ]
  {i : Λ →+ V} {i' : Λ' →+ V'} {h : Toric.IsIntegralLattice i} {h' : Toric.IsIntegralLattice i'}
  {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ' ℳ}
  (D : DirectedDiagram (d := d) h H ι) (e : Toric.IntegralAffineEquiv h h')
  (E : DirectedWallSpaces.CoordinateChange d d' H H') (hE : E.tangentEquiv = e.latticeEquiv)

/-- Transport every indexed wall of a directed diagram through compatible coordinate changes. -/
def image : DirectedDiagram (d := d') h' H' ι where
  wall j := (D.wall j).image e E hE
  finite_active := by
    simpa only [DirectedWall.image_label,
      DirectedWallSpaces.CoordinateChange.completedEquiv_apply] using
      (E.restrictScalars ℚ).gradedLieHom.hasFiniteSupport_completedMap D.finite_active
@[simp] theorem image_wall (j : ι) : (D.image e E hE).wall j = (D.wall j).image e E hE := (rfl)
@[simp] theorem image_refl :
    D.image (Toric.IntegralAffineEquiv.refl h) (DirectedWallSpaces.CoordinateChange.refl d H)
      (by simp) = D := by apply DirectedDiagram.ext; funext j; simp
/-- Successive coordinate changes compose on directed diagrams. -/
theorem image_image {Γ'' Λ'' V'' L'' : Type*} [AddCommGroup Γ''] [DecidableEq Γ'']
    [AddCommGroup Λ''] [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
    [NormedAddCommGroup V''] [NormedSpace ℝ V''] {ρ'' : Γ'' →+ Λ''} {ℋ : Γ'' → Submodule R L''}
    {d'' : PositiveDegrees Γ''} [GradedLieAlgebra ℋ] [IsPositiveGrading d'' ℋ]
    {i'' : Λ'' →+ V''} {h'' : Toric.IsIntegralLattice i''} {H'' : DirectedWallSpaces ρ'' ℋ}
    (f : Toric.IntegralAffineEquiv h' h'') (F : DirectedWallSpaces.CoordinateChange d' d'' H' H'')
    (hF : F.tangentEquiv = f.latticeEquiv) :
    (D.image e E hE).image f F hF = D.image (e.trans f) (E.trans F) (by simp [hE, hF]) := by
  apply DirectedDiagram.ext; funext j; simp only [image_wall, DirectedWall.image_image]
@[simp] theorem image_symm_image : (D.image e E hE).image e.symm E.symm (by simp [hE]) = D := by
  rw [image_image]; simp
omit D in
/-- Coordinate changes give an equivalence of directed diagram carriers. -/
def imageEquiv : DirectedDiagram (d := d) h H ι ≃ DirectedDiagram (d := d') h' H' ι where
  toFun D := D.image e E hE
  invFun D := D.image e.symm E.symm (by simp [hE])
  left_inv D := D.image_symm_image e E hE
  right_inv D := by simpa using D.image_symm_image e.symm E.symm (by simp [hE])
@[simp] theorem imageEquiv_apply : imageEquiv e E hE D = D.image e E hE := (rfl)
@[simp] theorem imageEquiv_symm_apply (D' : DirectedDiagram (d := d') h' H' ι) :
    (imageEquiv (ι := ι) e E hE).symm D' = D'.image e.symm E.symm (by simp [hE]) := (rfl)

/-- The order-`k` label of a transported wall is the truncated BCH image at any cutoff `a`
covering the modulus. -/
theorem projection_image_wall (k : ℕ) {a : ℕ} (ha : E.degreeMap.modulus k ≤ a) (j : ι) :
    projection k ((D.image e E hE).wall j).label =
      BCHGroup.map ((E.gradedLieHom.restrictScalars ℚ).truncatedMap k ha)
        (projection a (D.wall j).label) := by
  have hcongr : (E.restrictScalars ℚ).gradedLieHom.completedMap =
      (E.gradedLieHom.restrictScalars ℚ).completedMap :=
    GradedLieHom.completedMap_congr _ _ fun _ => by simp
  rw [image_wall, DirectedWall.image_label,
    DirectedWallSpaces.CoordinateChange.completedEquiv_apply, hcongr,
    GradedLieHom.projection_completedMap_of_le _ ha, LieHom.restrictScalars_self]

/-- Any wall active at target order `k` was active at every source cutoff covering the modulus. -/
theorem active_image_subset (k : ℕ) {a : ℕ} (ha : E.degreeMap.modulus k ≤ a) :
    (D.image e E hE).active k ⊆ D.active a := fun j hj => by
  have hne := ((D.image e E hE).mem_active k j).mp hj
  rw [D.projection_image_wall e E hE k ha j] at hne
  exact (D.mem_active a j).mpr fun he => hne (he ▸ map_one _)

/-- When the degree functions match under `E.degreeEquiv`, active wall sets coincide. -/
theorem active_image_eq_of_degree_comp
    (hdeg : d'.degree.comp (E.degreeEquiv : Γ →+ Γ') = d.degree) (k : ℕ) :
    (D.image e E hE).active k = D.active k := by
  refine Subset.antisymm
    (D.active_image_subset e E hE k (E.degreeMap_modulus_le_of_degree_comp hdeg k)) ?_
  have hrev := (D.image e E hE).active_image_subset e.symm E.symm (by simp [hE]) k
    (E.symm.degreeMap_modulus_le_of_degree_comp
      (by simpa only [DirectedWallSpaces.CoordinateChange.symm_degreeEquiv] using
        symm_degree_comp hdeg) k)
  simpa only [image_symm_image] using hrev

/-- Transport an order-`a` admissible path to target order `k`, for `a ≥ E.degreeMap.modulus k`. -/
def imageLevelPath (k : ℕ) {a : ℕ} (ha : E.degreeMap.modulus k ≤ a) :
    WallComplement (D.levelSupport a) ⥤q WallComplement ((D.image e E hE).levelSupport k) :=
  restrictPrefunctor (D.levelSupport a) (Set.inclusion (D.active_image_subset e E hE k ha)) ⋙q
    e.toContinuousAffineEquiv.wallComplementPrefunctor

@[simp] theorem imageLevelPath_obj_val (k : ℕ) {a : ℕ} (ha : E.degreeMap.modulus k ≤ a)
    (x : WallComplement (D.levelSupport a)) :
    ((D.imageLevelPath e E hE k ha).obj x).val = e x.val :=
  congrFun e.coe_toContinuousAffineEquiv x.val
private abbrev levelBCHMap (k : ℕ) {a : ℕ} (ha : E.degreeMap.modulus k ≤ a) :
    (d.bchTower (fun n => (ℒ n).restrictScalars ℚ)).obj (op a) →*
      (d'.bchTower (fun n => (ℳ n).restrictScalars ℚ)).obj (op k) :=
  (BCHGroup.map ((E.gradedLieHom.restrictScalars ℚ).truncatedMap k ha) :
    BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) a) →*
      BCHGroup (d'.truncatedLie (fun n => (ℳ n).restrictScalars ℚ) k))
private theorem eq_one_of_notMem_range_active_image (k : ℕ) {a : ℕ}
    (ha : E.degreeMap.modulus k ≤ a) (j : D.active a)
    (hj : j ∉ range (Set.inclusion (D.active_image_subset e E hE k ha))) :
    levelBCHMap E k ha (projection a (D.wall j).label) = 1 := by
  by_contra hne
  exact hj ⟨⟨j.val, ((D.image e E hE).mem_active k j.val).mpr <|
    by rwa [D.projection_image_wall e E hE k ha j.val]⟩, Subtype.ext rfl⟩
private theorem realCharacter_comp_continuousLinear (k : ℕ) {a : ℕ}
    (ha : E.degreeMap.modulus k ≤ a) (j : (D.image e E hE).active k) :
    ((D.image e E hE).levelNormal k j).comp
        e.toContinuousAffineEquiv.toAffineEquiv.linear.toLinearMap =
      D.levelNormal a (Set.inclusion (D.active_image_subset e E hE k ha) j) := by
  have he : e.toContinuousAffineEquiv.toAffineEquiv = e.toAffineEquiv :=
    AffineEquiv.ext fun x => congrFun e.coe_toContinuousAffineEquiv x
  rw [he]; ext v; exact (D.wall j).realCharacter_image_normal e E hE v
/-- Finite-order path products commute with coordinate changes through the truncated BCH map. -/
@[simp] theorem levelPathProduct_image (k : ℕ) {a : ℕ} (ha : E.degreeMap.modulus k ≤ a)
    {x y : WallComplement (D.levelSupport a)} (p : AdmissiblePLPath x y) :
    (D.image e E hE).levelPathProduct k ((D.imageLevelPath e E hE k ha).mapPath p) =
      BCHGroup.map ((E.gradedLieHom.restrictScalars ℚ).truncatedMap k ha)
        (D.levelPathProduct a p) := by
  let incl := Set.inclusion (D.active_image_subset e E hE k ha); let F := levelBCHMap E k ha
  have hv : ((D.imageLevelPath e E hE k ha).mapPath p).vertices.map WallComplement.val =
      (e.toContinuousAffineEquiv.wallComplementPrefunctor.mapPath
        ((restrictPrefunctor (D.levelSupport a) incl).mapPath p)).vertices.map
        WallComplement.val := by
    simp only [Prefunctor.vertices_mapPath, List.map_map, Function.comp_def,
      imageLevelPath_obj_val, Toric.IntegralAffineEquiv.coe_toContinuousAffineEquiv]
  rw [levelPathProduct_def, levelPathProduct_def]
  exact (Quiver.Path.wallPathProduct_eq_of_map_vertices_eq _ _ _ _ _ hv).trans
    ((wallPathProduct_affineMap e.toContinuousAffineEquiv _ _
      (D.realCharacter_comp_continuousLinear e E hE k ha)
      (fun j => projection a (D.wall (incl j)).label) _
      (fun j l hjl => D.commute_projection_of_affineSpan_eq a (incl j) (incl l) hjl)
      ((D.image e E hE).commute_projection_of_affineSpan_eq k) F
      (fun j => D.projection_image_wall e E hE k ha j.val) _).trans
    ((Quiver.Path.map_wallPathProduct _ _ _ F _).trans
      ((p.wallPathProduct_restrict_congr (Set.inclusion_injective _) rfl rfl
        (D.eq_one_of_notMem_range_active_image e E hE k ha)).trans
        (Quiver.Path.map_wallPathProduct (D.levelNormal a)
          (fun j => projection a (D.wall j).label)
          (D.commute_projection_of_affineSpan_eq a) F p).symm)))

/-- Transport an all-order allowed point by the spatial affine equivalence. -/
def imagePoint (x : D.Point) : (D.image e E hE).Point :=
  ⟨e x.val, fun k j => by
    have hx := ((D.imageLevelPath e E hE k le_rfl).obj
      (x.project (E.degreeMap.modulus k))).notMem j
    simpa only [imageLevelPath_obj_val, CommonWallComplement.project_val] using hx⟩
@[simp] theorem imagePoint_val (x : D.Point) : (D.imagePoint e E hE x).val = e x.val := (rfl)
private theorem project_imagePoint (k : ℕ) (x : D.Point) :
    (D.imagePoint e E hE x).project k =
      (D.imageLevelPath e E hE k le_rfl).obj (x.project (E.degreeMap.modulus k)) :=
  WallComplement.ext (by simp)
/-- Transport all-order admissible paths along a coordinate change. -/
def imagePath : D.Point ⥤q (D.image e E hE).Point where
  obj := D.imagePoint e E hE
  map {x y} a := ⟨fun k => by
    rw [D.project_imagePoint e E hE k x, D.project_imagePoint e E hE k y]
    exact ((D.imageLevelPath e E hE k le_rfl).map
      ((CommonWallComplement.projectPrefunctor (E.degreeMap.modulus k)).map a)).down⟩
@[simp] theorem imagePath_obj (x : D.Point) :
    (D.imagePath e E hE).obj x = D.imagePoint e E hE x := (rfl)
private def invImagePath : (D.image e E hE).Point ⥤q D.Point :=
  (D.image e E hE).imagePath e.symm E.symm (by simp [hE]) ⋙q castPoint (D.image_symm_image e E hE)
private theorem invImagePath_obj_val (u : (D.image e E hE).Point) :
    ((D.invImagePath e E hE).obj u).val = e.symm u.val := by
  rw [invImagePath, Prefunctor.comp_obj, castPoint_obj_val]; rfl
/-- Coordinate changes induce a bijection of all-order allowed points. -/
def imagePointEquiv : D.Point ≃ (D.image e E hE).Point where
  toFun := D.imagePoint e E hE
  invFun := (D.invImagePath e E hE).obj
  left_inv x := CommonWallComplement.ext <| by
    simp [invImagePath_obj_val, Toric.IntegralAffineEquiv.symm_toAffineEquiv]
  right_inv y := CommonWallComplement.ext <| by
    simp [invImagePath_obj_val, Toric.IntegralAffineEquiv.symm_toAffineEquiv]
@[simp] theorem imagePointEquiv_apply (x : D.Point) :
    D.imagePointEquiv e E hE x = D.imagePoint e E hE x := (rfl)
@[simp] theorem imagePointEquiv_symm_val (y : (D.image e E hE).Point) :
    ((D.imagePointEquiv e E hE).symm y).val = e.symm y.val := D.invImagePath_obj_val e E hE y
private theorem invImagePath_imagePath_obj (z : D.Point) :
    (D.invImagePath e E hE).obj ((D.imagePath e E hE).obj z) = z :=
  (D.imagePointEquiv e E hE).symm_apply_apply z
/-- Coordinate changes induce an equivalence of all-order admissible paths. -/
def imagePathEquiv (x y : D.Point) :
    Quiver.Path x y ≃ Quiver.Path ((D.imagePath e E hE).obj x) ((D.imagePath e E hE).obj y) where
  toFun := (D.imagePath e E hE).mapPath
  invFun q := castCommonPath (D.invImagePath_imagePath_obj e E hE x)
    (D.invImagePath_imagePath_obj e E hE y) ((D.invImagePath e E hE).mapPath q)
  left_inv p := commonPath_ext_vertices <| by
    dsimp only; rw [vertices_castCommonPath, Prefunctor.vertices_mapPath,
      Prefunctor.vertices_mapPath, List.map_map, List.map_map]
    exact List.map_congr_left fun u _ => by
      simp [Function.comp_def, invImagePath_obj_val, Toric.IntegralAffineEquiv.symm_toAffineEquiv]
  right_inv q := commonPath_ext_vertices <| by
    dsimp only
    have hmap : ∀ r : Quiver.Path x y,
        ((D.imagePath e E hE).mapPath r).vertices.map CommonWallComplement.val =
          (r.vertices.map CommonWallComplement.val).map e := fun r => by
      rw [Prefunctor.vertices_mapPath, List.map_map, List.map_map]; rfl
    rw [hmap, vertices_castCommonPath, Prefunctor.vertices_mapPath, List.map_map, List.map_map]
    exact List.map_congr_left fun u _ => by
      simp [Function.comp_def, invImagePath_obj_val, Toric.IntegralAffineEquiv.symm_toAffineEquiv]

/-- Completed path products commute with coordinate changes. -/
@[simp] theorem pathProduct_image {x y : D.Point} (p : Quiver.Path x y) :
    (D.image e E hE).pathProduct ((D.imagePath e E hE).mapPath p) =
      (E.restrictScalars ℚ).completedEquiv (D.pathProduct p) := by
  refine CompletedGroup.ext fun k => ?_
  have hcongr : (E.restrictScalars ℚ).gradedLieHom.completedMap =
      (E.gradedLieHom.restrictScalars ℚ).completedMap :=
    GradedLieHom.completedMap_congr _ _ fun _ => by simp
  have hcomp : D.imagePath e E hE ⋙q CommonWallComplement.projectPrefunctor k =
      CommonWallComplement.projectPrefunctor (E.degreeMap.modulus k) ⋙q
        D.imageLevelPath e E hE k le_rfl :=
    Prefunctor.ext (D.project_imagePoint e E hE k) fun _ _ _ => PLift.ext (Subsingleton.elim _ _)
  have hp := congrArg (fun F : D.Point ⥤q WallComplement ((D.image e E hE).levelSupport k) =>
    (D.image e E hE).levelPathProduct k (F.mapPath p)) hcomp
  simp only [Prefunctor.mapPath_comp_apply] at hp
  rw [projection_pathProduct, DirectedWallSpaces.CoordinateChange.completedEquiv_apply, hcongr,
    GradedLieHom.projection_completedMap, LieHom.restrictScalars_self, projection_pathProduct]
  exact hp.trans (D.levelPathProduct_image e E hE k le_rfl
    ((CommonWallComplement.projectPrefunctor (E.degreeMap.modulus k)).mapPath p))

variable {D}

/-- Consistency at a source cutoff covering the modulus implies consistency at target order. -/
theorem IsLevelConsistent.image {k a : ℕ} (ha : E.degreeMap.modulus k ≤ a)
    (hD : D.IsLevelConsistent a) : (D.image e E hE).IsLevelConsistent k := by
  let := h.finiteDimensional
  have hc : WallComplement.IsConsistent (D.levelNormal a) (fun j => projection a (D.wall j).label)
      (D.commute_projection_of_affineSpan_eq a) :=
    (WallComplement.isConsistent_iff _ _ _).mpr fun _ _ p q => by
      simpa only [levelPathProduct_def] using hD.levelPathProduct_eq p q
  let incl := Set.inclusion (D.active_image_subset e E hE k ha)
  have hr := (hc.map (levelBCHMap E k ha)).restrict incl (Set.inclusion_injective _)
    (D.eq_one_of_notMem_range_active_image e E hE k ha) (fun j => (D.wall j).isConvexPolyhedron)
    (fun j => (D.wall j).finrank_direction_add_one)
    (fun j => (D.wall (incl j)).direction_support.ge)
  have haff := isConsistent_affineMap e.toContinuousAffineEquiv
    (D.realCharacter_comp_continuousLinear e E hE k ha)
    ((D.image e E hE).commute_projection_of_affineSpan_eq k)
    (fun j => D.projection_image_wall e E hE k ha j.val) hr
  refine ((D.image e E hE).isLevelConsistent_iff k).mpr fun _ _ p q => ?_
  rw [levelPathProduct_def, levelPathProduct_def]; exact haff.wallPathProduct_eq p q

theorem IsConsistent.image (hD : D.IsConsistent) : (D.image e E hE).IsConsistent :=
  (isConsistent_iff _).mpr fun k =>
    ((isConsistent_iff _).mp hD (E.degreeMap.modulus k)).image e E hE le_rfl
@[simp] theorem isConsistent_image_iff : (D.image e E hE).IsConsistent ↔ D.IsConsistent :=
  ⟨fun h => by simpa only [image_symm_image] using h.image e.symm E.symm (by simp [hE]),
    fun h => h.image e E hE⟩
theorem isLevelConsistent_image_iff (hdeg : d'.degree.comp (E.degreeEquiv : Γ →+ Γ') = d.degree)
    (k : ℕ) : (D.image e E hE).IsLevelConsistent k ↔ D.IsLevelConsistent k :=
  ⟨fun h => by
    have h' := IsLevelConsistent.image e.symm E.symm (by simp [hE])
      (E.symm.degreeMap_modulus_le_of_degree_comp
        (by simpa only [DirectedWallSpaces.CoordinateChange.symm_degreeEquiv] using
          symm_degree_comp hdeg) k) h
    simpa only [image_symm_image] using h',
    fun h => h.image e E hE (E.degreeMap_modulus_le_of_degree_comp hdeg k)⟩

private theorem exists_ball_path {μ : Type*} (G : DirectedDiagram (d := d') h' H' μ) (k : ℕ)
    {c : V'} {r : ℝ} (hav : ∀ w ∈ Metric.ball c r, ∀ j, w ∉ G.levelSupport k j)
    {x y : WallComplement (G.levelSupport k)} (hx : x.val ∈ Metric.ball c r)
    (hy : y.val ∈ Metric.ball c r) : ∃ p : AdmissiblePLPath x y, G.levelPathProduct k p = 1 :=
  let ⟨p, hp⟩ := AdmissiblePLPath.exists_wallPathProduct_eq_one_of_segment_subset
    (W := G.levelSupport k) (ν := G.levelNormal k)
    (label := fun j => projection k (G.wall j).label)
    (hcomm := G.commute_projection_of_affineSpan_eq k) (fun j => (G.wall j).isConvexPolyhedron)
    (fun j => (G.wall j).finrank_direction_add_one) Metric.isOpen_ball
    (fun w hw j _ => hav w hw j) ((convex_ball c r).segment_subset hx hy)
  ⟨p, by simpa only [levelPathProduct_def] using hp⟩

private theorem exists_levelShift (F : DirectedDiagram (d := d) h H κ) (k : ℕ) {a : ℕ}
    (ha : E.degreeMap.modulus k ≤ a) (x : WallComplement ((D.image e E hE).levelSupport k))
    (x' : WallComplement ((F.image e E hE).levelSupport k)) (hx : x.val = x'.val) :
    ∃ (u : WallComplement (D.levelSupport a)) (v : WallComplement (F.levelSupport a))
      (p : AdmissiblePLPath x ((D.imageLevelPath e E hE k ha).obj u))
      (q : AdmissiblePLPath x' ((F.imageLevelPath e E hE k ha).obj v)),
      u.val = v.val ∧ (D.image e E hE).levelPathProduct k p = 1 ∧
        (F.image e E hE).levelPathProduct k q = 1 := by
  let D' := D.image e E hE; let F' := F.image e E hE
  have hU : IsOpen ((⋂ j, (D'.levelSupport k j)ᶜ) ∩ ⋂ j, (F'.levelSupport k j)ᶜ) :=
    (isOpen_iInter_of_finite fun j : D'.active k =>
      (D'.wall j).isConvexPolyhedron.isClosed.isOpen_compl).inter
    (isOpen_iInter_of_finite fun j : F'.active k =>
      (F'.wall j).isConvexPolyhedron.isClosed.isOpen_compl)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x.val
    ⟨mem_iInter.mpr x.notMem, hx ▸ mem_iInter.mpr x'.notMem⟩
  let := h'.finiteDimensional
  let S : D.active a ⊕ F.active a → AffineSubspace ℝ V' :=
    Sum.elim (fun j => affineSpan ℝ (D'.wall j).support) (fun j => affineSpan ℝ (F'.wall j).support)
  have hne (s : D.active a ⊕ F.active a) : S s ≠ ⊤ := by
    rcases s with j | j <;>
      exact AffineSubspace.ne_top_of_finrank_direction_add_one_eq _
        (DirectedWall.finrank_direction_add_one _)
  obtain ⟨z, hz, hzS⟩ := AffineSubspace.exists_dist_lt_genericLocus S hne x.val hr
  let u : WallComplement (D.levelSupport a) := ⟨e.symm z, fun j hzj => hzS (.inl j) <|
    subset_affineSpan ℝ _ (by rw [image_wall, DirectedWall.image_support]; exact
      ⟨e.symm z, hzj, by simp [Toric.IntegralAffineEquiv.symm_toAffineEquiv]⟩)⟩
  let v : WallComplement (F.levelSupport a) := ⟨e.symm z, fun j hzj => hzS (.inr j) <|
    subset_affineSpan ℝ _ (by rw [image_wall, DirectedWall.image_support]; exact
      ⟨e.symm z, hzj, by simp [Toric.IntegralAffineEquiv.symm_toAffineEquiv]⟩)⟩
  have hzu : ((D.imageLevelPath e E hE k ha).obj u).val = z := by
    simp [u, Toric.IntegralAffineEquiv.symm_toAffineEquiv]
  have hzv : ((F.imageLevelPath e E hE k ha).obj v).val = z := by
    simp [v, Toric.IntegralAffineEquiv.symm_toAffineEquiv]
  obtain ⟨p, hp⟩ := exists_ball_path D' k (fun w hw j => mem_iInter.mp (hball hw).1 j)
    (Metric.mem_ball_self hr) (hzu ▸ hz)
  have hx' : x'.val ∈ Metric.ball x.val r := hx ▸ (Metric.mem_ball_self hr : x.val ∈ _)
  obtain ⟨q, hq⟩ := exists_ball_path F' k (fun w hw j => mem_iInter.mp (hball hw).2 j)
    hx' (hzv ▸ hz)
  exact ⟨u, v, p, q, rfl, hp, hq⟩

/-- Transport equivalence at a source cutoff covering the modulus implies target equivalence. -/
theorem LevelTransportEquiv.image {F : DirectedDiagram (d := d) h H κ} {k a : ℕ}
    (ha : E.degreeMap.modulus k ≤ a) (hDF : D.LevelTransportEquiv F a) :
    (D.image e E hE).LevelTransportEquiv (F.image e E hE) k := by
  have hDk := ((D.levelTransportEquiv_self_iff a).mp (hDF.trans hDF.symm)).image e E hE ha
  have hFk := ((F.levelTransportEquiv_self_iff a).mp (hDF.symm.trans hDF)).image e E hE ha
  refine ((D.image e E hE).levelTransportEquiv_iff (F.image e E hE) k).mpr
    fun x y x' y' p q hx hy => ?_
  obtain ⟨ux, vx, px, qx, huvx, hpx, hqx⟩ := D.exists_levelShift e E hE F k ha x x' hx
  obtain ⟨uy, vy, py, qy, huvy, hpy, hqy⟩ := D.exists_levelShift e E hE F k ha y y' hy
  obtain ⟨rD⟩ := D.exists_levelPath a ux uy; obtain ⟨rF⟩ := F.exists_levelPath a vx vy
  have h1 := hDk.levelPathProduct_eq p
    ((px.comp ((D.imageLevelPath e E hE k ha).mapPath rD)).comp py.reverse)
  have h2 := hFk.levelPathProduct_eq q
    ((qx.comp ((F.imageLevelPath e E hE k ha).mapPath rF)).comp qy.reverse)
  simp only [levelPathProduct_comp, levelPathProduct_reverse, hpx, hpy, hqx, hqy, inv_one,
    one_mul, mul_one] at h1 h2
  rw [levelPathProduct_image] at h1 h2
  exact h1.trans ((congrArg _ ((D.levelTransportEquiv_iff F a).mp hDF rD rF huvx huvy)).trans
    h2.symm)

theorem TransportEquiv.image {F : DirectedDiagram (d := d) h H κ} (hDF : D.TransportEquiv F) :
    (D.image e E hE).TransportEquiv (F.image e E hE) :=
  ((D.image e E hE).transportEquiv_iff _).mpr fun k =>
    ((D.transportEquiv_iff F).mp hDF (E.degreeMap.modulus k)).image e E hE le_rfl
@[simp] theorem transportEquiv_image_iff {F : DirectedDiagram (d := d) h H κ} :
    (D.image e E hE).TransportEquiv (F.image e E hE) ↔ D.TransportEquiv F :=
  ⟨fun h => by simpa only [image_symm_image] using h.image e.symm E.symm (by simp [hE]),
    fun h => h.image e E hE⟩
theorem levelTransportEquiv_image_iff {F : DirectedDiagram (d := d) h H κ}
    (hdeg : d'.degree.comp (E.degreeEquiv : Γ →+ Γ') = d.degree) (k : ℕ) :
    (D.image e E hE).LevelTransportEquiv (F.image e E hE) k ↔ D.LevelTransportEquiv F k :=
  ⟨fun h => by
    have h' := LevelTransportEquiv.image e.symm E.symm (by simp [hE])
      (E.symm.degreeMap_modulus_le_of_degree_comp
        (by simpa only [DirectedWallSpaces.CoordinateChange.symm_degreeEquiv] using
          symm_degree_comp hdeg) k) h
    simpa only [image_symm_image] using h',
    fun h => h.image e E hE (E.degreeMap_modulus_le_of_degree_comp hdeg k)⟩

theorem IsOutgoingCompletion.image {F : DirectedDiagram (d := d) h H (ι ⊕ κ)}
    (hF : D.IsOutgoingCompletion F) :
    (D.image e E hE).IsOutgoingCompletion (F.image e E hE) where
  wall_inl j := by simp only [image_wall, hF.wall_inl]
  outgoing j := by simpa only [image_wall, DirectedWall.outgoing_image_iff] using hF.outgoing j
  consistent := hF.consistent.image e E hE
@[simp] theorem isOutgoingCompletion_image_iff {F : DirectedDiagram (d := d) h H (ι ⊕ κ)} :
    (D.image e E hE).IsOutgoingCompletion (F.image e E hE) ↔ D.IsOutgoingCompletion F :=
  ⟨fun h => by simpa only [image_symm_image] using h.image e.symm E.symm (by simp [hE]),
    fun h => h.image e E hE⟩
theorem IsOutgoingCompletion.transportEquiv_image {μ : Type*}
    {F : DirectedDiagram (d := d) h H (ι ⊕ κ)} {F' : DirectedDiagram (d := d') h' H' (ι ⊕ μ)}
    (hF : D.IsOutgoingCompletion F) (hF' : (D.image e E hE).IsOutgoingCompletion F') :
    F'.TransportEquiv (F.image e E hE) :=
  F'.outgoingCompletion_unique (F.image e E hE)
    (fun j => (hF'.wall_inl j).trans ((hF.image e E hE).wall_inl j).symm)
    hF'.consistent (hF.image e E hE).consistent (fun _ j _ => hF'.outgoing j)
    (fun _ j _ => (hF.image e E hE).outgoing j)
end Transport

section Swap
variable {Γ R L ι : Type*} [AddCommGroup Γ] [DecidableEq Γ] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {ρ : Γ →+ ℤ × ℤ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] {H : DirectedWallSpaces ρ ℒ}
  {h : Toric.IsIntegralLattice ((Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ))}

/-- The coordinate swap `(x, y) ↦ (y, x)` on `ℤ² ⊆ ℝ²` as an integral affine equivalence. -/
def planeSwapEquiv (h : Toric.IsIntegralLattice ((Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ))) :
    Toric.IntegralAffineEquiv h h :=
  Toric.IntegralAffineEquiv.ofLatticeEquiv h h AddEquiv.prodComm
@[simp] theorem planeSwapEquiv_apply (x : ℝ × ℝ) : planeSwapEquiv h x = x.swap := by
  have hext : (LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ) =
      h.extend ((Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)) AddEquiv.prodComm.toAddMonoidHom :=
    h.eq_extend (g := (LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)) fun _ => Prod.ext rfl rfl
  simpa [planeSwapEquiv, Prod.swap] using
    (congrArg (fun g : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ => g x) hext).symm
@[simp] theorem planeSwapEquiv_latticeEquiv : (planeSwapEquiv h).latticeEquiv = AddEquiv.prodComm :=
  by simp [planeSwapEquiv]

/-- The plane coordinate swap reverses orientation: its linear part has determinant `-1`. -/
theorem det_planeSwapEquiv :
    LinearMap.det ((planeSwapEquiv h).toAffineEquiv.linear : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = -1 := by
  rw [LinearMap.det_finTwoProd]
  have hlin (x : ℝ × ℝ) : (planeSwapEquiv h).toAffineEquiv.linear x = x.swap := by
    simpa using ((planeSwapEquiv h).toAffineEquiv.map_vadd 0 x).symm.trans (planeSwapEquiv_apply _)
  simp [hlin]

/-- The determinant `-1` swap carries `{x = 0}` with normal `e₁*` to `{y = 0}` with normal `e₂*`,
preserving its ray and label without inversion. -/
theorem swap_ofAffineHyperplane_fst (hm : AddMonoidHom.fst ℤ ℤ ≠ 0) (w : SupportedRay d)
    (hw : AddMonoidHom.fst ℤ ℤ (ρ w.generator) = 0)
    (g : (H.restrictScalars ℚ).wallGroup d w (AddMonoidHom.fst ℤ ℤ)) :
    let W := (DirectedWall.ofAffineHyperplane h H (AddMonoidHom.fst ℤ ℤ) hm 0 w hw g).image
      (planeSwapEquiv h) (DirectedWallSpaces.CoordinateChange.ofTangentEquiv d H AddEquiv.prodComm)
      (by simp)
    W.normal = AddMonoidHom.snd ℤ ℤ ∧ W.support = {x | x.2 = 0} ∧ W.ray = w ∧ W.label = g := by
  refine ⟨by ext x; simp, ?_, by apply SupportedRay.ext; simp, by simp⟩
  ext x
  have hval (u : ℝ × ℝ) : h.realCharacter (AddMonoidHom.fst ℤ ℤ) u = u.1 := by
    rw [← h.eq_realCharacter (φ := LinearMap.fst ℝ ℝ ℝ) fun _ => by simp]; rfl
  simp only [DirectedWall.image_support, DirectedWall.ofAffineHyperplane_support, hval,
    Set.mem_image, Set.mem_ofPred_eq, planeSwapEquiv_apply]
  exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hx => ⟨x.swap, hx, Prod.swap_swap x⟩⟩

/-- Despite having determinant `-1`, the plane coordinate swap leaves path products unchanged. -/
theorem pathProduct_planeSwap (D : DirectedDiagram (d := d) h H ι) {x y : D.Point}
    (p : Quiver.Path x y) :
    let E := DirectedWallSpaces.CoordinateChange.ofTangentEquiv d H AddEquiv.prodComm
    (D.image (planeSwapEquiv h) E (by simp [E])).pathProduct
        ((D.imagePath (planeSwapEquiv h) E (by simp [E])).mapPath p) = D.pathProduct p := by simp
end Swap

end DirectedDiagram
end TauCeti
