/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude Code
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Assembly
public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.AffineTransport
public import TauCeti.Geometry.ScatteringDiagram.Path.Affine.Product
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Path
-- Expose `DirectedWall.image.support` privately so transported level supports compute.
import all TauCeti.Geometry.ScatteringDiagram.DirectedWall.AffineTransport
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Uniqueness
import TauCeti.Geometry.ScatteringDiagram.Path.Restriction.Consistency
import TauCeti.Geometry.Toric.Algebraic.IntegralAffine.PlaneSwap

/-!
# Affine transport of directed scattering diagrams

Compatible spatial and algebraic coordinate changes transport directed diagrams, preserving finite
activity, incomingness and outgoingness. Target-active walls at order `k` lie in those active at
any source cutoff `a ≥ E.degreeMap.modulus k`. Matching degrees give equality for `a = k`.
Finite-order and all-order path products commute with the induced BCH maps.
At cutoffs covering one another, consistency and transport equivalence are preserved
and reflected. Matching degrees suffice at equal cutoffs. The all-order results need no
degree equality and include outgoing completions and uniqueness up to transport equivalence.
As a check, the determinant `-1` plane swap preserves labels and path products.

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

namespace DirectedDiagram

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

/-- An affine coordinate change takes a diagram of full hyperplanes to one of full hyperplanes. -/
theorem fullHyperplanes_image
    (hfull : ∀ j, ∃ t, (D.wall j).support = {x | h.realCharacter (D.wall j).normal x = t}) :
    ∀ j, ∃ t, ((D.image e E hE).wall j).support =
      {x | h'.realCharacter ((D.image e E hE).wall j).normal x = t} := by
  intro j
  obtain ⟨t, ht⟩ := hfull j
  exact ⟨t + h'.realCharacter ((D.image e E hE).wall j).normal (e 0),
    by simpa only [image_wall] using (D.wall j).image_support_eq_hyperplane e E hE ht⟩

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

/-- Transporting a diagram back to its original coordinates and forward again recovers it. -/
@[simp] theorem image_image_symm (D' : DirectedDiagram (d := d') h' H' ι) :
    (D'.image e.symm E.symm (by simp [hE])).image e E hE = D' := by
  simpa using D'.image_symm_image e.symm E.symm (by simp [hE])
omit D in
/-- Coordinate changes give an equivalence of directed diagram carriers. -/
def imageEquiv : DirectedDiagram (d := d) h H ι ≃ DirectedDiagram (d := d') h' H' ι where
  toFun D := D.image e E hE
  invFun D := D.image e.symm E.symm (by simp [hE])
  left_inv D := D.image_symm_image e E hE
  right_inv D := image_image_symm e E hE D
@[simp] theorem imageEquiv_apply : imageEquiv e E hE D = D.image e E hE := (rfl)
@[simp] theorem imageEquiv_symm_apply (D' : DirectedDiagram (d := d') h' H' ι) :
    (imageEquiv (ι := ι) e E hE).symm D' = D'.image e.symm E.symm (by simp [hE]) := (rfl)

/-- The order-`k` label of a transported wall is the truncated BCH image at any cutoff `a`
covering the modulus. -/
theorem projection_image_wall (k : ℕ) {a : ℕ} (ha : E.degreeMap.modulus k ≤ a) (j : ι) :
    projection k ((D.image e E hE).wall j).label =
      BCHGroup.map ((E.gradedLieHom.restrictScalars ℚ).truncatedMap k ha)
        (projection a (D.wall j).label) := by
  rw [image_wall, DirectedWall.image_label, E.projection_restrictScalars_completedEquiv k ha]

/-- Any wall active at target order `k` was active at every source cutoff covering the modulus. -/
theorem active_image_subset (k : ℕ) {a : ℕ} (ha : E.degreeMap.modulus k ≤ a) :
    (D.image e E hE).active k ⊆ D.active a := fun j hj => by
  have hne := ((D.image e E hE).mem_active k j).mp hj
  rw [D.projection_image_wall e E hE k ha j] at hne
  exact (D.mem_active a j).mpr fun he => hne (he ▸ map_one _)

/-- Cutoffs that cover each other have the same active walls. -/
theorem active_image_eq_of_modulus_le {a k : ℕ}
    (ha : E.degreeMap.modulus k ≤ a) (hk : E.symm.degreeMap.modulus a ≤ k) :
    (D.image e E hE).active k = D.active a := by
  refine Subset.antisymm (D.active_image_subset e E hE k ha) ?_
  have hrev := (D.image e E hE).active_image_subset e.symm E.symm (by simp [hE]) a hk
  simpa only [image_symm_image] using hrev

/-- When the degree functions match under `E.degreeEquiv`, active wall sets coincide. -/
theorem active_image_eq_of_degree_comp
    (hdeg : d'.degree.comp (E.degreeEquiv : Γ →+ Γ') = d.degree) (k : ℕ) :
    (D.image e E hE).active k = D.active k := by
  exact D.active_image_eq_of_modulus_le e E hE
    (E.degreeMap_modulus_le_of_degree_comp hdeg k)
    (E.symm_degreeMap_modulus_le_of_degree_comp hdeg k)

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
  rw [e.toContinuousAffineEquiv_toAffineEquiv]
  ext v
  exact (D.wall j).realCharacter_image_normal e E hE v
/-- Finite-order path products commute with coordinate changes through the truncated BCH map. -/
@[simp] theorem levelPathProduct_image (k : ℕ) {a : ℕ} (ha : E.degreeMap.modulus k ≤ a)
    {x y : WallComplement (D.levelSupport a)} (p : AdmissiblePLPath x y) :
    (D.image e E hE).levelPathProduct k ((D.imageLevelPath e E hE k ha).mapPath p) =
      BCHGroup.map ((E.gradedLieHom.restrictScalars ℚ).truncatedMap k ha)
        (D.levelPathProduct a p) := by
  let incl := Set.inclusion (D.active_image_subset e E hE k ha); let F := levelBCHMap E k ha
  rw [levelPathProduct_def, levelPathProduct_def, imageLevelPath]
  -- The target supports reduce to the affine images of the restricted source supports.
  erw [Prefunctor.mapPath_comp_apply, ← Quiver.Path.affineMap_def]
  exact
    (Quiver.Path.wallPathProduct_affineMap e.toContinuousAffineEquiv _ _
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
          (D.commute_projection_of_affineSpan_eq a) F p).symm))

/-- Transport an all-order allowed point by the spatial affine equivalence. -/
def imagePoint (x : D.Point) : (D.image e E hE).Point :=
  ⟨e x.val, fun k j => by
    have hx := ((D.imageLevelPath e E hE k le_rfl).obj
      (x.project (E.degreeMap.modulus k))).notMem j
    simpa only [imageLevelPath_obj_val, CommonWallComplement.project_val] using hx⟩
@[simp] theorem imagePoint_val (x : D.Point) : (D.imagePoint e E hE x).val = e x.val := (rfl)
/-- The order-`k` projection of a transported point is its projection at the modulus
followed by finite-order transport. -/
theorem project_imagePoint (k : ℕ) (x : D.Point) :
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

instance imageLevelPath_mapReverse (k : ℕ) {a : ℕ} (ha : E.degreeMap.modulus k ≤ a) :
    (D.imageLevelPath e E hE k ha).MapReverse where
  map_reverse' _ := Subsingleton.elim _ _

instance imagePath_mapReverse : (D.imagePath e E hE).MapReverse where
  map_reverse' _ := Subsingleton.elim _ _

/-- All-order path transport followed by projection to order `k` equals projection at the
modulus followed by finite-order path transport. -/
theorem imagePath_comp_projectPrefunctor (k : ℕ) :
    D.imagePath e E hE ⋙q CommonWallComplement.projectPrefunctor k =
      CommonWallComplement.projectPrefunctor (E.degreeMap.modulus k) ⋙q
        D.imageLevelPath e E hE k le_rfl :=
    Prefunctor.ext (D.project_imagePoint e E hE k) fun _ _ _ => PLift.ext (Subsingleton.elim _ _)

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
/-- Coordinate changes induce an equivalence of all-order admissible paths. -/
def imagePathEquiv (x y : D.Point) :
    Quiver.Path x y ≃ Quiver.Path ((D.imagePath e E hE).obj x) ((D.imagePath e E hE).obj y) where
  toFun := (D.imagePath e E hE).mapPath
  invFun q := Quiver.Path.cast ((D.imagePointEquiv e E hE).symm_apply_apply x)
    ((D.imagePointEquiv e E hE).symm_apply_apply y) ((D.invImagePath e E hE).mapPath q)
  left_inv p := Prefunctor.cast_mapPath_mapPath (D.imagePath e E hE) (D.invImagePath e E hE)
    (D.imagePointEquiv e E hE).symm_apply_apply (fun _ => Subsingleton.elim _ _) p
  right_inv q := by
    dsimp only
    -- The endpoint equalities use the point equivalence underlying the two prefunctors.
    erw [Prefunctor.mapPath_cast]
    exact Prefunctor.cast_mapPath_mapPath (D.invImagePath e E hE) (D.imagePath e E hE)
      (D.imagePointEquiv e E hE).apply_symm_apply (fun _ => Subsingleton.elim _ _) q

@[simp] theorem imagePathEquiv_apply {x y : D.Point} (p : Quiver.Path x y) :
    D.imagePathEquiv e E hE x y p = (D.imagePath e E hE).mapPath p := (rfl)

/-- Completed path products commute with coordinate changes. -/
@[simp] theorem pathProduct_image {x y : D.Point} (p : Quiver.Path x y) :
    (D.image e E hE).pathProduct ((D.imagePath e E hE).mapPath p) =
      (E.restrictScalars ℚ).completedEquiv (D.pathProduct p) := by
  refine CompletedGroup.ext fun k => ?_
  have hp := congrArg (fun F : D.Point ⥤q WallComplement ((D.image e E hE).levelSupport k) =>
    (D.image e E hE).levelPathProduct k (F.mapPath p)) (D.imagePath_comp_projectPrefunctor e E hE k)
  simp only [Prefunctor.mapPath_comp_apply] at hp
  rw [projection_pathProduct, E.projection_restrictScalars_completedEquiv k le_rfl,
    projection_pathProduct]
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
  have haff := hr.affineMap e.toContinuousAffineEquiv
    (D.realCharacter_comp_continuousLinear e E hE k ha)
    ((D.image e E hE).commute_projection_of_affineSpan_eq k)
    (fun j => D.projection_image_wall e E hE k ha j.val)
  refine ((D.image e E hE).isLevelConsistent_iff k).mpr fun _ _ p q => ?_
  rw [levelPathProduct_def, levelPathProduct_def]; exact haff.wallPathProduct_eq p q

/-- Consistency at all orders is preserved without requiring equal degree functions. -/
theorem IsConsistent.image (hD : D.IsConsistent) : (D.image e E hE).IsConsistent :=
  (isConsistent_iff _).mpr fun k =>
    ((isConsistent_iff _).mp hD (E.degreeMap.modulus k)).image e E hE le_rfl
/-- Image and source are consistent simultaneously, without matching the degree functions. -/
@[simp] theorem isConsistent_image_iff : (D.image e E hE).IsConsistent ↔ D.IsConsistent :=
  ⟨fun h => by simpa only [image_symm_image] using h.image e.symm E.symm (by simp [hE]),
    fun h => h.image e E hE⟩

/-- Two cutoffs covering each other give equivalent IsLevelConsistent conditions. -/
theorem isLevelConsistent_image_iff_of_modulus_le {a k : ℕ}
    (ha : E.degreeMap.modulus k ≤ a) (hk : E.symm.degreeMap.modulus a ≤ k) :
    (D.image e E hE).IsLevelConsistent k ↔ D.IsLevelConsistent a :=
  ⟨fun h => by
    have h' := IsLevelConsistent.image e.symm E.symm (by simp [hE]) hk h
    simpa only [image_symm_image] using h',
    fun h => h.image e E hE ha⟩

/-- Matching degrees allow consistency to be compared at the same finite cutoff. -/
theorem isLevelConsistent_image_iff (hdeg : d'.degree.comp (E.degreeEquiv : Γ →+ Γ') = d.degree)
    (k : ℕ) : (D.image e E hE).IsLevelConsistent k ↔ D.IsLevelConsistent k :=
  isLevelConsistent_image_iff_of_modulus_le e E hE
    (E.degreeMap_modulus_le_of_degree_comp hdeg k)
    (E.symm_degreeMap_modulus_le_of_degree_comp hdeg k)

private theorem exists_levelShift (F : DirectedDiagram (d := d) h H κ) (k : ℕ) {a : ℕ}
    (ha : E.degreeMap.modulus k ≤ a) (x : WallComplement ((D.image e E hE).levelSupport k))
    (x' : WallComplement ((F.image e E hE).levelSupport k)) (hx : x.val = x'.val) :
    ∃ (u : WallComplement (D.levelSupport a)) (v : WallComplement (F.levelSupport a))
      (p : AdmissiblePLPath x ((D.imageLevelPath e E hE k ha).obj u))
      (q : AdmissiblePLPath x' ((F.imageLevelPath e E hE k ha).obj v)),
      u.val = v.val ∧ (D.image e E hE).levelPathProduct k p = 1 ∧
        (F.image e E hE).levelPathProduct k q = 1 := by
  let D' := D.image e E hE; let F' := F.image e E hE
  let S : D.active a ⊕ F.active a → Set V' :=
    Sum.elim (fun j => (D'.wall j).support) (fun j => (F'.wall j).support)
  have hne (s : D.active a ⊕ F.active a) : affineSpan ℝ (S s) ≠ ⊤ := by
    rcases s with j | j <;>
      exact AffineSubspace.ne_top_of_finrank_direction_add_one_eq _
        (DirectedWall.finrank_direction_add_one _)
  obtain ⟨z, u', v', p, q, hu, hv, hp, hq⟩ := D'.exists_levelTransportShift S hne F' k x x' hx
  have he : e (e.symm z.val) = z.val := by simp [Toric.IntegralAffineEquiv.symm_toAffineEquiv]
  have hS (s : D.active a ⊕ F.active a) :
      S s = e '' Sum.elim (D.levelSupport a) (F.levelSupport a) s := by
    cases s <;> simp only [S, D', F', Sum.elim_inl, Sum.elim_inr, levelSupport, image_wall,
      DirectedWall.image_support]
  have hz (s : D.active a ⊕ F.active a) :
      e.symm z.val ∉ Sum.elim (D.levelSupport a) (F.levelSupport a) s := by
    intro hs
    apply z.notMem s
    rw [← he, hS]
    exact Set.mem_image_of_mem e hs
  let u : WallComplement (D.levelSupport a) := ⟨e.symm z.val, fun j ↦ hz (.inl j)⟩
  let v : WallComplement (F.levelSupport a) := ⟨e.symm z.val, fun j ↦ hz (.inr j)⟩
  have hu' : u' = (D.imageLevelPath e E hE k ha).obj u := WallComplement.ext (by
    rw [imageLevelPath_obj_val]
    exact hu.trans he.symm)
  have hv' : v' = (F.imageLevelPath e E hE k ha).obj v := WallComplement.ext (by
    rw [imageLevelPath_obj_val]
    exact hv.symm.trans he.symm)
  subst u' v'
  exact ⟨u, v, p, q, rfl, hp, hq⟩

/-- Transport equivalence at a source cutoff covering the modulus implies target equivalence. -/
theorem LevelTransportEquiv.image {F : DirectedDiagram (d := d) h H κ} {k a : ℕ}
    (ha : E.degreeMap.modulus k ≤ a) (hDF : D.LevelTransportEquiv F a) :
    (D.image e E hE).LevelTransportEquiv (F.image e E hE) k := by
  have hDk := ((D.levelTransportEquiv_self_iff a).mp (hDF.trans hDF.symm)).image e E hE ha
  have hFk := ((F.levelTransportEquiv_self_iff a).mp (hDF.symm.trans hDF)).image e E hE ha
  refine levelTransportEquiv_of_mapPath (D.imageLevelPath e E hE k ha)
    (F.imageLevelPath e E hE k ha) hDk hFk (D.exists_levelShift e E hE F k ha) ?_
  intro _ _ _ _ p q hx hy
  rw [levelPathProduct_image, levelPathProduct_image,
    (D.levelTransportEquiv_iff F a).mp hDF p q hx hy]

/-- Transport equivalence at all orders is preserved by a change of coordinates.
See `LevelTransportEquiv.image` and `levelTransportEquiv_image_iff_of_modulus_le` for the
fixed-cutoff statements. -/
theorem TransportEquiv.image {F : DirectedDiagram (d := d) h H κ} (hDF : D.TransportEquiv F) :
    (D.image e E hE).TransportEquiv (F.image e E hE) :=
  ((D.image e E hE).transportEquiv_iff _).mpr fun k =>
    ((D.transportEquiv_iff F).mp hDF (E.degreeMap.modulus k)).image e E hE le_rfl
/-- All-order transport equivalence is preserved and reflected without matching degrees. -/
@[simp] theorem transportEquiv_image_iff {F : DirectedDiagram (d := d) h H κ} :
    (D.image e E hE).TransportEquiv (F.image e E hE) ↔ D.TransportEquiv F :=
  ⟨fun h => by simpa only [image_symm_image] using h.image e.symm E.symm (by simp [hE]),
    fun h => h.image e E hE⟩

/-- Two cutoffs covering each other give equivalent LevelTransportEquiv conditions. -/
theorem levelTransportEquiv_image_iff_of_modulus_le {F : DirectedDiagram (d := d) h H κ}
    {a k : ℕ}
    (ha : E.degreeMap.modulus k ≤ a) (hk : E.symm.degreeMap.modulus a ≤ k) :
    (D.image e E hE).LevelTransportEquiv (F.image e E hE) k ↔ D.LevelTransportEquiv F a :=
  ⟨fun h => by
    have h' := LevelTransportEquiv.image e.symm E.symm (by simp [hE]) hk h
    simpa only [image_symm_image] using h',
    fun h => h.image e E hE ha⟩

/-- Matching degrees allow comparison of transports at a common cutoff. -/
theorem levelTransportEquiv_image_iff {F : DirectedDiagram (d := d) h H κ}
    (hdeg : d'.degree.comp (E.degreeEquiv : Γ →+ Γ') = d.degree) (k : ℕ) :
    (D.image e E hE).LevelTransportEquiv (F.image e E hE) k ↔ D.LevelTransportEquiv F k :=
  levelTransportEquiv_image_iff_of_modulus_le e E hE
    (E.degreeMap_modulus_le_of_degree_comp hdeg k)
    (E.symm_degreeMap_modulus_le_of_degree_comp hdeg k)

/-- Transport preserves the original walls, outgoing added walls and consistency. -/
theorem IsOutgoingCompletion.image {F : DirectedDiagram (d := d) h H (ι ⊕ κ)}
    (hF : D.IsOutgoingCompletion F) :
    (D.image e E hE).IsOutgoingCompletion (F.image e E hE) where
  wall_inl j := by simp only [image_wall, hF.wall_inl]
  outgoing j := by simpa only [image_wall, DirectedWall.outgoing_image_iff] using hF.outgoing j
  consistent := hF.consistent.image e E hE
/-- An image is an outgoing completion exactly when its source is one. -/
@[simp] theorem isOutgoingCompletion_image_iff {F : DirectedDiagram (d := d) h H (ι ⊕ κ)} :
    (D.image e E hE).IsOutgoingCompletion (F.image e E hE) ↔ D.IsOutgoingCompletion F :=
  ⟨fun h => by simpa only [image_symm_image] using h.image e.symm E.symm (by simp [hE]),
    fun h => h.image e E hE⟩
/-- Any outgoing completion of the image is transport-equivalent to the transported
completion, even when the added walls have different index types. -/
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
open Toric
local notation "h₂" => isIntegralLattice_castAddHom.prod isIntegralLattice_castAddHom

/-- Despite having determinant `-1`, the plane coordinate swap leaves path products unchanged. -/
example (D : DirectedDiagram (d := d) h₂ H ι) {x y : D.Point}
    (p : Quiver.Path x y) :
    let E := DirectedWallSpaces.CoordinateChange.ofTangentEquiv d H AddEquiv.prodComm
    (D.image planeSwapEquiv E (by simp [E])).pathProduct
        ((D.imagePath planeSwapEquiv E (by simp [E])).mapPath p) = D.pathProduct p := by simp
end Swap

end DirectedDiagram
end TauCeti
