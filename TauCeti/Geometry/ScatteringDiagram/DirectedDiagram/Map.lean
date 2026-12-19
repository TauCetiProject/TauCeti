/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Assembly
public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.Map
-- A polygonal path is indexed by the supports. The wall fields compute here so that
-- restriction along the surviving indices has exactly the mapped support family.
import all TauCeti.Geometry.ScatteringDiagram.DirectedWall.Map
import TauCeti.Analysis.Normed.Affine.Generic
import TauCeti.Geometry.ScatteringDiagram.Path.Restriction.Consistency

/-!
# Changing the coefficients of directed scattering diagrams

A fixed-degree map of the homogeneous wall spaces acts on each indexed wall. At each order,
the mapped diagram keeps just the walls with nonidentity projected labels when computing
transport. Its transport along a path for the original diagram is the image of the original
transport. This gives functoriality and preservation of consistency, transport equivalence and
outgoing completions.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Map/Basic.lean` and
`DirectedDiagram/Map/Equivalence.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commits
`b8e87a259d4a511370e5f8365cc9bc604614d979` and `89e818a8131530bb5a695081c1a5b01653ff6fea`
(Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

open CategoryTheory Opposite Set TauCeti.CompletedGroup

namespace TauCeti.DirectedDiagram

variable {Γ Λ R V ι κ L L' L'' : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {d : PositiveDegrees Γ} {i : Λ →+ V} {h : Toric.IsIntegralLattice i}
  {ℒ : Γ → Submodule R L} {ℳ : Γ → Submodule R L'} {ℋ : Γ → Submodule R L''}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ] [GradedLieAlgebra ℋ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading d ℳ] [IsPositiveGrading d ℋ]
  {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ ℳ} {H'' : DirectedWallSpaces ρ ℋ}
  (D : DirectedDiagram (d := d) h H ι)
  (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
  (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m)

/-- Apply a fixed-degree coefficient map to the label of each indexed wall of the diagram. -/
def map : DirectedDiagram (d := d) h H' ι where
  wall j := (D.wall j).map f hf
  finite_active := by
    simpa only [DirectedWall.map_label] using
      (f.restrictScalars ℚ).hasFiniteSupport_completedMap D.finite_active

/-- The mapped diagram carries the mapped wall at each original index. -/
@[simp]
theorem map_wall (j : ι) : (D.map f hf).wall j = (D.wall j).map f hf := (rfl)

/-- The identity on coefficients fixes every indexed diagram. -/
@[simp]
theorem map_id : D.map (GradedLieHom.id ℒ) (fun _ _ _ hx => by simpa using hx) = D := by
  apply DirectedDiagram.ext
  funext j
  simp

/-- Successive coefficient maps of diagrams agree with any fixed-degree map acting as their
composite. -/
theorem map_map (g : GradedLieHom (PositiveDegreeMap.id d) ℳ ℋ)
    (hg : ∀ n m, ∀ x ∈ H'.wall n m, g x ∈ H''.wall n m)
    (k : GradedLieHom (PositiveDegreeMap.id d) ℒ ℋ) (hk : ∀ x, k x = g (f x)) :
    (D.map f hf).map g hg = D.map k
      (fun n m x hx => hk x ▸ hg n m (f x) (hf n m x hx)) := by
  apply DirectedDiagram.ext
  funext j
  simpa only [map_wall] using (D.wall j).map_map f hf g hg k hk

/-- The order-`k` image of a label is obtained by mapping the order-`k` source label. -/
theorem projection_map_wall (k : ℕ) (j : ι) :
    projection k ((D.map f hf).wall j).label =
      BCHGroup.map ((f.restrictScalars ℚ).truncatedMap k (PositiveDegreeMap.id_modulus k).le)
        (projection k (D.wall j).label) := by
  rw [map_wall, DirectedWall.map_label, GradedLieHom.projection_completedMap_of_le
    _ (PositiveDegreeMap.id_modulus k).le, LieHom.restrictScalars_self]

/-- Changing coefficients can only remove active walls at each cutoff. -/
theorem active_map_subset (k : ℕ) : (D.map f hf).active k ⊆ D.active k := by
  intro j hj
  have hne := ((D.map f hf).mem_active k j).mp hj
  rw [projection_map_wall] at hne
  exact (D.mem_active k j).mpr fun he => hne (he ▸ map_one _)

/-- A path for the original diagram gives a path for the mapped diagram by forgetting the
walls whose projected label becomes the identity. -/
def mapLevelPath (k : ℕ) :
    WallComplement (D.levelSupport k) ⥤q WallComplement ((D.map f hf).levelSupport k) :=
  WallComplement.restrictPrefunctor (D.levelSupport k)
    (Set.inclusion (D.active_map_subset f hf k))

/-- The path map leaves each vertex at the same point in the ambient space. -/
@[simp]
theorem mapLevelPath_obj_val (k : ℕ) (x : WallComplement (D.levelSupport k)) :
    ((D.mapLevelPath f hf k).obj x).val = x.val := (rfl)

private def levelBCHMap (k : ℕ) :
    (d.bchTower (fun n => (ℒ n).restrictScalars ℚ)).obj (op k) →*
      (d.bchTower (fun n => (ℳ n).restrictScalars ℚ)).obj (op k) := by
  -- The order-`k` tower objects are the BCH groups of the truncations by definition
  -- (`PositiveDegrees.bchTower_obj`).
  exact (BCHGroup.map ((f.restrictScalars ℚ).truncatedMap k (PositiveDegreeMap.id_modulus k).le) :
    BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k) →*
      BCHGroup (d.truncatedLie (fun n => (ℳ n).restrictScalars ℚ) k))

private theorem eq_one_of_notMem_range_activeInclusion (k : ℕ) (j : D.active k)
    (hj : j ∉ range (Set.inclusion (D.active_map_subset f hf k))) :
    BCHGroup.map ((f.restrictScalars ℚ).truncatedMap k (PositiveDegreeMap.id_modulus k).le)
      (projection k (D.wall j).label) = 1 := by
  by_contra hn
  refine hj ⟨⟨j.val, ((D.map f hf).mem_active k j.val).mpr ?_⟩, Subtype.ext rfl⟩
  rw [projection_map_wall]
  exact hn

/-- Transport along an original path maps to transport along the resulting restricted path. -/
theorem map_levelPathProduct (k : ℕ) {x y : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) :
    BCHGroup.map ((f.restrictScalars ℚ).truncatedMap k (PositiveDegreeMap.id_modulus k).le)
      (D.levelPathProduct k p) =
      (D.map f hf).levelPathProduct k ((D.mapLevelPath f hf k).mapPath p) := by
  let F := levelBCHMap f k
  let ν (j : D.active k) := h.realCharacter (D.wall j).normal
  let c (j : D.active k) := projection k (D.wall j).label
  let e := Set.inclusion (D.active_map_subset f hf k)
  have hc := D.commute_projection_of_affineSpan_eq k
  rw [levelPathProduct_def, levelPathProduct_def]
  refine (Quiver.Path.map_wallPathProduct ν c hc F p).trans ?_
  symm
  refine p.wallPathProduct_restrict_congr (f := e) (Set.inclusion_injective _)
    (funext fun j => ?_) (funext fun j => D.projection_map_wall f hf k j.val)
    (D.eq_one_of_notMem_range_activeInclusion f hf k)
  simp [ν, e]

variable {D} in
/-- Consistency at a cutoff is preserved even if some active labels become trivial. -/
theorem IsLevelConsistent.map {k : ℕ} (hD : D.IsLevelConsistent k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).IsLevelConsistent k := by
  let := h.finiteDimensional
  let F := levelBCHMap f k
  let ν (j : D.active k) := h.realCharacter (D.wall j).normal
  let c (j : D.active k) := projection k (D.wall j).label
  have hc : WallComplement.IsConsistent ν c (D.commute_projection_of_affineSpan_eq k) := by
    rw [WallComplement.isConsistent_iff]
    intro x y p q
    simpa only [levelPathProduct_def] using hD.levelPathProduct_eq p q
  let e := Set.inclusion (D.active_map_subset f hf k)
  have hr := (hc.map F).restrict e (Set.inclusion_injective _)
    (D.eq_one_of_notMem_range_activeInclusion f hf k)
    (fun j => (D.wall j).isConvexPolyhedron) (fun j => (D.wall j).finrank_direction_add_one)
    (fun j => (D.wall (e j)).direction_support.ge)
  have hν : (fun j : (D.map f hf).active k => h.realCharacter ((D.map f hf).wall j).normal) =
      ν ∘ e := by
    funext j
    simp [ν, e]
  have hl : (fun j : (D.map f hf).active k => projection k ((D.map f hf).wall j).label) =
      (fun j => F (c j)) ∘ e :=
    funext fun j => D.projection_map_wall f hf k j.val
  refine ((D.map f hf).isLevelConsistent_iff k).mpr fun x y p q => ?_
  rw [levelPathProduct_def, levelPathProduct_def]
  exact (Quiver.Path.wallPathProduct_congr p hν hl).trans
    ((hr.wallPathProduct_eq p q).trans (Quiver.Path.wallPathProduct_congr q hν hl).symm)

variable {D} in
/-- A consistent indexed diagram remains consistent after changing coefficients. -/
theorem IsConsistent.map (hD : D.IsConsistent)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).IsConsistent :=
  (isConsistent_iff _).mpr fun k => ((isConsistent_iff _).mp hD k).map f hf

variable {D} in
/-- Changing coefficients sends an outgoing completion to one of the mapped initial diagram. -/
theorem IsOutgoingCompletion.map {E : DirectedDiagram (d := d) h H (ι ⊕ κ)}
    (hE : D.IsOutgoingCompletion E) (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).IsOutgoingCompletion (E.map f hf) where
  wall_inl j := by simp only [map_wall, hE.wall_inl]
  outgoing j := by simpa only [map_wall, DirectedWall.outgoing_map_iff] using hE.outgoing j
  consistent := hE.consistent.map f hf

private theorem exists_mapTransportShift {E : DirectedDiagram (d := d) h H κ} (k : ℕ)
    (x : WallComplement ((D.map f hf).levelSupport k))
    (x' : WallComplement ((E.map f hf).levelSupport k)) (hx : x.val = x'.val) :
    ∃ (zD : WallComplement (D.levelSupport k)) (zE : WallComplement (E.levelSupport k))
      (p : AdmissiblePLPath x ((D.mapLevelPath f hf k).obj zD))
      (q : AdmissiblePLPath x' ((E.mapLevelPath f hf k).obj zE)),
      zD.val = zE.val ∧ (D.map f hf).levelPathProduct k p = 1 ∧
        (E.map f hf).levelPathProduct k q = 1 := by
  let U := (⋂ j, ((D.map f hf).levelSupport k j)ᶜ) ∩ ⋂ j, ((E.map f hf).levelSupport k j)ᶜ
  have hU : IsOpen U :=
    (isOpen_iInter_of_finite fun j : (D.map f hf).active k =>
      ((D.map f hf).wall j).isConvexPolyhedron.isClosed.isOpen_compl).inter
      (isOpen_iInter_of_finite fun j : (E.map f hf).active k =>
        ((E.map f hf).wall j).isConvexPolyhedron.isClosed.isOpen_compl)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x.val
    ⟨mem_iInter.mpr x.notMem, hx ▸ mem_iInter.mpr x'.notMem⟩
  let := h.finiteDimensional
  obtain ⟨z, hz, hzA⟩ := AffineSubspace.exists_dist_lt_genericLocus
    (Sum.elim (fun j => affineSpan ℝ (D.levelSupport k j))
      (fun j => affineSpan ℝ (E.levelSupport k j)))
    (Sum.rec
      (fun j => (affineSpan ℝ (D.levelSupport k j)).ne_top_of_finrank_direction_add_one_eq
        (D.wall j).finrank_direction_add_one)
      (fun j => (affineSpan ℝ (E.levelSupport k j)).ne_top_of_finrank_direction_add_one_eq
        (E.wall j).finrank_direction_add_one)) x.val hr
  let zD : WallComplement (D.levelSupport k) :=
    ⟨z, fun j hzj => hzA (Sum.inl j) (subset_affineSpan ℝ _ hzj)⟩
  let zE : WallComplement (E.levelSupport k) :=
    ⟨z, fun j hzj => hzA (Sum.inr j) (subset_affineSpan ℝ _ hzj)⟩
  have hzm : z ∈ Metric.ball x.val r := Metric.mem_ball.mpr hz
  obtain ⟨p, hp⟩ : ∃ p : AdmissiblePLPath x ((D.mapLevelPath f hf k).obj zD),
      (D.map f hf).levelPathProduct k p = 1 := by
    simp only [levelPathProduct_def]
    exact AdmissiblePLPath.exists_wallPathProduct_eq_one_of_segment_subset
      (fun j : (D.map f hf).active k => ((D.map f hf).wall j).isConvexPolyhedron)
      (fun j : (D.map f hf).active k => ((D.map f hf).wall j).finrank_direction_add_one)
      Metric.isOpen_ball (fun a ha j _ => mem_iInter.mp (hball ha).1 j)
      ((convex_ball x.val r).segment_subset (Metric.mem_ball_self hr) hzm)
  obtain ⟨q, hq⟩ : ∃ q : AdmissiblePLPath x' ((E.mapLevelPath f hf k).obj zE),
      (E.map f hf).levelPathProduct k q = 1 := by
    simp only [levelPathProduct_def]
    exact AdmissiblePLPath.exists_wallPathProduct_eq_one_of_segment_subset
      (fun j : (E.map f hf).active k => ((E.map f hf).wall j).isConvexPolyhedron)
      (fun j : (E.map f hf).active k => ((E.map f hf).wall j).finrank_direction_add_one)
      Metric.isOpen_ball (fun a ha j _ => mem_iInter.mp (hball ha).2 j)
      ((convex_ball x.val r).segment_subset (hx ▸ (Metric.mem_ball_self hr : x.val ∈ _)) hzm)
  exact ⟨zD, zE, p, q, rfl, hp, hq⟩

variable {D} in
/-- Changing coefficients preserves finite-order transport equivalence, even when some labels
become trivial and open new admissible paths. -/
theorem LevelTransportEquiv.map {E : DirectedDiagram (d := d) h H κ} {k : ℕ}
    (hDE : D.LevelTransportEquiv E k) (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).LevelTransportEquiv (E.map f hf) k := by
  have hD := ((D.levelTransportEquiv_self_iff k).mp (hDE.trans hDE.symm)).map f hf
  have hE := ((E.levelTransportEquiv_self_iff k).mp (hDE.symm.trans hDE)).map f hf
  refine ((D.map f hf).levelTransportEquiv_iff (E.map f hf) k).mpr fun x y x' y' p q hx hy => ?_
  obtain ⟨aD, aE, pa, qa, ha, hpa, hqa⟩ := D.exists_mapTransportShift f hf k x x' hx
  obtain ⟨bD, bE, pb, qb, hb, hpb, hqb⟩ := D.exists_mapTransportShift f hf k y y' hy
  obtain ⟨rD⟩ := D.exists_levelPath k aD bD
  obtain ⟨rE⟩ := E.exists_levelPath k aE bE
  have hmap : (D.map f hf).levelPathProduct k ((D.mapLevelPath f hf k).mapPath rD) =
      (E.map f hf).levelPathProduct k ((E.mapLevelPath f hf k).mapPath rE) := by
    rw [← D.map_levelPathProduct f hf k rD, ← E.map_levelPathProduct f hf k rE,
      (D.levelTransportEquiv_iff E k).mp hDE rD rE ha hb]
  have hleft := hD.levelPathProduct_eq ((pa.reverse.comp p).comp pb)
    ((D.mapLevelPath f hf k).mapPath rD)
  have hright := hE.levelPathProduct_eq ((qa.reverse.comp q).comp qb)
    ((E.mapLevelPath f hf k).mapPath rE)
  simpa only [levelPathProduct_comp, levelPathProduct_reverse, hpa, hpb, hqa, hqb,
    inv_one, mul_one, one_mul] using hleft.trans (hmap.trans hright.symm)

variable {D} in
/-- Changing coefficients preserves transport equivalence at every cutoff. -/
theorem TransportEquiv.map {E : DirectedDiagram (d := d) h H κ} (hDE : D.TransportEquiv E)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).TransportEquiv (E.map f hf) :=
  ((D.map f hf).transportEquiv_iff (E.map f hf)).mpr fun k =>
    ((D.transportEquiv_iff E).mp hDE k).map f hf

end TauCeti.DirectedDiagram
