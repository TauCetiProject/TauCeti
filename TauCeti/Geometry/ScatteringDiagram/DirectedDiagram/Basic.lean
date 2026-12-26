/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Consistency
public import TauCeti.Geometry.ScatteringDiagram.Path.Completed

/-!
# Directed scattering diagrams

A directed diagram is an indexed family of affine walls with only finitely many
nonidentity projected labels at each order. Admissibility at order `k` tests just those
active walls. The path product multiplies simultaneous coplanar crossing factors
without ordering them, using commutation in the wall groups. For successive crossings
the earlier factors are on the right, so the products act on the left.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
The label mask comes from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Uniqueness.lean`
at the same commit (original copyright 2026 Mei contributors). The disjoint union
`DirectedDiagram.sum` follows the append construction of
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/Append.lean` at the same commit.
-/

public section

noncomputable section

open CategoryTheory Opposite Set TauCeti.CompletedGroup

namespace TauCeti

variable {Γ Λ R V L : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} (h : Toric.IsIntegralLattice i) (H : DirectedWallSpaces ρ ℒ)

/-- A directed wall family with finite activity at each cutoff. The indices distinguish
walls even when their supports and labels coincide. -/
@[ext]
structure DirectedDiagram (ι : Type*) where
  /-- The indexed family of walls. -/
  wall : ι → DirectedWall (d := d) h H
  /-- Only finitely many labels project to nonidentity elements at each cutoff. -/
  finite_active : HasFiniteSupport (fun j => (wall j).label)

namespace DirectedDiagram

variable {h H} {ι : Type*}

private def projectedLabel (F : ι → DirectedWall (d := d) h H) (k : ℕ) (j : ι) :
    BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k) :=
  projection k (F j).label

/-- Project the labels of a directed wall family to order `k`, using the identity outside
the selected indices. -/
def subsetLabel (F : ι → DirectedWall (d := d) h H) (s : Set ι) (k : ℕ) :
    ι → BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k) :=
  s.mulIndicator (projectedLabel F k)

/-- A selected wall contributes its projected label. -/
theorem subsetLabel_of_mem (F : ι → DirectedWall (d := d) h H) {s : Set ι} (k : ℕ) {j : ι}
    (hj : j ∈ s) : subsetLabel F s k j = projection k (F j).label :=
  mulIndicator_of_mem hj (projectedLabel F k)

/-- An omitted wall contributes the identity label. -/
theorem subsetLabel_of_notMem (F : ι → DirectedWall (d := d) h H) {s : Set ι} (k : ℕ) {j : ι}
    (hj : j ∉ s) : subsetLabel F s k j = 1 :=
  mulIndicator_of_notMem hj (projectedLabel F k)

/-- Truncating a masked label gives the label of the same mask at the lower order. -/
@[simp]
theorem truncationMap_subsetLabel (F : ι → DirectedWall (d := d) h H) (s : Set ι)
    {k l : ℕ} (hkl : k ≤ l) (j : ι) :
    BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hkl (subsetLabel F s l j) =
      subsetLabel F s k j := by
  rw [subsetLabel, map_mulIndicator, subsetLabel]
  congr 1
  funext a
  simpa only [Function.comp_apply, projectedLabel] using
    BCHGroup.truncationMap_projection d (fun n => (ℒ n).restrictScalars ℚ) hkl (F a).label

/-- Masking a projected label family preserves commutation on equal affine spans. -/
theorem commute_subsetLabel (F : ι → DirectedWall (d := d) h H) (s : Set ι) (k : ℕ)
    (j j' : ι) (he : affineSpan ℝ (F j).support = affineSpan ℝ (F j').support) :
    Commute (subsetLabel F s k j) (subsetLabel F s k j') := by
  by_cases hj : j ∈ s
  · by_cases hj' : j' ∈ s
    · simp only [subsetLabel_of_mem _ _ hj, subsetLabel_of_mem _ _ hj']
      exact ((F j).commute_label_of_direction_eq (F j') (congrArg AffineSubspace.direction he)).map
        (projection k)
    · rw [subsetLabel_of_notMem _ _ hj']
      exact Commute.one_right _
  · rw [subsetLabel_of_notMem _ _ hj]
    exact Commute.one_left _

variable (D : DirectedDiagram (d := d) h H ι)

/-- Any finite indexed family of directed walls defines a directed diagram. -/
def ofFinite [Finite ι] (wall : ι → DirectedWall (d := d) h H) :
    DirectedDiagram (d := d) h H ι where
  wall := wall
  finite_active _ := Set.toFinite _

/-- The finite diagram uses the given indexed family. -/
@[simp]
theorem ofFinite_wall [Finite ι] (wall : ι → DirectedWall (d := d) h H) (j : ι) :
    (ofFinite wall).wall j = wall j := (rfl)

/-- Reindex a directed diagram along an equivalence of wall indices. -/
def reindex {κ : Type*} (e : κ ≃ ι) :
    DirectedDiagram (d := d) h H κ where
  wall j := D.wall (e j)
  finite_active k := (D.finite_active k).preimage e.injective.injOn

/-- The new index selects its wall through the index equivalence. -/
@[simp]
theorem reindex_wall {κ : Type*} (e : κ ≃ ι) (j : κ) :
    (D.reindex e).wall j = D.wall (e j) := (rfl)

/-- Reindexing along the identity preserves the diagram. -/
@[simp]
theorem reindex_refl :
    D.reindex (Equiv.refl ι) = D := by
  apply DirectedDiagram.ext
  funext j
  simp

/-- Two reindexings are the reindexing along the composite equivalence. -/
@[simp]
theorem reindex_reindex {κ μ : Type*}
    (e : κ ≃ ι) (f : μ ≃ κ) : (D.reindex e).reindex f = D.reindex (f.trans e) := by
  apply DirectedDiagram.ext
  funext j
  simp

/-- The disjoint union of two directed diagrams. -/
def sum {κ : Type*} (D : DirectedDiagram (d := d) h H ι)
    (E : DirectedDiagram (d := d) h H κ) : DirectedDiagram (d := d) h H (ι ⊕ κ) where
  wall := Sum.elim D.wall E.wall
  finite_active k := finite_preimage_inl_and_inr.mp ⟨D.finite_active k, E.finite_active k⟩

/-- Left indices of the disjoint union keep the first diagram's walls. -/
@[simp]
theorem sum_wall_inl {κ : Type*} (D : DirectedDiagram (d := d) h H ι)
    (E : DirectedDiagram (d := d) h H κ) (j : ι) :
    (D.sum E).wall (Sum.inl j) = D.wall j := (rfl)

/-- Right indices of the disjoint union keep the second diagram's walls. -/
@[simp]
theorem sum_wall_inr {κ : Type*} (D : DirectedDiagram (d := d) h H ι)
    (E : DirectedDiagram (d := d) h H κ) (j : κ) :
    (D.sum E).wall (Sum.inr j) = E.wall j := (rfl)

/-- The common wall data used for finite-order transport. -/
def toCompletedWallFamily :
    CompletedWallFamily (d.bchTower (fun n => (ℒ n).restrictScalars ℚ)) ι V where
  support j := (D.wall j).support
  normal j := h.realCharacter (D.wall j).normal
  label j := (D.wall j).label
  finite_active := D.finite_active

/-- The family preserves the wall supports. -/
@[simp] theorem toCompletedWallFamily_support (j : ι) :
    D.toCompletedWallFamily.support j = (D.wall j).support := (rfl)

/-- The family uses the given coorienting normals. -/
@[simp] theorem toCompletedWallFamily_normal (j : ι) :
    D.toCompletedWallFamily.normal j = h.realCharacter (D.wall j).normal := (rfl)

/-- The family preserves the completed labels. -/
@[simp] theorem toCompletedWallFamily_label (j : ι) :
    D.toCompletedWallFamily.label j = (D.wall j).label := (rfl)

/-- The indices whose labels are nonidentity at order `k`. -/
def active (k : ℕ) : Set ι :=
  D.toCompletedWallFamily.active k

/-- A wall is active exactly when its projected label is nonidentity. -/
@[simp]
theorem mem_active (k : ℕ) (j : ι) :
    j ∈ D.active k ↔ projection k (D.wall j).label ≠ 1 :=
  D.toCompletedWallFamily.mem_active k j

/-- An embedding that preserves projected labels preserves and reflects activity. -/
theorem mem_active_iff_of_projection_eq {κ : Type*}
    (E : DirectedDiagram (d := d) h H κ) (k : ℕ) {e : ι → κ} {j : ι}
    (he : projection k (E.wall (e j)).label = projection k (D.wall j).label) :
    e j ∈ E.active k ↔ j ∈ D.active k := by
  simp only [mem_active, he]

/-- Restrict an index embedding that preserves the projected labels to the active indices. -/
def activeEmbedding {κ : Type*} (E : DirectedDiagram (d := d) h H κ) (k : ℕ) (e : ι ↪ κ)
    (he : ∀ j, projection k (E.wall (e j)).label = projection k (D.wall j).label) :
    D.active k ↪ E.active k :=
  e.subtypeMap fun j hj => (D.mem_active_iff_of_projection_eq E k (he j)).mpr hj

/-- The active embedding has the same underlying index map. -/
@[simp]
theorem activeEmbedding_apply_val {κ : Type*}
    (E : DirectedDiagram (d := d) h H κ) (k : ℕ) (e : ι ↪ κ)
    (he : ∀ j, projection k (E.wall (e j)).label = projection k (D.wall j).label)
    (j : D.active k) : (D.activeEmbedding E k e he j).val = e j.val := (rfl)

/-- An active index is in the restricted embedding's range exactly when its underlying index
is in the original range. -/
theorem mem_range_activeEmbedding {κ : Type*}
    (E : DirectedDiagram (d := d) h H κ) (k : ℕ) (e : ι ↪ κ)
    (he : ∀ j, projection k (E.wall (e j)).label = projection k (D.wall j).label)
    (j : E.active k) :
    j ∈ Set.range (D.activeEmbedding E k e he) ↔ j.val ∈ Set.range e := by
  have hactive : D.active k = e ⁻¹' E.active k :=
    Set.ext fun a => (D.mem_active_iff_of_projection_eq E k (he a)).symm
  have hemb : (E.active k).restrictPreimage e ∘ Set.equivOfEq hactive =
      D.activeEmbedding E k e he := by
    funext a
    -- Both maps apply `e` to the underlying index.
    exact Subtype.ext rfl
  rw [← hemb, EquivLike.range_comp, Set.range_restrictPreimage, Set.mem_preimage]

/-- The active index type is finite at each cutoff. -/
instance finiteActive (k : ℕ) : Finite (D.active k) :=
  D.toCompletedWallFamily.finiteActive k

/-- Lowering the cutoff can only remove active walls. -/
theorem active_mono : Monotone D.active := D.toCompletedWallFamily.active_mono

/-- The active walls' supports at order `k`, retaining their original indices. -/
abbrev levelSupport (k : ℕ) (j : D.active k) : Set V := (D.wall j).support

/-- The affine span of each active support is a proper subspace. -/
theorem affineSpan_levelSupport_ne_top (k : ℕ) (j : D.active k) :
    affineSpan ℝ (D.levelSupport k j) ≠ ⊤ :=
  (affineSpan ℝ (D.levelSupport k j)).ne_top_of_finrank_direction_add_one_eq
    (D.wall j).finrank_direction_add_one

/-- The real conormal of an active wall at a given cutoff. -/
abbrev levelNormal (k : ℕ) (j : D.active k) : V →ₗ[ℝ] ℝ :=
  h.realCharacter (D.wall j).normal

/-- At each cutoff, equal affine spans force the projected labels to commute. -/
theorem commute_projection_of_affineSpan_eq (k : ℕ) (a b : D.active k)
    (hab : affineSpan ℝ (D.levelSupport k a) = affineSpan ℝ (D.levelSupport k b)) :
    Commute (projection k (D.wall a).label) (projection k (D.wall b).label) :=
  ((D.wall a).commute_label_of_direction_eq (D.wall b)
    (congrArg AffineSubspace.direction hab)).map (projection k)

/-- Any two points off the active supports admit an order-`k` polygonal path. -/
theorem exists_levelPath (k : ℕ) (x y : WallComplement (D.levelSupport k)) :
    Nonempty (AdmissiblePLPath x y) := by
  let := h.finiteDimensional
  exact AdmissiblePLPath.nonempty
    (fun j : D.active k => (D.wall j).isConvexPolyhedron)
    (fun j => (D.wall j).finrank_direction_add_one) x y

/-- The order-`k` ordered product of signed active labels crossed by an admissible path. -/
def levelPathProduct (k : ℕ) {x y : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) :
    (d.bchTower (fun n => (ℒ n).restrictScalars ℚ)).obj (op k) :=
  D.toCompletedWallFamily.levelPathProduct D.commute_projection_of_affineSpan_eq k p

/-- Finite-order transport is the wall-family product on the active supports. -/
theorem levelPathProduct_def (k : ℕ) {x y : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) :
    D.levelPathProduct k p =
      p.wallPathProduct (fun j : D.active k => h.realCharacter (D.wall j).normal)
        (fun j => projection k (D.wall j).label) (D.commute_projection_of_affineSpan_eq k) :=
  D.toCompletedWallFamily.levelPathProduct_eq_wallPathProduct
    D.commute_projection_of_affineSpan_eq k p

/-- The constant path has identity transport. -/
@[simp]
theorem levelPathProduct_nil (k : ℕ) (x : WallComplement (D.levelSupport k)) :
    D.levelPathProduct k (Quiver.Path.nil : AdmissiblePLPath x x) = 1 :=
  D.toCompletedWallFamily.levelPathProduct_nil D.commute_projection_of_affineSpan_eq k x

/-- The later path's product is the left factor of the concatenated product. -/
@[simp]
theorem levelPathProduct_comp (k : ℕ) {x y z : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    D.levelPathProduct k (p.comp q) = D.levelPathProduct k q * D.levelPathProduct k p :=
  D.toCompletedWallFamily.levelPathProduct_comp D.commute_projection_of_affineSpan_eq k p q

/-- Reversing an admissible path inverts its transport. -/
@[simp]
theorem levelPathProduct_reverse (k : ℕ) {x y : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) :
    D.levelPathProduct k p.reverse = (D.levelPathProduct k p)⁻¹ :=
  D.toCompletedWallFamily.levelPathProduct_reverse D.commute_projection_of_affineSpan_eq
    (fun j => (D.wall j).direction_support.symm.le) k p

/-- Lowering the cutoff restricts a path to the surviving walls and projects its transport. -/
theorem truncationMap_levelPathProduct {k l : ℕ} (hkl : k ≤ l)
    {x y : WallComplement (D.levelSupport l)} (p : AdmissiblePLPath x y) :
    ((d.bchTower (fun n => (ℒ n).restrictScalars ℚ)).map (homOfLE hkl).op).hom
        (D.levelPathProduct l p) =
      D.levelPathProduct k
        ((WallComplement.restrictPrefunctor (D.levelSupport l)
          (Set.inclusion (D.active_mono hkl))).mapPath p) :=
  D.toCompletedWallFamily.map_levelPathProduct D.commute_projection_of_affineSpan_eq hkl p

/-- A directed diagram is consistent at order `k` if transport depends only on the endpoints. -/
def IsLevelConsistent (k : ℕ) : Prop :=
  ∀ ⦃x y : WallComplement (D.levelSupport k)⦄ (p q : AdmissiblePLPath x y),
    D.levelPathProduct k p = D.levelPathProduct k q

/-- At a given cutoff, consistency equates the products of any two paths with common endpoints. -/
theorem isLevelConsistent_iff (k : ℕ) :
    D.IsLevelConsistent k ↔
      ∀ ⦃x y : WallComplement (D.levelSupport k)⦄ (p q : AdmissiblePLPath x y),
        D.levelPathProduct k p = D.levelPathProduct k q := (Iff.rfl)

/-- Consistency at a cutoff makes the transport independent of the chosen admissible path. -/
theorem IsLevelConsistent.levelPathProduct_eq {D : DirectedDiagram (d := d) h H ι} {k : ℕ}
    (hD : D.IsLevelConsistent k) {x y : WallComplement (D.levelSupport k)}
    (p q : AdmissiblePLPath x y) : D.levelPathProduct k p = D.levelPathProduct k q :=
  (D.isLevelConsistent_iff k).mp hD p q

/-- For a consistent diagram at a cutoff, paths with equal endpoints have the same product,
even if the endpoint equalities are propositional. -/
theorem IsLevelConsistent.levelPathProduct_eq_of_endpoints_eq
    {D : DirectedDiagram (d := d) h H ι} {k : ℕ} (hD : D.IsLevelConsistent k)
    {x y x' y' : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y') (hx : x = x') (hy : y = y') :
    D.levelPathProduct k p = D.levelPathProduct k q := by
  subst x' y'
  exact hD.levelPathProduct_eq p q

/-- Order-`k` consistency is equivalent to identity transport on every admissible loop. -/
theorem isLevelConsistent_iff_levelPathProduct_eq_one (k : ℕ) :
    D.IsLevelConsistent k ↔
      ∀ (x : WallComplement (D.levelSupport k)) (p : AdmissiblePLPath x x),
        D.levelPathProduct k p = 1 := by
  simpa only [IsLevelConsistent, levelPathProduct_def, ← WallComplement.isConsistent_iff] using
    (WallComplement.isConsistent_iff_wallPathProduct_eq_one
      (ν := fun j : D.active k => h.realCharacter (D.wall j).normal)
      (hcomm := D.commute_projection_of_affineSpan_eq k))

/-- Every directed diagram is consistent at order zero, where the truncated group is trivial
because every degree is positive. -/
@[simp]
theorem isLevelConsistent_zero : D.IsLevelConsistent 0 := fun _ _ _ _ =>
  -- The tower object at order zero is the BCH group of the trivial truncation
  -- (`PositiveDegrees.bchTower_obj`), so its logarithm is injective into a subsingleton.
  (BCHGroup.log (L := d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) 0)).injective
    (Subsingleton.elim _ _)

/-- A directed diagram is consistent if it is consistent at every order. -/
def IsConsistent : Prop := ∀ k, D.IsLevelConsistent k

/-- A directed diagram is consistent exactly when each finite-order transport is consistent. -/
theorem isConsistent_iff : D.IsConsistent ↔ ∀ k, D.IsLevelConsistent k := (Iff.rfl)

/-- Consistency of a directed diagram can be checked on the loops at each cutoff. -/
theorem isConsistent_iff_levelPathProduct_eq_one :
    D.IsConsistent ↔ ∀ k (x : WallComplement (D.levelSupport k)) (p : AdmissiblePLPath x x),
      D.levelPathProduct k p = 1 := by
  simp only [IsConsistent, isLevelConsistent_iff_levelPathProduct_eq_one]

/-- Two diagrams have equivalent transport at order `k` if their products agree for any
admissible paths with the same ambient endpoints. -/
def LevelTransportEquiv {κ : Type*} (E : DirectedDiagram (d := d) h H κ) (k : ℕ) : Prop :=
  ∀ ⦃x y : WallComplement (D.levelSupport k)⦄ ⦃x' y' : WallComplement (E.levelSupport k)⦄
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
    x.val = x'.val → y.val = y'.val → D.levelPathProduct k p = E.levelPathProduct k q

/-- Two diagrams have equivalent transport if their transport is equivalent at every cutoff. -/
def TransportEquiv {κ : Type*} (E : DirectedDiagram (d := d) h H κ) : Prop :=
  ∀ k, D.LevelTransportEquiv E k

/-- At a fixed cutoff, transport equivalence is agreement on paths with equal ambient endpoints. -/
theorem levelTransportEquiv_iff {κ : Type*} (E : DirectedDiagram (d := d) h H κ) (k : ℕ) :
    D.LevelTransportEquiv E k ↔
      ∀ ⦃x y : WallComplement (D.levelSupport k)⦄ ⦃x' y' : WallComplement (E.levelSupport k)⦄
        (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
        x.val = x'.val → y.val = y'.val → D.levelPathProduct k p = E.levelPathProduct k q :=
  (Iff.rfl)

/-- Transport equivalence is equivalent to transport equivalence at every cutoff. -/
theorem transportEquiv_iff {κ : Type*} (E : DirectedDiagram (d := d) h H κ) :
    D.TransportEquiv E ↔ ∀ k, D.LevelTransportEquiv E k := (Iff.rfl)

/-- Order-`k` transport equivalence is symmetric. -/
theorem LevelTransportEquiv.symm {κ : Type*} {k : ℕ}
    {D : DirectedDiagram (d := d) h H ι} {E : DirectedDiagram (d := d) h H κ}
    (he : D.LevelTransportEquiv E k) : E.LevelTransportEquiv D k := by
  intro x y x' y' p q hx hy
  exact (he q p hx.symm hy.symm).symm

/-- Transport equivalence is symmetric. -/
theorem TransportEquiv.symm {κ : Type*}
    {D : DirectedDiagram (d := d) h H ι} {E : DirectedDiagram (d := d) h H κ}
    (he : D.TransportEquiv E) : E.TransportEquiv D :=
  fun k => (he k).symm

private theorem exists_levelPathProduct_eq_one_of_ball (k : ℕ) {a : V} {r : ℝ}
    (hoff : ∀ z ∈ Metric.ball a r, ∀ j, z ∉ D.levelSupport k j)
    {x y : WallComplement (D.levelSupport k)}
    (hx : x.val ∈ Metric.ball a r) (hy : y.val ∈ Metric.ball a r) :
    ∃ p : AdmissiblePLPath x y, D.levelPathProduct k p = 1 := by
  simp only [levelPathProduct_def]
  exact AdmissiblePLPath.exists_wallPathProduct_eq_one_of_segment_subset (W := D.levelSupport k)
    (fun j => (D.wall j).isConvexPolyhedron) (fun j => (D.wall j).finrank_direction_add_one)
    Metric.isOpen_ball (fun z hz j _ => hoff z hz j) ((convex_ball a r).segment_subset hx hy)

/-- Equal diagrams give equal finite transport on paths with the same vertex values. -/
theorem levelPathProduct_eq_of_map_vertices_eq {A B : DirectedDiagram (d := d) h H ι}
    (hAB : A = B) {k : ℕ}
    {u v : WallComplement (A.levelSupport k)} {u' v' : WallComplement (B.levelSupport k)}
    (q : AdmissiblePLPath u v) (r : AdmissiblePLPath u' v')
    (hqr : q.vertices.map WallComplement.val = r.vertices.map WallComplement.val) :
    A.levelPathProduct k q = B.levelPathProduct k r := by
  subst hAB; rw [levelPathProduct_def, levelPathProduct_def]
  exact Quiver.Path.wallPathProduct_eq_of_map_vertices_eq _ _ _ q r hqr

/-- Two coincident endpoints can be moved off any finite family of proper affine spans
while preserving both finite-order transports. -/
theorem exists_levelTransportShift {κ μ : Type*} [Finite κ]
    (W : κ → Set V) (hne : ∀ j, affineSpan ℝ (W j) ≠ ⊤)
    (F : DirectedDiagram (d := d) h H μ)
    (k : ℕ) (x : WallComplement (D.levelSupport k)) (x' : WallComplement (F.levelSupport k))
    (hx : x.val = x'.val) :
    ∃ (z : WallComplement W) (u : WallComplement (D.levelSupport k))
      (v : WallComplement (F.levelSupport k))
      (p : AdmissiblePLPath x u) (q : AdmissiblePLPath x' v),
      u.val = z.val ∧ z.val = v.val ∧ D.levelPathProduct k p = 1 ∧ F.levelPathProduct k q = 1 := by
  let U := (⋂ j, (D.levelSupport k j)ᶜ) ∩ ⋂ j, (F.levelSupport k j)ᶜ
  have hU : IsOpen U := (isOpen_iInter_of_finite fun j : D.active k =>
    (D.wall j).isConvexPolyhedron.isClosed.isOpen_compl).inter
      (isOpen_iInter_of_finite fun j : F.active k =>
        (F.wall j).isConvexPolyhedron.isClosed.isOpen_compl)
  have hxU : x.val ∈ U := ⟨mem_iInter.mpr x.notMem, hx ▸ mem_iInter.mpr x'.notMem⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x.val hxU
  let := h.finiteDimensional
  obtain ⟨z, hz, hzE⟩ := AffineSubspace.exists_dist_lt_genericLocus
    (fun j => affineSpan ℝ (W j)) hne x.val hr
  have hD (a : V) (ha : a ∈ Metric.ball x.val r) (j : D.active k) :
      a ∉ D.levelSupport k j := mem_iInter.mp (hball ha).1 j
  have hF (a : V) (ha : a ∈ Metric.ball x.val r) (j : F.active k) :
      a ∉ F.levelSupport k j := mem_iInter.mp (hball ha).2 j
  let u : WallComplement (D.levelSupport k) := ⟨z, hD z hz⟩
  let v : WallComplement (F.levelSupport k) := ⟨z, hF z hz⟩
  obtain ⟨p, hp⟩ := D.exists_levelPathProduct_eq_one_of_ball k hD (y := u)
    (Metric.mem_ball_self hr) hz
  have hx' : x'.val ∈ Metric.ball x.val r := hx ▸ (Metric.mem_ball_self hr : x.val ∈ _)
  obtain ⟨q, hq⟩ := F.exists_levelPathProduct_eq_one_of_ball k hF (y := v) hx' hz
  exact ⟨⟨z, fun j hzj => hzE j (subset_affineSpan ℝ _ hzj)⟩, u, v, p, q, rfl, rfl, hp, hq⟩

/-- Order-`k` transport equivalence is transitive, including at common endpoints of the
outer diagrams that lie on an active wall of the middle diagram. -/
theorem LevelTransportEquiv.trans {κ μ : Type*} {k : ℕ}
    {D : DirectedDiagram (d := d) h H ι} {E : DirectedDiagram (d := d) h H κ}
    {F : DirectedDiagram (d := d) h H μ}
    (hDE : D.LevelTransportEquiv E k) (hEF : E.LevelTransportEquiv F k) :
    D.LevelTransportEquiv F k := by
  apply (D.levelTransportEquiv_iff F k).mpr
  intro x y x' y' p q hx hy
  have hne := E.affineSpan_levelSupport_ne_top k
  obtain ⟨a, _, _, pa, qa, hDa, hFa, hpa, hqa⟩ :=
    D.exists_levelTransportShift (E.levelSupport k) hne F k x x' hx
  obtain ⟨b, _, _, pb, qb, hDb, hFb, hpb, hqb⟩ :=
    D.exists_levelTransportShift (E.levelSupport k) hne F k y y' hy
  obtain ⟨r⟩ := E.exists_levelPath k a b
  have hleft := (D.levelTransportEquiv_iff E k).mp hDE ((pa.reverse.comp p).comp pb) r hDa hDb
  have hright := (E.levelTransportEquiv_iff F k).mp hEF r ((qa.reverse.comp q).comp qb) hFa hFb
  simpa only [levelPathProduct_comp, levelPathProduct_reverse, hpa, hpb, hqa, hqb,
    inv_one, mul_one, one_mul] using hleft.trans hright

section MapPathComparison

variable {Γ' Λ' V' L' : Type*} [AddCommGroup Γ'] [DecidableEq Γ'] [AddCommGroup Λ']
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {ρ' : Γ' →+ Λ'} {ℳ : Γ' → Submodule R L'} {d' : PositiveDegrees Γ'}
  [GradedLieAlgebra ℳ] [IsPositiveGrading d' ℳ]
  {i' : Λ' →+ V'} {h' : Toric.IsIntegralLattice i'} {H' : DirectedWallSpaces ρ' ℳ}

/-- Two consistent targets have equal transport if simultaneous shifts of matched endpoints
into the images of two path maps preserve the products, and the mapped products agree. -/
theorem levelTransportEquiv_of_mapPath {D : DirectedDiagram (d := d) h H ι}
    {κ : Type*} {F : DirectedDiagram (d := d) h H κ} {a k : ℕ}
    {D' : DirectedDiagram (d := d') h' H' ι} {F' : DirectedDiagram (d := d') h' H' κ}
    (P : WallComplement (D.levelSupport a) ⥤q WallComplement (D'.levelSupport k))
    (Q : WallComplement (F.levelSupport a) ⥤q WallComplement (F'.levelSupport k))
    (hD : D'.IsLevelConsistent k) (hF : F'.IsLevelConsistent k)
    (shift : ∀ (x : WallComplement (D'.levelSupport k)) (x' : WallComplement (F'.levelSupport k)),
      x.val = x'.val → ∃ (u : WallComplement (D.levelSupport a))
        (v : WallComplement (F.levelSupport a)) (p : AdmissiblePLPath x (P.obj u))
        (q : AdmissiblePLPath x' (Q.obj v)), u.val = v.val ∧ D'.levelPathProduct k p = 1 ∧
          F'.levelPathProduct k q = 1)
    (agree : ∀ ⦃u v : WallComplement (D.levelSupport a)⦄
      ⦃u' v' : WallComplement (F.levelSupport a)⦄ (p : AdmissiblePLPath u v)
      (q : AdmissiblePLPath u' v'), u.val = u'.val → v.val = v'.val →
        D'.levelPathProduct k (P.mapPath p) = F'.levelPathProduct k (Q.mapPath q)) :
    D'.LevelTransportEquiv F' k := by
  refine (D'.levelTransportEquiv_iff F' k).mpr fun x y x' y' p q hx hy => ?_
  obtain ⟨ux, vx, px, qx, huvx, hpx, hqx⟩ := shift x x' hx
  obtain ⟨uy, vy, py, qy, huvy, hpy, hqy⟩ := shift y y' hy
  obtain ⟨rD⟩ := D.exists_levelPath a ux uy
  obtain ⟨rF⟩ := F.exists_levelPath a vx vy
  have h1 := hD.levelPathProduct_eq ((px.reverse.comp p).comp py) (P.mapPath rD)
  have h2 := hF.levelPathProduct_eq ((qx.reverse.comp q).comp qy) (Q.mapPath rF)
  simpa only [levelPathProduct_comp, levelPathProduct_reverse, hpx, hpy, hqx, hqy,
    inv_one, mul_one, one_mul] using h1.trans ((agree rD rF huvx huvy).trans h2.symm)

end MapPathComparison

/-- Transport equivalence is transitive at every cutoff. -/
theorem TransportEquiv.trans {κ μ : Type*}
    {D : DirectedDiagram (d := d) h H ι} {E : DirectedDiagram (d := d) h H κ}
    {F : DirectedDiagram (d := d) h H μ}
    (hDE : D.TransportEquiv E) (hEF : E.TransportEquiv F) : D.TransportEquiv F :=
  (D.transportEquiv_iff F).mpr fun k =>
    ((D.transportEquiv_iff E).mp hDE k).trans ((E.transportEquiv_iff F).mp hEF k)

/-- A diagram is equivalent to itself at order `k` exactly when it is consistent at that order. -/
@[simp]
theorem levelTransportEquiv_self_iff (k : ℕ) : D.LevelTransportEquiv D k ↔ D.IsLevelConsistent k :=
  ⟨fun he ⦃_ _⦄ p q => he p q rfl rfl,
    fun hc ⦃_ _ _ _⦄ p q hx hy => hc.levelPathProduct_eq_of_endpoints_eq p q
      (WallComplement.ext hx) (WallComplement.ext hy)⟩

/-- A diagram is equivalent to itself exactly when it is consistent. -/
@[simp]
theorem transportEquiv_self_iff : D.TransportEquiv D ↔ D.IsConsistent := by
  simp only [TransportEquiv, IsConsistent, levelTransportEquiv_self_iff]

end DirectedDiagram
end TauCeti
