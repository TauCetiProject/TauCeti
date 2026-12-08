/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Consistency
public import TauCeti.Geometry.ScatteringDiagram.Path.Restriction

/-!
# Directed scattering diagrams

A directed diagram is an indexed family of affine walls with only finitely many
nonidentity projected labels at each order. Admissibility at order `k` tests just those
active walls. The path product multiplies simultaneous coplanar crossing factors
without ordering them, using commutation in the wall groups. For successive crossings
the earlier factors are on the right, so the products act on the left.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Basic.lean`,
`DirectedDiagram/Completion.lean`, and `DirectedDiagram/Consistency.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Copyright (c) 2026 Mei contributors. All rights reserved.
Codex authored the original development.
-/

public section

noncomputable section

open CategoryTheory Opposite Set TauCeti.CompletedGroup

namespace TauCeti

universe u

variable {Γ : Type} {Λ R V : Type*} {L : Type u}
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

variable {h H} {ι : Type*} (D : DirectedDiagram (d := d) h H ι)

/-- Any finite indexed family of directed walls defines a directed diagram. -/
def ofFinite [Finite ι] (wall : ι → DirectedWall (d := d) h H) :
    DirectedDiagram (d := d) h H ι where
  wall := wall
  finite_active _ := Set.toFinite _

/-- The finite diagram uses the given indexed family. -/
@[simp]
theorem ofFinite_wall [Finite ι] (wall : ι → DirectedWall (d := d) h H) (j : ι) :
    (ofFinite wall).wall j = wall j := (rfl)

/-- The indices whose labels are nonidentity at order `k`. -/
def active (k : ℕ) : Set ι :=
  Function.mulSupport (fun j => projection k (D.wall j).label)

/-- A wall is active exactly when its projected label is nonidentity. -/
@[simp]
theorem mem_active (k : ℕ) (j : ι) :
    j ∈ D.active k ↔ projection k (D.wall j).label ≠ 1 :=
  Iff.rfl

/-- The active index type is finite at each cutoff. -/
instance finiteActive (k : ℕ) : Finite (D.active k) :=
  Set.finite_coe_iff.mpr (D.finite_active k)

/-- Lowering the cutoff can only remove active walls. -/
theorem active_mono : Monotone D.active := by
  intro k l hkl
  let F := BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hkl
  have hproj : F ∘ (fun j => projection l (D.wall j).label) =
      fun j => projection k (D.wall j).label :=
    funext fun j =>
      BCHGroup.truncationMap_projection d (fun n => (ℒ n).restrictScalars ℚ) hkl (D.wall j).label
  change Function.mulSupport _ ⊆ Function.mulSupport _
  rw [← hproj]
  exact Function.mulSupport_comp_subset F.map_one _

/-- The active walls' supports at order `k`, retaining their original indices. -/
abbrev levelSupport (k : ℕ) (j : D.active k) : Set V := (D.wall j).support

/-- At each cutoff, equal affine spans force the projected labels to commute. -/
theorem commute_projection_of_affineSpan_eq (k : ℕ) (a b : D.active k)
    (hab : affineSpan ℝ (D.levelSupport k a) = affineSpan ℝ (D.levelSupport k b)) :
    Commute (projection k (D.wall a).label) (projection k (D.wall b).label) :=
  ((D.wall a).commute_label_of_direction_affineSpan_eq (D.wall b)
    (congrArg AffineSubspace.direction hab)).map (projection k)

/-- Any two points off the active supports admit an order-`k` polygonal path. -/
theorem exists_levelPath (k : ℕ) (x y : WallComplement (D.levelSupport k)) :
    Nonempty (AdmissiblePLPath x y) := by
  let := h.finiteDimensional
  obtain ⟨p, -⟩ := AdmissiblePLPath.exists_length_eq_two
    (fun j : D.active k => (D.wall j).isConvexPolyhedron)
    (fun j => (D.wall j).finrank_direction_affineSpan_add_one) x y
  exact ⟨p⟩

/-- The order-`k` ordered product of signed active labels crossed by an admissible path. -/
def levelPathProduct (k : ℕ) {x y : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) :
    (d.bchTower (fun n => (ℒ n).restrictScalars ℚ)).obj (op k) :=
  p.wallPathProduct (fun j : D.active k => h.realCharacter (D.wall j).normal)
    (fun j => projection k (D.wall j).label) (D.commute_projection_of_affineSpan_eq k)

/-- Finite-order transport is the wall-family product on the active supports. -/
theorem levelPathProduct_def (k : ℕ) {x y : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) :
    D.levelPathProduct k p =
      p.wallPathProduct (fun j : D.active k => h.realCharacter (D.wall j).normal)
        (fun j => projection k (D.wall j).label) (D.commute_projection_of_affineSpan_eq k) := (rfl)

/-- The finite-order transport across a single admissible segment. -/
def levelSegmentProduct (k : ℕ) {x y : WallComplement (D.levelSupport k)} (e : x ⟶ y) :
    (d.bchTower (fun n => (ℒ n).restrictScalars ℚ)).obj (op k) :=
  WallComplement.segmentPathProduct (fun j : D.active k => h.realCharacter (D.wall j).normal)
    (fun j => projection k (D.wall j).label) (D.commute_projection_of_affineSpan_eq k) e

/-- A one-segment path has the transport of its segment. -/
@[simp]
theorem levelPathProduct_toPath (k : ℕ) {x y : WallComplement (D.levelSupport k)} (e : x ⟶ y) :
    D.levelPathProduct k e.toPath = D.levelSegmentProduct k e := by
  simp [levelPathProduct_def, levelSegmentProduct]

/-- Appending a segment multiplies its transport on the left. -/
@[simp]
theorem levelPathProduct_cons (k : ℕ) {x y z : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) (e : y ⟶ z) :
    D.levelPathProduct k (p.cons e) = D.levelSegmentProduct k e * D.levelPathProduct k p := by
  simp [levelPathProduct_def, levelSegmentProduct]

/-- The constant path has identity transport. -/
@[simp]
theorem levelPathProduct_nil (k : ℕ) (x : WallComplement (D.levelSupport k)) :
    D.levelPathProduct k (Quiver.Path.nil : AdmissiblePLPath x x) = 1 := by
  simp [levelPathProduct_def]

/-- The later path's product is the left factor of the concatenated product. -/
@[simp]
theorem levelPathProduct_comp (k : ℕ) {x y z : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    D.levelPathProduct k (p.comp q) = D.levelPathProduct k q * D.levelPathProduct k p := by
  simp [levelPathProduct_def]

/-- Reversing an admissible path inverts its transport. -/
@[simp]
theorem levelPathProduct_reverse (k : ℕ) {x y : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) :
    D.levelPathProduct k p.reverse = (D.levelPathProduct k p)⁻¹ := by
  simp only [levelPathProduct_def]
  exact p.wallPathProduct_reverse (fun j : D.active k => h.realCharacter (D.wall j).normal)
    (fun j => projection k (D.wall j).label) (D.commute_projection_of_affineSpan_eq k)
    (fun j => (D.wall j).direction_affineSpan.symm.le)

/-- Lowering the cutoff restricts a path to the surviving walls and projects its transport. -/
@[simp]
theorem truncationMap_levelPathProduct {k l : ℕ} (hkl : k ≤ l)
    {x y : WallComplement (D.levelSupport l)} (p : AdmissiblePLPath x y) :
    BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hkl (D.levelPathProduct l p) =
      D.levelPathProduct k
        ((WallComplement.restrictPrefunctor (D.levelSupport l)
          (Set.inclusion (D.active_mono hkl))).mapPath p) := by
  let f := Set.inclusion (D.active_mono hkl)
  let F := ((d.bchTower (fun n => (ℒ n).restrictScalars ℚ)).map (homOfLE hkl).op).hom
  have hproj (j : ι) : F (projection l (D.wall j).label) = projection k (D.wall j).label :=
    CompletedGroup.map_projection k l hkl (D.wall j).label
  have hone (j : D.active l) (hj : j ∉ Set.range f) : F (projection l (D.wall j).label) = 1 := by
    change j ∉ Set.range (Set.inclusion (D.active_mono hkl)) at hj
    rw [Set.range_inclusion] at hj
    exact (hproj j).trans (Function.notMem_mulSupport.mp hj)
  change F (D.levelPathProduct l p) = _
  rw [levelPathProduct_def, levelPathProduct_def, Quiver.Path.map_wallPathProduct]
  refine (p.wallPathProduct_restrictPrefunctor
    (fun j : D.active l => h.realCharacter (D.wall j).normal)
    (fun j => F (projection l (D.wall j).label))
    (fun a b hab => (D.commute_projection_of_affineSpan_eq l a b hab).map F)
    f (Set.inclusion_injective _) (fun _ j _ _ hj => hone j hj)).symm.trans ?_
  exact Quiver.Path.wallPathProduct_congr _ rfl (funext fun j => hproj j)

/-- A directed diagram is consistent at order `k` if transport depends only on the endpoints. -/
def IsLevelConsistent (k : ℕ) : Prop :=
  WallComplement.IsConsistent (fun j : D.active k => h.realCharacter (D.wall j).normal)
    (fun j => projection k (D.wall j).label) (D.commute_projection_of_affineSpan_eq k)

/-- At a given cutoff, consistency equates the products of any two paths with common endpoints. -/
theorem isLevelConsistent_iff (k : ℕ) :
    D.IsLevelConsistent k ↔
      ∀ ⦃x y : WallComplement (D.levelSupport k)⦄ (p q : AdmissiblePLPath x y),
        D.levelPathProduct k p = D.levelPathProduct k q := by
  simpa only [IsLevelConsistent, levelPathProduct_def] using WallComplement.isConsistent_iff
    (fun j : D.active k => h.realCharacter (D.wall j).normal)
    (fun j => projection k (D.wall j).label) (D.commute_projection_of_affineSpan_eq k)

/-- Consistency at a cutoff makes the transport independent of the chosen admissible path. -/
theorem IsLevelConsistent.levelPathProduct_eq {D : DirectedDiagram (d := d) h H ι} {k : ℕ}
    (hD : D.IsLevelConsistent k) {x y : WallComplement (D.levelSupport k)}
    (p q : AdmissiblePLPath x y) : D.levelPathProduct k p = D.levelPathProduct k q :=
  WallComplement.IsConsistent.wallPathProduct_eq hD p q

/-- Order-`k` consistency is equivalent to identity transport on every admissible loop. -/
theorem isLevelConsistent_iff_levelPathProduct_eq_one (k : ℕ) :
    D.IsLevelConsistent k ↔
      ∀ (x : WallComplement (D.levelSupport k)) (p : AdmissiblePLPath x x),
        D.levelPathProduct k p = 1 := by
  simpa only [IsLevelConsistent, levelPathProduct_def] using
    (WallComplement.isConsistent_iff_wallPathProduct_eq_one
      (ν := fun j : D.active k => h.realCharacter (D.wall j).normal)
      (hcomm := D.commute_projection_of_affineSpan_eq k))

section Reindex

variable {ι' : Type*} (D' : DirectedDiagram (d := d) h H ι') (k : ℕ)
  (e : D.active k ≃ D'.active k)
  (hs : ∀ j, D.levelSupport k j = D'.levelSupport k (e j))

/-- Regard paths for the second diagram as paths for the first via matching active supports. -/
def levelReindexPrefunctor :
    WallComplement (D'.levelSupport k) ⥤q WallComplement (D.levelSupport k) :=
  (funext hs).symm ▸ WallComplement.restrictPrefunctor (D'.levelSupport k) e

/-- Matching active supports, conormals and projected labels give the same transport. -/
theorem levelPathProduct_levelReindexPrefunctor
    (hn : ∀ j : D.active k,
      h.realCharacter (D.wall j).normal = h.realCharacter (D'.wall (e j)).normal)
    (hl : ∀ j : D.active k,
      projection k (D.wall j).label = projection k (D'.wall (e j)).label)
    {x y : WallComplement (D'.levelSupport k)} (p : AdmissiblePLPath x y) :
    D.levelPathProduct k ((D.levelReindexPrefunctor D' k e hs).mapPath p) =
      D'.levelPathProduct k p := by
  let ν' : D'.active k → V →ₗ[ℝ] ℝ := fun j => h.realCharacter (D'.wall j).normal
  let l' := fun j : D'.active k => projection k (D'.wall j).label
  have hreindex (W : D.active k → Set V) (hW : W = D'.levelSupport k ∘ e)
      (comm : ∀ a b, affineSpan ℝ (W a) = affineSpan ℝ (W b) →
        Commute ((l' ∘ e) a) ((l' ∘ e) b)) :
      (Quiver.Path.wallPathProduct (W := W) (ν' ∘ e) (l' ∘ e) comm
        ((hW.symm ▸ WallComplement.restrictPrefunctor (D'.levelSupport k) e).mapPath p)) =
        p.wallPathProduct ν' l' (D'.commute_projection_of_affineSpan_eq k) := by
    subst W
    exact p.wallPathProduct_restrictPrefunctor ν' l'
      (D'.commute_projection_of_affineSpan_eq k) e e.injective
      (fun _ j _ _ hj => (hj (e.surjective j)).elim)
  have hc (a b : D.active k)
      (hab : affineSpan ℝ (D.levelSupport k a) = affineSpan ℝ (D.levelSupport k b)) :
      Commute (l' (e a)) (l' (e b)) := by
    apply D'.commute_projection_of_affineSpan_eq k (e a) (e b)
    simpa only [← hs a, ← hs b] using hab
  rw [levelPathProduct_def, levelPathProduct_def]
  exact (Quiver.Path.wallPathProduct_congr (hc₂ := hc) _ (funext hn) (funext hl)).trans
    (hreindex _ (funext hs) hc)

include hs in
/-- Matching active supports, conormals and projected labels transfer cutoff consistency. -/
theorem isLevelConsistent_iff_of_activeEquiv
    (hn : ∀ j : D.active k,
      h.realCharacter (D.wall j).normal = h.realCharacter (D'.wall (e j)).normal)
    (hl : ∀ j : D.active k,
      projection k (D.wall j).label = projection k (D'.wall (e j)).label) :
    D.IsLevelConsistent k ↔ D'.IsLevelConsistent k := by
  constructor
  · intro hD
    apply (D'.isLevelConsistent_iff k).2
    intro x y p q
    rw [← D.levelPathProduct_levelReindexPrefunctor D' k e hs hn hl p,
      ← D.levelPathProduct_levelReindexPrefunctor D' k e hs hn hl q]
    exact hD.levelPathProduct_eq _ _
  · intro hD
    apply (D.isLevelConsistent_iff k).2
    intro x y p q
    have hs' (j : D'.active k) : D'.levelSupport k j = D.levelSupport k (e.symm j) := by
      simpa only [e.apply_symm_apply] using (hs (e.symm j)).symm
    have hn' (j : D'.active k) :
        h.realCharacter (D'.wall j).normal = h.realCharacter (D.wall (e.symm j)).normal := by
      simpa only [e.apply_symm_apply] using (hn (e.symm j)).symm
    have hl' (j : D'.active k) :
        projection k (D'.wall j).label = projection k (D.wall (e.symm j)).label := by
      simpa only [e.apply_symm_apply] using (hl (e.symm j)).symm
    rw [← D'.levelPathProduct_levelReindexPrefunctor D k e.symm hs' hn' hl' p,
      ← D'.levelPathProduct_levelReindexPrefunctor D k e.symm hs' hn' hl' q]
    exact hD.levelPathProduct_eq _ _

end Reindex

/-- A directed diagram is consistent if it is consistent at every order. -/
def IsConsistent : Prop := ∀ k, D.IsLevelConsistent k

/-- A directed diagram is consistent exactly when each finite-order transport is consistent. -/
theorem isConsistent_iff : D.IsConsistent ↔ ∀ k, D.IsLevelConsistent k := (Iff.rfl)

/-- Consistency of a directed diagram can be checked on the loops at each cutoff. -/
theorem isConsistent_iff_levelPathProduct_eq_one :
    D.IsConsistent ↔ ∀ k (x : WallComplement (D.levelSupport k)) (p : AdmissiblePLPath x x),
      D.levelPathProduct k p = 1 := by
  simp only [IsConsistent, isLevelConsistent_iff_levelPathProduct_eq_one]

end DirectedDiagram
end TauCeti
