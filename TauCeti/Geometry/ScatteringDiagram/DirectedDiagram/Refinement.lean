/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Basic
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Refinement

/-!
# Refinements of directed scattering diagrams

A refinement `E` of a directed diagram `D` assigns each nonidentity wall of `E` to a wall
of `D` with the same supported ray, normal and label whose support contains it. Each
nonidentity support of `D` is covered by the supports assigned to it, and these have
pairwise disjoint relative interiors. Repeated and overlapping indexed walls of `D` are
refined separately, and identity-labelled walls of `E` need no assignment.

At every cutoff, a path admissible for both families crosses an active wall of `D` at time
`t` exactly when it crosses one of the walls of `E` assigned to it at `t`. A segment crosses
at most one such wall at any given time. The level path products
agree (`DirectedDiagram.Refinement.levelPathProduct_eq`). Consequently a refinement is equivalent
to the diagram it refines and is consistent at the same orders; see
`TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Equivalence.Basic`.

Reindexing along an equivalence is a refinement (`DirectedDiagram.Refinement.ofEquiv`). So is the
omission of walls with identity labels (`DirectedDiagram.Refinement.ofEmbedding`), and every
diagram has a refinement indexed by a countable type
(`DirectedDiagram.exists_countable_refinement`).

## Attribution

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Refinement.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original copyright (c) 2026 Mei contributors; original author: Claude Code.
Path-ordered-product equivalence of directed scattering diagrams follows Travis Mandel,
*Scattering diagrams, theta functions, and refined tropical curve counts*,
[arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), §2.
-/

public section

noncomputable section

open Set TauCeti.CompletedGroup

namespace TauCeti.DirectedDiagram

variable {Γ Λ R V L : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}

/-- A refinement `E` of `D`: every nonidentity wall of `E` is assigned to a wall of `D` with
the same ray, normal and label containing its support, and every nonidentity support of `D`
is covered by its assigned supports, with pairwise disjoint relative interiors. -/
@[ext]
structure Refinement {ι κ : Type*} (D : DirectedDiagram (d := d) h H ι)
    (E : DirectedDiagram (d := d) h H κ) where
  /-- The wall of `D` containing a nonidentity wall of `E`. -/
  assign : {j : κ // (E.wall j).label ≠ 1} → ι
  /-- Assigned walls have the same supported ray. -/
  ray_eq : ∀ j, (E.wall j.val).ray = (D.wall (assign j)).ray
  /-- Assigned walls have the same normal. -/
  normal_eq : ∀ j, (E.wall j.val).normal = (D.wall (assign j)).normal
  /-- Assigned walls have the same label. -/
  label_eq : ∀ j, (E.wall j.val).label = (D.wall (assign j)).label
  /-- An assigned wall contains the refined support. -/
  support_subset : ∀ j, (E.wall j.val).support ⊆ (D.wall (assign j)).support
  /-- Every nonidentity support is covered by the supports assigned to it. -/
  support_subset_iUnion : ∀ a, (D.wall a).label ≠ 1 →
    (D.wall a).support ⊆ ⋃ j ∈ assign ⁻¹' {a}, (E.wall j.val).support
  /-- Supports assigned to one wall have pairwise disjoint relative interiors. -/
  pairwiseDisjoint_intrinsicInterior : ∀ a,
    (assign ⁻¹' {a}).PairwiseDisjoint fun j => intrinsicInterior ℝ (E.wall j.val).support

namespace Refinement

/-- Selecting walls along an index embedding is a refinement when every omitted wall carries the
identity label. -/
def ofEmbedding {ι κ : Type*} {D : DirectedDiagram (d := d) h H ι}
    {E : DirectedDiagram (d := d) h H κ} (σ : κ ↪ ι) (hσ : ∀ j, E.wall j = D.wall (σ j))
    (hrange : ∀ a, (D.wall a).label ≠ 1 → a ∈ range σ) : D.Refinement E where
  assign j := σ j.val
  ray_eq j := by rw [hσ]
  normal_eq j := by rw [hσ]
  label_eq j := by rw [hσ]
  support_subset j := by rw [hσ]
  support_subset_iUnion a ha z hz := by
    obtain ⟨j, rfl⟩ := hrange a ha
    exact mem_iUnion₂.mpr ⟨⟨j, by rwa [hσ]⟩, by simp, by rwa [hσ]⟩
  pairwiseDisjoint_intrinsicInterior _ _ hj₁ _ hj₂ hne :=
    (hne (Subtype.ext (σ.injective (hj₁.trans hj₂.symm)))).elim

@[simp]
theorem ofEmbedding_assign {ι κ : Type*} {D : DirectedDiagram (d := d) h H ι}
    {E : DirectedDiagram (d := d) h H κ} (σ : κ ↪ ι) (hσ : ∀ j, E.wall j = D.wall (σ j))
    (hrange : ∀ a, (D.wall a).label ≠ 1 → a ∈ range σ) (j : {j : κ // (E.wall j).label ≠ 1}) :
    (ofEmbedding σ hσ hrange).assign j = σ j.val := (rfl)

/-- Reindexing the walls along an equivalence is a refinement. -/
def ofEquiv {ι κ : Type*} {D : DirectedDiagram (d := d) h H ι}
    {E : DirectedDiagram (d := d) h H κ} (σ : κ ≃ ι) (hσ : ∀ j, E.wall j = D.wall (σ j)) :
    D.Refinement E :=
  ofEmbedding σ.toEmbedding hσ fun a _ => σ.surjective a

@[simp]
theorem ofEquiv_assign {ι κ : Type*} {D : DirectedDiagram (d := d) h H ι}
    {E : DirectedDiagram (d := d) h H κ} (σ : κ ≃ ι) (hσ : ∀ j, E.wall j = D.wall (σ j))
    (j : {j : κ // (E.wall j).label ≠ 1}) :
    (ofEquiv σ hσ).assign j = σ j.val := (rfl)

/-- Every directed diagram refines itself by the identity assignment. -/
def refl {ι : Type*} (D : DirectedDiagram (d := d) h H ι) : D.Refinement D :=
  ofEquiv (Equiv.refl ι) fun _ => rfl

@[simp]
theorem refl_assign {ι : Type*} (D : DirectedDiagram (d := d) h H ι)
    (j : {j : ι // (D.wall j).label ≠ 1}) :
    (refl D).assign j = j.val := (rfl)

section Transport

variable {ι κ : Type*} {D : DirectedDiagram (d := d) h H ι}
  {E : DirectedDiagram (d := d) h H κ} (r : D.Refinement E)

include r

/-- The assignment on walls active at order `k`. -/
private def activeAssign (k : ℕ) (j : E.active k) : D.active k :=
  ⟨r.assign ⟨j.val, ne_one_of_map ((E.mem_active k _).mp j.property)⟩, by
    rw [mem_active, ← r.label_eq]
    exact (E.mem_active k j.val).mp j.property⟩

private theorem activeAssign_val (k : ℕ) (j : E.active k) :
    (r.activeAssign k j).val =
      r.assign ⟨j.val, ne_one_of_map ((E.mem_active k _).mp j.property)⟩ := (rfl)

private theorem levelSupport_subset (k : ℕ) (j : E.active k) :
    E.levelSupport k j ⊆ D.levelSupport k (r.activeAssign k j) := by
  simpa only [levelSupport, activeAssign_val] using
    r.support_subset ⟨j.val, ne_one_of_map ((E.mem_active k _).mp j.property)⟩

private theorem levelSupport_cover (k : ℕ) (a : D.active k) :
    D.levelSupport k a ⊆ ⋃ j ∈ r.activeAssign k ⁻¹' {a}, E.levelSupport k j := by
  intro z hz
  have ha : (D.wall a.val).label ≠ 1 := ne_one_of_map ((D.mem_active k _).mp a.property)
  obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp (r.support_subset_iUnion a.val ha hz)
  have hj' : r.assign j = a.val := by simpa using hj
  have hact : j.val ∈ E.active k := by
    rw [mem_active, r.label_eq, hj']
    exact (D.mem_active k a.val).mp a.property
  refine mem_iUnion₂.mpr ⟨⟨j.val, hact⟩, ?_, hzj⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff]
  exact Subtype.ext ((r.activeAssign_val k _).trans hj')

/-- At every cutoff, a refinement and the diagram it refines have equal products along
every path admissible for both active wall families. -/
theorem levelPathProduct_eq (k : ℕ)
    {x y : WallComplement (D.levelSupport k)}
    {x' y' : WallComplement (E.levelSupport k)}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    D.levelPathProduct k p = E.levelPathProduct k q := by
  rw [D.levelPathProduct_def k p, E.levelPathProduct_def k q]
  symm
  refine Quiver.Path.wallPathProduct_eq_of_refines _ _ (D.commute_projection_of_affineSpan_eq k)
    _ _ (E.commute_projection_of_affineSpan_eq k) (f := r.activeAssign k)
    (r.levelSupport_subset k) (r.levelSupport_cover k) (fun a => ?_)
    (fun j => by rw [activeAssign_val, ← r.normal_eq])
    (fun j => by rw [activeAssign_val, ← r.label_eq]) p q hpq.symm
  intro j₁ hj₁ j₂ hj₂ hne
  have hmem (j : E.active k) (hj : j ∈ r.activeAssign k ⁻¹' {a}) :
      (⟨j.val, ne_one_of_map ((E.mem_active k _).mp j.property)⟩ :
        {j : κ // (E.wall j).label ≠ 1}) ∈
        r.assign ⁻¹' {a.val} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← activeAssign_val,
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp hj)]
  exact r.pairwiseDisjoint_intrinsicInterior a.val (hmem j₁ hj₁) (hmem j₂ hj₂)
    fun he => hne (Subtype.ext (Subtype.mk.inj he))

end Transport

end Refinement

/-- Every directed diagram, whatever the universe of its index type, has a refinement indexed by a
countable type in the lowest universe. -/
theorem exists_countable_refinement {ι : Type*} (D : DirectedDiagram (d := d) h H ι) :
    ∃ (κ : Type) (_ : Countable κ) (E : DirectedDiagram (d := d) h H κ),
      Nonempty (D.Refinement E) := by
  -- Finitely many walls are active at each order, so countably many labels are not the identity.
  -- Discard all other walls.
  let s : Set ι := {j | (D.wall j).label ≠ 1}
  have hs : s.Countable := by
    refine (countable_iUnion fun k => (Set.toFinite (D.active k)).countable).mono fun j hj => ?_
    by_contra hinactive
    simp only [mem_iUnion, mem_active, not_exists, not_not] at hinactive
    exact hj (CompletedGroup.ext fun k => (hinactive k).trans (map_one _).symm)
  have := hs.to_subtype
  obtain ⟨f, hf⟩ := exists_injective_nat s
  let σ : range f ↪ ι :=
    (Equiv.ofInjective f hf).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  refine ⟨range f, inferInstance, D.reindex σ,
    ⟨.ofEmbedding σ (D.reindex_wall σ) fun a ha => ⟨Equiv.ofInjective f hf ⟨a, ha⟩, ?_⟩⟩⟩
  simp [σ]

end TauCeti.DirectedDiagram
