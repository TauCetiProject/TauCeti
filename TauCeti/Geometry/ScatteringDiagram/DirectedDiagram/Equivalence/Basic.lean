/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Refinement
import TauCeti.Combinatorics.Quiver.Vertices
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Restriction
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.EventProduct
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Perturbation
import TauCeti.Geometry.ScatteringDiagram.Path.Restriction
import TauCeti.Geometry.ScatteringDiagram.Path.Perturbation

/-!
# Equivalence of directed scattering diagrams

Two directed diagrams are equivalent at order `k` when their order-`k` path products agree along
every polygonal path admissible for both active wall families. They are equivalent when this holds
at every order. Unlike `DirectedDiagram.LevelTransportEquiv`, which compares products of arbitrary
paths with common endpoints, this relation does not force consistency: it is an equivalence
relation on all directed diagrams, and it is the relation under which the initial data of a
scattering process may be changed.

* Equivalence is preserved by lowering the order, by refinement
  (`DirectedDiagram.Refinement.levelEquivalent`) and by disjoint unions
  (`DirectedDiagram.LevelEquivalent.sum`). The last statement is not formal, because path products
  of a union are not products of path products; it rests on comparing single crossing events.
* Equivalent diagrams are consistent at the same orders
  (`DirectedDiagram.LevelEquivalent.isLevelConsistent_iff`), and transport equivalence is
  equivalence of consistent diagrams
  (`DirectedDiagram.levelTransportEquiv_iff_isLevelConsistent_and_levelEquivalent`). In particular
  refinement preserves and reflects consistency
  (`DirectedDiagram.Refinement.isLevelConsistent_iff`), consistent diagrams are transport equivalent
  to their refinements (`DirectedDiagram.Refinement.levelTransportEquiv`), and consistency of an
  iterated disjoint union does not depend on its bracketing
  (`DirectedDiagram.isLevelConsistent_sum_assoc`).

The path-ordered-product equivalence of scattering diagrams follows T. Mandel, *Scattering
diagrams, theta functions, and refined tropical curve counts*,
[arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), §2. The transitivity argument by
simultaneous perturbation of vertices follows `TauCeti.FiniteWallDiagram.Equivalent.trans`. The
statements on consistency and transport equivalence of refinements are adapted from
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/Refinement.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original copyright (c) 2026 Mei contributors; original author: Claude Code.
-/

public section

noncomputable section

open CategoryTheory Set TauCeti.CompletedGroup TauCeti.WallComplement

namespace TauCeti.DirectedDiagram

variable {Γ Λ R V L ι ι' κ κ' μ : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}

/-- Two directed diagrams are equivalent at order `k` when their path products agree on all
matching vertex lists, each diagram testing admissibility for its own active walls. -/
def LevelEquivalent (D : DirectedDiagram (d := d) h H ι) (E : DirectedDiagram (d := d) h H κ)
    (k : ℕ) : Prop :=
  ∀ ⦃x y : WallComplement (D.levelSupport k)⦄ ⦃x' y' : WallComplement (E.levelSupport k)⦄
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
    p.vertices.map WallComplement.val = q.vertices.map WallComplement.val →
      D.levelPathProduct k p = E.levelPathProduct k q

/-- Two directed diagrams are equivalent when they are equivalent at every order. -/
def Equivalent (D : DirectedDiagram (d := d) h H ι) (E : DirectedDiagram (d := d) h H κ) : Prop :=
  ∀ k, D.LevelEquivalent E k

/-- Order-`k` equivalence compares path products on matching vertex lists. -/
theorem levelEquivalent_iff (D : DirectedDiagram (d := d) h H ι)
    (E : DirectedDiagram (d := d) h H κ) (k : ℕ) :
    D.LevelEquivalent E k ↔
      ∀ ⦃x y : WallComplement (D.levelSupport k)⦄ ⦃x' y' : WallComplement (E.levelSupport k)⦄
        (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
        p.vertices.map WallComplement.val = q.vertices.map WallComplement.val →
          D.levelPathProduct k p = E.levelPathProduct k q := (Iff.rfl)

/-- Equivalence is order-`k` equivalence for every `k`. -/
theorem equivalent_iff (D : DirectedDiagram (d := d) h H ι)
    (E : DirectedDiagram (d := d) h H κ) : D.Equivalent E ↔ ∀ k, D.LevelEquivalent E k := (Iff.rfl)

variable {D : DirectedDiagram (d := d) h H ι} {D' : DirectedDiagram (d := d) h H ι'}
  {E : DirectedDiagram (d := d) h H κ} {E' : DirectedDiagram (d := d) h H κ'}
  {F : DirectedDiagram (d := d) h H μ} {k l : ℕ}

/-- Diagrams equivalent at order `k` have equal products along matching vertex lists. -/
theorem LevelEquivalent.levelPathProduct_eq (hDE : D.LevelEquivalent E k)
    {x y : WallComplement (D.levelSupport k)} {x' y' : WallComplement (E.levelSupport k)}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    D.levelPathProduct k p = E.levelPathProduct k q :=
  hDE p q hpq

/-- Equivalent diagrams are equivalent at each order. -/
theorem Equivalent.levelEquivalent (hDE : D.Equivalent E) (k : ℕ) : D.LevelEquivalent E k :=
  hDE k

/-- Every directed diagram is equivalent to itself at each order. -/
@[simp]
theorem LevelEquivalent.refl (D : DirectedDiagram (d := d) h H ι) (k : ℕ) :
    D.LevelEquivalent D k :=
  fun _ _ _ _ p q hpq => levelPathProduct_eq_of_map_vertices_eq rfl p q hpq

/-- Order-`k` equivalence is symmetric. -/
@[symm]
theorem LevelEquivalent.symm (hDE : D.LevelEquivalent E k) : E.LevelEquivalent D k :=
  fun _ _ _ _ p q hpq => (hDE.levelPathProduct_eq q p hpq.symm).symm

/-- **Generic vertices suffice.** Order-`k` equivalence may be checked on vertex lists that are
admissible for an auxiliary finite family `X` of codimension-one convex polyhedra as well. -/
theorem levelEquivalent_of_forall_common [Finite μ] {X : μ → Set V}
    (hpoly : ∀ a, IsConvexPolyhedron (X a))
    (hdim : ∀ a, Module.finrank ℝ (affineSpan ℝ (X a)).direction + 1 = Module.finrank ℝ V)
    (hDE : ∀ ⦃x y : WallComplement (D.levelSupport k)⦄ ⦃x' y' : WallComplement (E.levelSupport k)⦄
      ⦃u v : WallComplement X⦄ (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
      (r : AdmissiblePLPath u v),
      p.vertices.map WallComplement.val = r.vertices.map WallComplement.val →
      q.vertices.map WallComplement.val = r.vertices.map WallComplement.val →
        D.levelPathProduct k p = E.levelPathProduct k q) :
    D.LevelEquivalent E k := by
  intro x y x' y' p q hpq
  let := h.finiteDimensional
  obtain ⟨ε, hε, hp⟩ := p.exists_pos_wallPathProduct_eq_of_forall₂_dist_lt (D.levelNormal k)
    (fun j => (D.wall j).direction_support.ge) _ (D.commute_projection_of_affineSpan_eq k)
  obtain ⟨η, hη, hq⟩ := q.exists_pos_wallPathProduct_eq_of_forall₂_dist_lt (E.levelNormal k)
    (fun j => (E.wall j).direction_support.ge) _ (E.commute_projection_of_affineSpan_eq k)
  let W := Sum.elim (Sum.elim (D.levelSupport k) (E.levelSupport k)) X
  obtain ⟨n, w, hw, hclose⟩ := exists_admissibleChains_forall₂_dist_lt (fun _ : Unit => W)
    (by
      rintro - ((j | j) | j)
      exacts [(D.wall j).isConvexPolyhedron, (E.wall j).isConvexPolyhedron, hpoly j])
    (by
      rintro - ((j | j) | j)
      exacts [(D.wall j).finrank_direction_add_one, (E.wall j).finrank_direction_add_one, hdim j])
    (l := p.vertices.map WallComplement.val) (by simpa using p.vertices_ne_nil) (lt_min hε hη)
  obtain ⟨_, _, r, hr⟩ := exists_path_of_mem_admissibleChains (hw ())
  rw [← hr] at hclose
  -- Forget the walls of the common family in three ways.
  obtain ⟨_, _, p', -, -, hpr⟩ :=
    exists_path_vertices_map_val_eq_of_comp_eq (Sum.inl ∘ Sum.inl) (W' := D.levelSupport k) rfl r
  obtain ⟨_, _, q', -, -, hqr⟩ :=
    exists_path_vertices_map_val_eq_of_comp_eq (Sum.inl ∘ Sum.inr) (W' := E.levelSupport k) rfl r
  obtain ⟨_, _, r', -, -, hrr⟩ :=
    exists_path_vertices_map_val_eq_of_comp_eq Sum.inr (W' := X) rfl r
  have hp' := hp p' (hpr ▸ hclose.imp fun _ _ ht => ht.trans_le (min_le_left ε η))
  have hq' := hq q' (hqr ▸ hpq ▸ hclose.imp fun _ _ ht => ht.trans_le (min_le_right ε η))
  rw [levelPathProduct_def, levelPathProduct_def, ← hp', ← hq', ← levelPathProduct_def,
    ← levelPathProduct_def]
  exact hDE p' q' r' (hpr.trans hrr.symm) (hqr.trans hrr.symm)

/-- Order-`k` equivalence may be checked on vertex lists that are also admissible for each of two
auxiliary finite families of directed walls. The coefficients of these walls may differ from those
of the diagrams, since only their supports matter. -/
theorem levelEquivalent_of_forall_common_walls {L' ν : Type*} [LieRing L'] [LieAlgebra R L']
    [LieAlgebra ℚ L'] [IsScalarTower ℚ R L'] {ℳ : Γ → Submodule R L'} [GradedLieAlgebra ℳ]
    [IsPositiveGrading d ℳ] {H' : DirectedWallSpaces ρ ℳ} [Finite μ] [Finite ν]
    (A : μ → DirectedWall (d := d) h H') (B : ν → DirectedWall (d := d) h H')
    (hDE : ∀ ⦃x y : WallComplement (D.levelSupport k)⦄ ⦃x' y' : WallComplement (E.levelSupport k)⦄
      ⦃u v : WallComplement fun a => (A a).support⦄ ⦃u' v' : WallComplement fun b => (B b).support⦄
      (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y') (p' : AdmissiblePLPath u v)
      (q' : AdmissiblePLPath u' v'),
      p.vertices.map WallComplement.val = p'.vertices.map WallComplement.val →
      q.vertices.map WallComplement.val = q'.vertices.map WallComplement.val →
      p'.vertices.map WallComplement.val = q'.vertices.map WallComplement.val →
        D.levelPathProduct k p = E.levelPathProduct k q) :
    D.LevelEquivalent E k := by
  refine levelEquivalent_of_forall_common (X := fun a => (Sum.elim A B a).support)
    (fun a => (Sum.elim A B a).isConvexPolyhedron)
    (fun a => (Sum.elim A B a).finrank_direction_add_one) fun _ _ _ _ _ _ p q r hpr hqr => ?_
  obtain ⟨_, _, p', -, -, hp'⟩ :=
    exists_path_vertices_map_val_eq_of_comp_eq Sum.inl (W' := fun a => (A a).support) rfl r
  obtain ⟨_, _, q', -, -, hq'⟩ :=
    exists_path_vertices_map_val_eq_of_comp_eq Sum.inr (W' := fun b => (B b).support) rfl r
  exact hDE p q p' q' (hpr.trans hp'.symm) (hqr.trans hq'.symm) (hp'.trans hq'.symm)

/-- Order-`k` equivalence is transitive, although a path admissible for the outer diagrams may
fail to be admissible for the middle one. -/
@[trans]
theorem LevelEquivalent.trans (hDE : D.LevelEquivalent E k) (hEF : E.LevelEquivalent F k) :
    D.LevelEquivalent F k :=
  levelEquivalent_of_forall_common (X := E.levelSupport k) (fun j => (E.wall j).isConvexPolyhedron)
    (fun j => (E.wall j).finrank_direction_add_one) fun _ _ _ _ _ _ p q r hpr hqr =>
      (hDE.levelPathProduct_eq p r hpr).trans (hEF.levelPathProduct_eq r q hqr.symm)

/-- An order-`l` path is admissible at every lower order `k`, where its product is the
truncation of the order-`l` product. -/
private theorem exists_levelPathProduct_eq_truncationMap (hkl : k ≤ l)
    {x y : WallComplement (D.levelSupport l)} (p : AdmissiblePLPath x y) :
    ∃ (x' y' : WallComplement (D.levelSupport k)) (p' : AdmissiblePLPath x' y'),
      p'.vertices.map WallComplement.val = p.vertices.map WallComplement.val ∧
      D.levelPathProduct k p' =
        ((d.bchTower (fun n => (ℒ n).restrictScalars ℚ)).map (homOfLE hkl).op).hom
          (D.levelPathProduct l p) :=
  ⟨_, _, _, vertices_restrictPrefunctor (D.levelSupport l) (Set.inclusion (D.active_mono hkl)) p,
    (D.truncationMap_levelPathProduct hkl p).symm⟩

/-- Diagrams equivalent at order `l` are equivalent at every lower order. -/
theorem LevelEquivalent.of_le (hkl : k ≤ l) (hDE : D.LevelEquivalent E l) :
    D.LevelEquivalent E k := by
  refine levelEquivalent_of_forall_common_walls (fun j : D.active l => D.wall j)
    (fun j : E.active l => E.wall j) fun _ _ _ _ _ _ _ _ p q p' q' hp hq hpq => ?_
  obtain ⟨_, _, p₁, hp₁, hp₁'⟩ := exists_levelPathProduct_eq_truncationMap hkl p'
  obtain ⟨_, _, q₁, hq₁, hq₁'⟩ := exists_levelPathProduct_eq_truncationMap hkl q'
  rw [levelPathProduct_eq_of_map_vertices_eq rfl p p₁ (hp.trans hp₁.symm),
    levelPathProduct_eq_of_map_vertices_eq rfl q q₁ (hq.trans hq₁.symm), hp₁', hq₁',
    hDE.levelPathProduct_eq p' q' hpq]

/-- Every directed diagram is equivalent to itself. -/
@[refl, simp]
theorem Equivalent.refl (D : DirectedDiagram (d := d) h H ι) : D.Equivalent D :=
  fun k => .refl D k

/-- Equivalence is symmetric. -/
@[symm]
theorem Equivalent.symm (hDE : D.Equivalent E) : E.Equivalent D := fun k => (hDE k).symm

/-- Equivalence is transitive. -/
@[trans]
theorem Equivalent.trans (hDE : D.Equivalent E) (hEF : E.Equivalent F) : D.Equivalent F :=
  fun k => (hDE k).trans (hEF k)

/-- A refinement is equivalent at each order to the diagram it refines. -/
theorem Refinement.levelEquivalent (r : D.Refinement E) (k : ℕ) : D.LevelEquivalent E k :=
  fun _ _ _ _ p q hpq => r.levelPathProduct_eq k p q hpq

/-- A refinement is equivalent to the diagram it refines. -/
theorem Refinement.equivalent (r : D.Refinement E) : D.Equivalent E := r.levelEquivalent

/-! ### Consistency -/

/-- Consistency at order `k` passes to any diagram equivalent at order `k`. -/
theorem LevelEquivalent.isLevelConsistent (hDE : D.LevelEquivalent E k)
    (hD : D.IsLevelConsistent k) : E.IsLevelConsistent k := by
  refine (E.isLevelConsistent_iff_levelPathProduct_restrictPrefunctor_eq_one (D.levelSupport k)
    (fun j => (D.wall j).isConvexPolyhedron) (fun j => (D.wall j).finrank_direction_add_one)
    k).mpr fun y P => ?_
  obtain ⟨x, x', P', hx, hx', hP'⟩ :=
    exists_path_vertices_map_val_eq_of_comp_eq Sum.inr (W' := D.levelSupport k) rfl P
  obtain rfl : x = x' := WallComplement.ext (hx.trans hx'.symm)
  exact (hDE.levelPathProduct_eq P' _ (hP'.trans (vertices_restrictPrefunctor _ Sum.inl P).symm)
    ).symm.trans ((D.isLevelConsistent_iff_levelPathProduct_eq_one k).mp hD _ P')

/-- Diagrams equivalent at order `k` are consistent at order `k` simultaneously. -/
theorem LevelEquivalent.isLevelConsistent_iff (hDE : D.LevelEquivalent E k) :
    D.IsLevelConsistent k ↔ E.IsLevelConsistent k :=
  ⟨hDE.isLevelConsistent, hDE.symm.isLevelConsistent⟩

/-- Equivalent diagrams are consistent simultaneously. -/
theorem Equivalent.isConsistent_iff (hDE : D.Equivalent E) : D.IsConsistent ↔ E.IsConsistent := by
  rw [D.isConsistent_iff, E.isConsistent_iff]
  exact forall_congr' fun k => (hDE k).isLevelConsistent_iff

/-- Transport equivalence at order `k` is equivalence at order `k` of consistent diagrams. -/
theorem levelTransportEquiv_iff_isLevelConsistent_and_levelEquivalent :
    D.LevelTransportEquiv E k ↔ D.IsLevelConsistent k ∧ D.LevelEquivalent E k := by
  refine ⟨fun hDE => ⟨(D.levelTransportEquiv_self_iff k).mp (hDE.trans hDE.symm),
    fun _ _ _ _ p q hpq => ?_⟩, fun ⟨hD, hDE⟩ => ?_⟩
  · exact (D.levelTransportEquiv_iff E k).mp hDE p q
      (Quiver.Path.map_start_eq_of_map_vertices_eq hpq)
      (Quiver.Path.map_end_eq_of_map_vertices_eq hpq)
  · refine (D.levelTransportEquiv_iff E k).mpr fun x y x' y' p q hx hy => ?_
    have hE := hDE.isLevelConsistent hD
    let := h.finiteDimensional
    let W := Sum.elim (fun j : D.active k => D.wall j) fun j : E.active k => E.wall j
    let u : WallComplement fun a => (W a).support := ⟨x.val, by
      rintro (j | j); exacts [x.notMem j, hx ▸ x'.notMem j]⟩
    let v : WallComplement fun a => (W a).support := ⟨y.val, by
      rintro (j | j); exacts [y.notMem j, hy ▸ y'.notMem j]⟩
    obtain ⟨r⟩ := AdmissiblePLPath.nonempty (fun a => (W a).isConvexPolyhedron)
      (fun a => (W a).finrank_direction_add_one) u v
    obtain ⟨_, _, p', hx₁, hy₁, hp'⟩ :=
      exists_path_vertices_map_val_eq_of_comp_eq Sum.inl (W' := D.levelSupport k) rfl r
    obtain ⟨_, _, q', hx₂, hy₂, hq'⟩ :=
      exists_path_vertices_map_val_eq_of_comp_eq Sum.inr (W' := E.levelSupport k) rfl r
    rw [hD.levelPathProduct_eq_of_endpoints_eq p p' (WallComplement.ext hx₁.symm)
        (WallComplement.ext hy₁.symm),
      hE.levelPathProduct_eq_of_endpoints_eq q q' (WallComplement.ext (hx.symm.trans hx₂.symm))
        (WallComplement.ext (hy.symm.trans hy₂.symm))]
    exact hDE.levelPathProduct_eq p' q' (hp'.trans hq'.symm)

/-- Transport equivalence is equivalence of consistent diagrams. -/
theorem transportEquiv_iff_isConsistent_and_equivalent :
    D.TransportEquiv E ↔ D.IsConsistent ∧ D.Equivalent E := by
  simp only [transportEquiv_iff, levelTransportEquiv_iff_isLevelConsistent_and_levelEquivalent,
    isConsistent_iff, equivalent_iff, forall_and]

/-- A refinement is consistent at the same orders as the diagram it refines. -/
theorem Refinement.isLevelConsistent_iff (r : D.Refinement E) (k : ℕ) :
    D.IsLevelConsistent k ↔ E.IsLevelConsistent k := (r.levelEquivalent k).isLevelConsistent_iff

/-- A refinement is consistent exactly when the diagram it refines is. -/
theorem Refinement.isConsistent_iff (r : D.Refinement E) : D.IsConsistent ↔ E.IsConsistent :=
  r.equivalent.isConsistent_iff

/-- A refinement of a level-consistent diagram has equivalent transport at that cutoff. -/
theorem Refinement.levelTransportEquiv (r : D.Refinement E) (hD : D.IsLevelConsistent k) :
    D.LevelTransportEquiv E k :=
  levelTransportEquiv_iff_isLevelConsistent_and_levelEquivalent.mpr ⟨hD, r.levelEquivalent k⟩

/-- A refinement of a consistent diagram has equivalent transport at every cutoff. -/
theorem Refinement.transportEquiv (r : D.Refinement E) (hD : D.IsConsistent) :
    D.TransportEquiv E :=
  transportEquiv_iff_isConsistent_and_equivalent.mpr ⟨hD, r.equivalent⟩

/-- Consistency at order `k` of an iterated disjoint union does not depend on its bracketing. -/
theorem isLevelConsistent_sum_assoc (D : DirectedDiagram (d := d) h H ι)
    (E : DirectedDiagram (d := d) h H κ) (F : DirectedDiagram (d := d) h H μ) (k : ℕ) :
    ((D.sum E).sum F).IsLevelConsistent k ↔ (D.sum (E.sum F)).IsLevelConsistent k :=
  (Refinement.ofEquiv (Equiv.sumAssoc ι κ μ).symm fun j => by
    rcases j with j | j | j <;>
      simp only [Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
        Equiv.sumAssoc_symm_apply_inr_inr, sum_wall_inl, sum_wall_inr]).isLevelConsistent_iff k

/-! ### Disjoint unions -/

section Sum

variable {η : Type*} [Finite η] (W : η → DirectedWall (d := d) h H)

/-- The case of equal walls in `levelPathProduct_eq_wallPathProduct_subsetLabel`. -/
private theorem levelPathProduct_eq_of_wall_eq (e : D.active k ↪ η)
    (he : ∀ j, W (e j) = D.wall j) {x y : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) {u v : WallComplement (fun a => (W a).support)}
    (r : AdmissiblePLPath u v)
    (hpr : p.vertices.map WallComplement.val = r.vertices.map WallComplement.val) :
    D.levelPathProduct k p = r.wallPathProduct (fun a => h.realCharacter (W a).normal)
      (subsetLabel W (range e) k) (commute_subsetLabel W (range e) k) :=
  D.levelPathProduct_eq_wallPathProduct_subsetLabel W e
    (funext fun j => congrArg DirectedWall.support (he j))
    (fun j => ⟨1, one_pos, by rw [he, one_smul]⟩) (fun j => by rw [he]) p r hpr

/-- In a finite family containing the active walls of two diagrams equivalent at order `k`, the two
masked label families have the same products along segments. -/
private theorem LevelEquivalent.segmentPathProduct_subsetLabel_eq (hD : D.LevelEquivalent D' k)
    (e : D.active k ↪ η) (e' : D'.active k ↪ η) (he : ∀ j, W (e j) = D.wall j)
    (he' : ∀ j, W (e' j) = D'.wall j) {u v : WallComplement (fun a => (W a).support)}
    (s : u ⟶ v) :
    segmentPathProduct (fun a => h.realCharacter (W a).normal) (subsetLabel W (range e) k)
        (commute_subsetLabel W (range e) k) s =
      segmentPathProduct (fun a => h.realCharacter (W a).normal) (subsetLabel W (range e') k)
        (commute_subsetLabel W (range e') k) s := by
  obtain ⟨_, _, p, -, -, hp⟩ := exists_path_vertices_map_val_eq_of_comp_eq
    (W := fun a => (W a).support) (W' := D.levelSupport k) e
    (funext fun j => congrArg DirectedWall.support (he j)) s.toPath
  obtain ⟨_, _, p', -, -, hp'⟩ := exists_path_vertices_map_val_eq_of_comp_eq
    (W := fun a => (W a).support) (W' := D'.levelSupport k) e'
    (funext fun j => congrArg DirectedWall.support (he' j)) s.toPath
  rw [← Quiver.Path.wallPathProduct_toPath, ← Quiver.Path.wallPathProduct_toPath,
    ← levelPathProduct_eq_of_wall_eq W e he p s.toPath hp,
    ← levelPathProduct_eq_of_wall_eq W e' he' p' s.toPath hp']
  exact hD.levelPathProduct_eq p p' (hp.trans hp'.symm)

/-- In a finite family containing the active walls of `D` and of `E` at distinct indices, the
transport of `D.sum E` is computed by the pointwise product of the two masked label families. -/
private theorem levelPathProduct_sum_eq_wallPathProduct (e : D.active k ↪ η) (f : E.active k ↪ η)
    (hef : Disjoint (range e) (range f)) (he : ∀ j, W (e j) = D.wall j)
    (hf : ∀ j, W (f j) = E.wall j) {x y : WallComplement ((D.sum E).levelSupport k)}
    (p : AdmissiblePLPath x y) {u v : WallComplement (fun a => (W a).support)}
    (r : AdmissiblePLPath u v)
    (hpr : p.vertices.map WallComplement.val = r.vertices.map WallComplement.val) :
    (D.sum E).levelPathProduct k p = r.wallPathProduct (fun a => h.realCharacter (W a).normal)
      (fun a => subsetLabel W (range e) k a * subsetLabel W (range f) k a)
      (by simpa only [subsetLabel_union W hef] using
        commute_subsetLabel W (range e ∪ range f) k) := by
  let s : (D.sum E).active k ≃ D.active k ⊕ E.active k := Equiv.subtypeSum.trans <|
    Equiv.sumCongr (Equiv.subtypeEquivRight fun j => by simp only [mem_active, sum_wall_inl])
      (Equiv.subtypeEquivRight fun j => by simp only [mem_active, sum_wall_inr])
  let g : (D.sum E).active k ↪ η := s.toEmbedding.trans
    ⟨Sum.elim e f, e.injective.sumElim f.injective fun a b hab =>
      disjoint_left.mp hef ⟨a, rfl⟩ ⟨b, hab.symm⟩⟩
  have hg : range g = range e ∪ range f := by
    simp only [g, Function.Embedding.coe_trans, Function.Embedding.coeFn_mk,
      EquivLike.range_comp, Sum.elim_range]
  rw [levelPathProduct_eq_of_wall_eq W g ?_ p r hpr]
  · exact Quiver.Path.wallPathProduct_congr r rfl (by rw [hg, subsetLabel_union W hef])
  · rintro ⟨j | j, hj⟩
    exacts [(he _).trans (sum_wall_inl D E j).symm, (hf _).trans (sum_wall_inr D E j).symm]

/-- **Equivalence of disjoint unions.** Replacing both parts of a diagram by parts equivalent at
order `k` gives a diagram equivalent at order `k`. -/
theorem LevelEquivalent.sum (hD : D.LevelEquivalent D' k) (hE : E.LevelEquivalent E' k) :
    (D.sum E).LevelEquivalent (D'.sum E') k := by
  -- All four active families, at distinct indices.
  let W : (D.active k ⊕ D'.active k) ⊕ (E.active k ⊕ E'.active k) → DirectedWall (d := d) h H :=
    Sum.elim (Sum.elim (fun j => D.wall j) fun j => D'.wall j)
      (Sum.elim (fun j => E.wall j) fun j => E'.wall j)
  refine levelEquivalent_of_forall_common (X := fun a => (W a).support)
    (fun a => (W a).isConvexPolyhedron) (fun a => (W a).finrank_direction_add_one)
    fun _ _ _ _ _ _ p q r hpr hqr => ?_
  rw [levelPathProduct_sum_eq_wallPathProduct W (.trans .inl .inl) (.trans .inl .inr) ?_
      (fun _ => rfl) (fun _ => rfl) p r hpr,
    levelPathProduct_sum_eq_wallPathProduct W (.trans .inr .inl) (.trans .inr .inr) ?_
      (fun _ => rfl) (fun _ => rfl) q r hqr]
  · exact r.wallPathProduct_mul_congr (commute_subsetLabel_subsetLabel W _ _ k)
      (commute_subsetLabel_subsetLabel W _ _ k)
      (fun _ _ => hD.segmentPathProduct_subsetLabel_eq W _ _ (fun _ => rfl) fun _ => rfl)
      (fun _ _ => hE.segmentPathProduct_subsetLabel_eq W _ _ (fun _ => rfl) fun _ => rfl)
  all_goals
    rw [disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    cases hb

/-- Replacing both parts of a diagram by equivalent parts gives an equivalent diagram. -/
theorem Equivalent.sum (hD : D.Equivalent D') (hE : E.Equivalent E') :
    (D.sum E).Equivalent (D'.sum E') := fun k => (hD k).sum (hE k)

end Sum

end TauCeti.DirectedDiagram
