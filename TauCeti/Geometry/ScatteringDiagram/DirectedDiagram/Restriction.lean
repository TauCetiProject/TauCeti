/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import TauCeti.Geometry.ScatteringDiagram.Path.Restriction.Consistency

/-!
# Restricting directed scattering diagrams

At a cutoff where every active index is retained, a restriction computes the same
path products and has the same consistency condition. This allows consistency of an
order-finite union to be tested on bounded families of walls.

More generally, along an index embedding that preserves walls and whose range contains every
active index of the target, admissible paths transport with the same ambient vertices and path
products (`DirectedDiagram.exists_levelPathProduct_eq_of_embedding`), so consistency passes to
the target (`DirectedDiagram.IsLevelConsistent.of_embedding`). In particular, adjoining a diagram
with no active walls at order `k` preserves consistency at order `k`
(`DirectedDiagram.IsLevelConsistent.sum`). Reindexing the right summand along an equivalence,
including `Fintype.equivFin`, preserves and reflects consistency
(`DirectedDiagram.isLevelConsistent_sum_equiv_iff`), as does flattening two finite initial
segments by `Fin.append` (`DirectedDiagram.isLevelConsistent_sum_ofFinite_append_iff`).

Conversely, consistency at a cutoff can be tested on loops that also avoid finitely many extra
codimension-one convex polyhedra, regarded as walls with identity labels
(`DirectedDiagram.isLevelConsistent_iff_levelPathProduct_restrictPrefunctor_eq_one`). This lets
the loops of a consistency argument be chosen generic with respect to auxiliary cells.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Restriction.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0). The consistency of a disjoint
union with inactive added walls (`DirectedDiagram.IsLevelConsistent.sum`) follows the cutoff
comparison in `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Append.lean` at the same commit.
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
  {ι : Type*} (D : DirectedDiagram (d := d) h H ι)

/-- Retain the directed walls with indices in `s`. -/
def restrict (s : Set ι) : DirectedDiagram (d := d) h H s where
  wall j := D.wall j.val
  finite_active k := (D.finite_active k).preimage Subtype.val_injective.injOn

/-- A restricted wall keeps its support, normal and label. -/
@[simp]
theorem restrict_wall (s : Set ι) (j : s) : (D.restrict s).wall j = D.wall j.val := (rfl)

/-- The active indices of a restriction are the preimage of the original active indices. -/
@[simp]
theorem active_restrict (s : Set ι) (k : ℕ) :
    (D.restrict s).active k = Subtype.val ⁻¹' D.active k := by
  ext j
  simp only [mem_preimage, mem_active, restrict_wall]

-- Give the path quiver the underlying index explicitly so its support family computes.
private def activeOfRestrict (s : Set ι) (k : ℕ) (j : (D.restrict s).active k) : D.active k :=
  ⟨j.val.val, by simpa only [active_restrict, mem_preimage] using j.property⟩

private def activeRestrictEquiv {s : Set ι} {k : ℕ} (hs : D.active k ⊆ s) :
    (D.restrict s).active k ≃ D.active k where
  toFun := D.activeOfRestrict s k
  invFun j :=
    ⟨⟨j.val, hs j.property⟩, by simpa only [active_restrict, mem_preimage] using j.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private theorem restrict_wall_activeRestrictEquiv {s : Set ι} {k : ℕ}
    (hs : D.active k ⊆ s) (j : (D.restrict s).active k) :
    (D.restrict s).wall j = D.wall (D.activeRestrictEquiv hs j) :=
  D.restrict_wall s j.val

/-- Forget deleted walls in a polygonal path, using the restricted diagram's active supports
as the target wall family. -/
def restrictLevelPath (s : Set ι) (k : ℕ) :
    WallComplement (D.levelSupport k) ⥤q WallComplement ((D.restrict s).levelSupport k) :=
  WallComplement.restrictPrefunctor (D.levelSupport k) (D.activeOfRestrict s k)

/-- Forgetting walls retains the ambient positions of the vertices. -/
@[simp]
theorem restrictLevelPath_obj_val (s : Set ι) (k : ℕ) (x : WallComplement (D.levelSupport k)) :
    ((D.restrictLevelPath s k).obj x).val = x.val := (rfl)

/-- On the original active supports, a restriction is represented by keeping the retained
labels and setting the deleted labels to the identity. -/
theorem levelPathProduct_restrict_eq_wallPathProduct (s : Set ι) (k : ℕ)
    (label : D.active k → BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k))
    (hcomm : ∀ a b, affineSpan ℝ (D.levelSupport k a) = affineSpan ℝ (D.levelSupport k b) →
      Commute (label a) (label b))
    (hkeep : ∀ j : D.active k, j.val ∈ s → label j = projection k (D.wall j).label)
    (hdrop : ∀ j : D.active k, j.val ∉ s → label j = 1)
    {x y : WallComplement (D.levelSupport k)} (p : AdmissiblePLPath x y) :
    (D.restrict s).levelPathProduct k ((D.restrictLevelPath s k).mapPath p) =
      p.wallPathProduct (fun j : D.active k => h.realCharacter (D.wall j).normal) label hcomm := by
  let f := D.activeOfRestrict s k
  let e := (D.restrict s).activeEmbedding D k (Function.Embedding.subtype (· ∈ s))
    (fun j => by rw [Function.Embedding.subtype_apply, restrict_wall])
  have hf : f = ⇑e := by
    funext j
    apply Subtype.ext
    simp only [f, activeOfRestrict, e, activeEmbedding_apply_val,
      Function.Embedding.subtype_apply]
  have hz (j : D.active k) (hj : j ∉ range f) : label j = 1 := by
    apply hdrop j
    simpa only [hf, e, mem_range_activeEmbedding, Function.Embedding.coe_subtype,
      Subtype.range_val] using hj
  rw [levelPathProduct_def]
  exact p.wallPathProduct_restrict_congr (f := f)
    (ν := fun j : D.active k => h.realCharacter (D.wall j).normal)
    (hcomm := hcomm) (hcomm' := (D.restrict s).commute_projection_of_affineSpan_eq k)
    (hf.symm ▸ e.injective) rfl (funext fun j => (hkeep (f j) j.val.property).symm) hz

/-- Restricting a diagram while retaining every active wall preserves path products. -/
theorem levelPathProduct_restrict {s : Set ι} {k : ℕ} (hs : D.active k ⊆ s)
    {x y : WallComplement (D.levelSupport k)} (p : AdmissiblePLPath x y) :
    (D.restrict s).levelPathProduct k ((D.restrictLevelPath s k).mapPath p) =
      D.levelPathProduct k p := by
  rw [D.levelPathProduct_def k p]
  exact D.levelPathProduct_restrict_eq_wallPathProduct s k _ _
    (fun _ _ => rfl) (fun j hj => (hj (hs j.property)).elim) p

/-- When all active walls are retained, the restricted and original diagrams are
consistent at exactly the same cutoffs. -/
theorem isLevelConsistent_restrict_iff {s : Set ι} {k : ℕ} (hs : D.active k ⊆ s) :
    (D.restrict s).IsLevelConsistent k ↔ D.IsLevelConsistent k := by
  constructor
  · intro hD
    apply (D.isLevelConsistent_iff k).mpr
    intro x y p q
    rw [← D.levelPathProduct_restrict hs p, ← D.levelPathProduct_restrict hs q]
    exact hD.levelPathProduct_eq _ _
  · intro hD
    apply ((D.restrict s).isLevelConsistent_iff k).mpr
    intro x y p q
    let e := D.activeRestrictEquiv hs
    have hwall (j : D.active k) : D.wall j = (D.restrict s).wall (e.symm j) := by
      simpa only [e, Equiv.apply_symm_apply] using
        (D.restrict_wall_activeRestrictEquiv hs (e.symm j)).symm
    have hprod (r : AdmissiblePLPath x y) :
        D.levelPathProduct k
            ((WallComplement.restrictPrefunctor ((D.restrict s).levelSupport k) e.symm).mapPath r) =
          (D.restrict s).levelPathProduct k r :=
      (D.levelPathProduct_def k _).trans
        ((r.wallPathProduct_restrict_congr
          (hcomm := (D.restrict s).commute_projection_of_affineSpan_eq k)
          (hcomm' := D.commute_projection_of_affineSpan_eq k) e.symm.injective
          (funext fun j => congrArg (fun W => h.realCharacter W.normal) (hwall j))
          (funext fun j => congrArg (fun W => projection k W.label) (hwall j))
          (fun j hj => (hj (e.symm.surjective j)).elim)).trans
          ((D.restrict s).levelPathProduct_def k r).symm)
    rw [← hprod p, ← hprod q]
    exact hD.levelPathProduct_eq _ _

/-- **Consistency tested on loops avoiding extra walls.** Let `X` be a finite family of
codimension-one convex polyhedra. A diagram is consistent at order `k` exactly when every loop
admissible for its active supports together with `X` has trivial order-`k` path product, the
extra polyhedra being forgotten. -/
theorem isLevelConsistent_iff_levelPathProduct_restrictPrefunctor_eq_one {κ : Type*} [Finite κ]
    (X : κ → Set V) (hpoly : ∀ a, IsConvexPolyhedron (X a))
    (hdim : ∀ a, Module.finrank ℝ (affineSpan ℝ (X a)).direction + 1 = Module.finrank ℝ V)
    (k : ℕ) :
    D.IsLevelConsistent k ↔
      -- Restricting along `Sum.inl` gives the active supports once `Sum.elim` is reduced.
      ∀ (y : WallComplement (Sum.elim (D.levelSupport k) X)) (P : AdmissiblePLPath y y),
        D.levelPathProduct k
          ((WallComplement.restrictPrefunctor (Sum.elim (D.levelSupport k) X) Sum.inl).mapPath P) =
          1 := by
  let := h.finiteDimensional
  refine ⟨fun hD y P => (D.isLevelConsistent_iff_levelPathProduct_eq_one k).mp hD _ _,
    fun hP => ?_⟩
  -- The extra polyhedra carry identity labels and no normal.
  let label : D.active k ⊕ κ → BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k) :=
    Sum.elim (fun j => projection k (D.wall j).label) 1
  have hcomm : ∀ a b, affineSpan ℝ (Sum.elim (D.levelSupport k) X a) =
      affineSpan ℝ (Sum.elim (D.levelSupport k) X b) → Commute (label a) (label b) := by
    rintro (a | a) (b | b) hab
    · exact D.commute_projection_of_affineSpan_eq k a b hab
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_left _
  have hlabel : ∀ a, a ∉ range (Sum.inl : D.active k → D.active k ⊕ κ) → label a = 1 := by
    rintro (a | a) ha
    · exact (ha ⟨a, rfl⟩).elim
    · rfl
  have hcons : WallComplement.IsConsistent (Sum.elim (D.levelNormal k) 0) label hcomm := by
    refine WallComplement.isConsistent_iff_wallPathProduct_eq_one.mpr fun y P => ?_
    rw [← P.wallPathProduct_restrict _ label hcomm Sum.inl Sum.inl_injective hlabel]
    exact (D.levelPathProduct_def k _).symm.trans (hP y P)
  have hres := hcons.restrict Sum.inl Sum.inl_injective hlabel
    (by rintro (a | a); exacts [(D.wall a).isConvexPolyhedron, hpoly a])
    (by rintro (a | a); exacts [(D.wall a).finrank_direction_add_one, hdim a])
    (fun a => (D.wall a).direction_support.symm.le)
  refine (D.isLevelConsistent_iff k).mpr fun y₁ y₂ P₁ P₂ => ?_
  rw [levelPathProduct_def, levelPathProduct_def]
  exact hres.wallPathProduct_eq P₁ P₂

section Embedding

variable {κ : Type*} {E : DirectedDiagram (d := d) h H κ} {k : ℕ}

/-- **Transport along a wall-preserving embedding.** If an index embedding `e` carries the walls
of `D` to walls of `E` and its range contains every active index of `E` at order `k`, then each
admissible path for `E` has a counterpart for `D` with the same vertices in the ambient space and
the same order-`k` path product. -/
theorem exists_levelPathProduct_eq_of_embedding (e : ι ↪ κ) (he : ∀ j, E.wall (e j) = D.wall j)
    (hrange : E.active k ⊆ range e) {x y : WallComplement (E.levelSupport k)}
    (p : AdmissiblePLPath x y) :
    ∃ (x' y' : WallComplement (D.levelSupport k)) (p' : AdmissiblePLPath x' y'),
      x'.val = x.val ∧ y'.val = y.val ∧
      p'.vertices.map WallComplement.val = p.vertices.map WallComplement.val ∧
      D.levelPathProduct k p' = E.levelPathProduct k p := by
  let a := D.activeEmbedding E k e fun j => by rw [he]
  have hwall (j : D.active k) : E.wall (a j) = D.wall j := by
    rw [activeEmbedding_apply_val, he]
  have hW : (fun j => E.levelSupport k (a j)) = D.levelSupport k :=
    funext fun j => congrArg DirectedWall.support (hwall j)
  have hcomm (i j : D.active k)
      (hij : affineSpan ℝ (E.levelSupport k (a i)) = affineSpan ℝ (E.levelSupport k (a j))) :
      Commute (projection k (D.wall i).label) (projection k (D.wall j).label) := by
    rw [congrFun hW i, congrFun hW j] at hij
    exact D.commute_projection_of_affineSpan_eq k i j hij
  obtain ⟨x', y', p', hcomm', hx', hy', hv', hp'⟩ :=
    Quiver.Path.exists_wallPathProduct_eq_of_walls_eq
      (fun j : D.active k => h.realCharacter (D.wall j).normal)
      (fun j : D.active k => projection k (D.wall j).label) hW hcomm
      ((WallComplement.restrictPrefunctor (E.levelSupport k) a).mapPath p)
  refine ⟨x', y', p', hx', hy', ?_, ?_⟩
  · simp only [hv', Prefunctor.vertices_mapPath, List.map_map, Function.comp_def]
  · rw [levelPathProduct_def, hp', E.levelPathProduct_def k p]
    exact p.wallPathProduct_restrict_congr (hcomm := E.commute_projection_of_affineSpan_eq k)
      a.injective
      (funext fun j => congrArg (fun W => h.realCharacter W.normal) (hwall j).symm)
      (funext fun j => congrArg (fun W => projection k W.label) (hwall j).symm)
      fun j hj => (hj ((D.mem_range_activeEmbedding E k e _ j).mpr (hrange j.property))).elim

/-- Consistency at order `k` passes along a wall-preserving index embedding whose range contains
every active index of the target at order `k`. -/
theorem IsLevelConsistent.of_embedding {D : DirectedDiagram (d := d) h H ι}
    (hD : D.IsLevelConsistent k) (e : ι ↪ κ) (he : ∀ j, E.wall (e j) = D.wall j)
    (hrange : E.active k ⊆ range e) : E.IsLevelConsistent k := by
  refine (E.isLevelConsistent_iff k).mpr fun y z q r => ?_
  obtain ⟨y₁, z₁, q', hy₁, hz₁, -, hq'⟩ := D.exists_levelPathProduct_eq_of_embedding e he hrange q
  obtain ⟨y₂, z₂, r', hy₂, hz₂, -, hr'⟩ := D.exists_levelPathProduct_eq_of_embedding e he hrange r
  rw [← hq', ← hr']
  exact hD.levelPathProduct_eq_of_endpoints_eq q' r' (WallComplement.ext (hy₁.trans hy₂.symm))
    (WallComplement.ext (hz₁.trans hz₂.symm))

/-- Adjoining a diagram with no active walls at order `k` preserves consistency at order `k`. -/
theorem IsLevelConsistent.sum {D : DirectedDiagram (d := d) h H ι}
    (hD : D.IsLevelConsistent k) (hE : E.active k = ∅) : (D.sum E).IsLevelConsistent k :=
  hD.of_embedding Function.Embedding.inl (D.sum_wall_inl E) fun
    | Sum.inl i, _ => ⟨i, rfl⟩
    | Sum.inr a, ha => absurd ((E.mem_active_iff_of_projection_eq (D.sum E) k (e := Sum.inr)
        (by rw [sum_wall_inr])).mp ha) (hE ▸ Set.notMem_empty a)

end Embedding

/-- Reindexing the right summand along an equivalence preserves and reflects consistency at a
cutoff. `Fintype.equivFin` is the case that replaces a finite index by an initial segment. -/
theorem isLevelConsistent_sum_equiv_iff {κ κ' ιL : Type*} [Finite κ'] {k : ℕ} (e : κ ≃ κ')
    (L : DirectedDiagram (d := d) h H ιL) (E : DirectedDiagram (d := d) h H κ) :
    (L.sum E).IsLevelConsistent k ↔
      (L.sum (ofFinite fun j : κ' => E.wall (e.symm j))).IsLevelConsistent k := by
  let σ := Equiv.sumCongr (Equiv.refl ιL) e
  have hwall (j : ιL ⊕ κ) :
      (L.sum (ofFinite fun i => E.wall (e.symm i))).wall (σ j) = (L.sum E).wall j := by
    cases j with
    | inl j => simp [σ, sum_wall_inl]
    | inr j =>
      have hσ : σ (Sum.inr j) = Sum.inr (e j) := by simp [σ, Equiv.sumCongr_apply]
      rw [hσ]
      simp only [sum_wall_inr, ofFinite_wall]
      exact congrArg E.wall (e.symm_apply_apply j)
  constructor
  · intro hL
    exact hL.of_embedding σ.toEmbedding (fun j => by
      rw [Equiv.toEmbedding_apply]
      exact hwall j) (subset_range_of_surjective σ.surjective _)
  · intro hL
    refine hL.of_embedding σ.symm.toEmbedding (fun j => ?_)
      (subset_range_of_surjective σ.symm.surjective _)
    rw [Equiv.toEmbedding_apply]
    simpa [Equiv.apply_symm_apply] using (hwall (σ.symm j)).symm

/-- Flattening `(ι ⊕ Fin n) ⊕ Fin m` onto `ι ⊕ Fin (n + m)` by `Fin.append` preserves and
reflects consistency at a cutoff. -/
theorem isLevelConsistent_sum_ofFinite_append_iff {n m k : ℕ}
    {f : Fin n → DirectedWall (d := d) h H} {g : Fin m → DirectedWall (d := d) h H} :
    ((D.sum (ofFinite f)).sum (ofFinite g)).IsLevelConsistent k ↔
      (D.sum (ofFinite (Fin.append f g))).IsLevelConsistent k := by
  let σ : (ι ⊕ Fin n) ⊕ Fin m ≃ ι ⊕ Fin (n + m) :=
    (Equiv.sumAssoc ι (Fin n) (Fin m)).trans (Equiv.sumCongr (Equiv.refl ι) finSumFinEquiv)
  have hwall (j : (ι ⊕ Fin n) ⊕ Fin m) :
      (D.sum (ofFinite (Fin.append f g))).wall (σ j) =
        ((D.sum (ofFinite f)).sum (ofFinite g)).wall j := by
    cases j with
    | inl j =>
      cases j with
      | inl j =>
        simp [σ, Equiv.sumAssoc_apply_inl_inl, Equiv.sumCongr_apply, sum_wall_inl]
      | inr j =>
        simp [σ, Equiv.sumAssoc_apply_inl_inr, Equiv.sumCongr_apply, finSumFinEquiv_apply_left,
          Fin.append_left, ofFinite_wall, sum_wall_inr]
    | inr j =>
      simp [σ, Equiv.sumAssoc_apply_inr, Equiv.sumCongr_apply, finSumFinEquiv_apply_right,
        Fin.append_right, ofFinite_wall, sum_wall_inr]
  constructor
  · intro hcons
    exact hcons.of_embedding σ.toEmbedding (fun j => by
      rw [Equiv.toEmbedding_apply]
      exact hwall j) (subset_range_of_surjective σ.surjective _)
  · intro hcons
    refine hcons.of_embedding σ.symm.toEmbedding (fun j => ?_)
      (subset_range_of_surjective σ.symm.surjective _)
    rw [Equiv.toEmbedding_apply]
    simpa [Equiv.apply_symm_apply] using (hwall (σ.symm j)).symm

/-- Consistency can be checked on a family of restrictions that retains the active walls
at each cutoff. -/
theorem isConsistent_iff_forall_restrict {s : ℕ → Set ι} (hs : ∀ k, D.active k ⊆ s k) :
    D.IsConsistent ↔ ∀ k, (D.restrict (s k)).IsLevelConsistent k := by
  rw [isConsistent_iff]
  exact forall_congr' fun k => (D.isLevelConsistent_restrict_iff (hs k)).symm

end TauCeti.DirectedDiagram
