/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pi
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
import TauCeti.Combinatorics.Quiver.Path.OfFn
import TauCeti.LinearAlgebra.AffineSpace.Codimension
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Common admissible paths for countably many wall families

Between endpoints off every wall, the free vertices giving a common admissible
two-segment path for countably many finite wall families are dense. Thus a single
polygonal path can be tested at every order of a wall diagram. Each family retains
its own singular support: intersections between walls from different families need
not be singular for either one.

This module defines the quiver `TauCeti.CommonWallComplement` of points off all walls
and segments admissible for every family, together with projections to individual
families and reindexing along maps of index types. For countably many countable
families of codimension-one polyhedra, any nonempty vertex list can be uniformly
translated by an arbitrarily small vector to yield a common admissible path, and
finitely many translation-local projection predicates can be satisfied simultaneously.

The common path quiver, projections, reindexing, and uniform translation results
are adapted from `Mei/Geometry/Convex/Polyhedron/CommonPath.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commits
`b8e87a259d4a511370e5f8365cc9bc604614d979` and
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original authors: Codex, Claude.
-/

public section

open Set

namespace TauCeti

variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Countable J]
  {ι : J → Type*} [∀ j, Countable (ι j)]

/-- With endpoints off all walls, the free vertices making both segments admissible
for every family form a dense set. The families may themselves be countable;
for finite families each resulting path has finitely many crossings at each level. -/
theorem dense_common_admissibleSegments
    (W : ∀ j, ι j → Set V) (hpoly : ∀ j i, IsConvexPolyhedron (W j i))
    (hdim : ∀ j i,
      Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 = Module.finrank ℝ V)
    {x y : V} (hx : ∀ j i, x ∉ W j i) (hy : ∀ j i, y ∉ W j i) :
    Dense {z : V | ∃ hz : ∀ j i, z ∉ W j i, ∀ j,
      WallComplement.AdmissibleSegment (⟨x, hx j⟩ : WallComplement (W j)) ⟨z, hz j⟩ ∧
      WallComplement.AdmissibleSegment (⟨z, hz j⟩ : WallComplement (W j)) ⟨y, hy j⟩} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  let allWalls : (Σ j, ι j) → Set V := fun p => W p.1 p.2
  let x' : WallComplement allWalls := ⟨x, fun p => hx p.1 p.2⟩
  let y' : WallComplement allWalls := ⟨y, fun p => hy p.1 p.2⟩
  obtain ⟨z, hzU, hspoke⟩ := WallComplement.exists_mem_open_admissible_spokes (W := allWalls)
    (fun p => hpoly p.1 p.2) (fun p => hdim p.1 p.2) ![x', y'] hU hne
  refine ⟨z.val, hzU, fun j i => z.notMem ⟨j, i⟩, fun j => ?_⟩
  let F := WallComplement.restrictPrefunctor allWalls (Sigma.mk j)
  have exz : x' ⟶ z := PLift.up (hspoke 0)
  have ezy : z ⟶ y' := PLift.up (hspoke 1).symm
  -- The restricted family computes to `W j`, and `F.obj` keeps each ambient endpoint.
  exact ⟨show WallComplement.AdmissibleSegment (⟨x, hx j⟩ : WallComplement (W j))
      ⟨z.val, fun i => z.notMem ⟨j, i⟩⟩ from (F.map exz).down,
    show WallComplement.AdmissibleSegment (⟨z.val, fun i => z.notMem ⟨j, i⟩⟩ : WallComplement (W j))
      ⟨y, hy j⟩ from (F.map ezy).down⟩

end TauCeti

namespace TauCeti

variable {V J : Type*} {ι : J → Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Points off all walls in a family of wall families. A path between these points is
admissible for each family separately. -/
@[ext]
structure CommonWallComplement (W : ∀ j, ι j → Set V) where
  /-- The ambient point. -/
  val : V
  /-- The point is off every wall at every index. -/
  notMem : ∀ j i, val ∉ W j i

namespace CommonWallComplement

variable {W : ∀ j, ι j → Set V}

/-- View an allowed point in the complement of the walls at a single index. -/
@[expose]
def project (x : CommonWallComplement W) (j : J) : WallComplement (W j) :=
  ⟨x.val, x.notMem j⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
@[simp]
theorem project_val (x : CommonWallComplement W) (j : J) :
    (x.project j).val = x.val := (rfl)

/-- Edges are affine segments admissible for each wall family. -/
instance : Quiver (CommonWallComplement W) where
  Hom x y := PLift (∀ j, WallComplement.AdmissibleSegment (x.project j) (y.project j))

/-- There is at most one common admissible segment between two allowed vertices. -/
instance (x y : CommonWallComplement W) : Subsingleton (x ⟶ y) :=
  ⟨fun _ _ => PLift.ext (Subsingleton.elim _ _)⟩

/-- Reindex the family of wall families along `a : K → J`, keeping the same ambient point. -/
@[expose]
def reindex {K : Type*} (x : CommonWallComplement W) (a : K → J) :
    CommonWallComplement (fun k => W (a k)) :=
  ⟨x.val, fun k => x.notMem (a k)⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Reindexing leaves the ambient point unchanged. -/
@[simp]
theorem reindex_val {K : Type*} (x : CommonWallComplement W) (a : K → J) :
    (x.reindex a).val = x.val := (rfl)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Projecting a reindexed point at `k` agrees with projecting at `a k`. -/
@[simp]
theorem project_reindex {K : Type*} (x : CommonWallComplement W) (a : K → J) (k : K) :
    (x.reindex a).project k = x.project (a k) := (rfl)

/-- Forget the admissibility conditions at all indices except the chosen one. The object map
computes to the projected endpoints so that the path projection has the natural endpoint types. -/
@[expose]
def projectPrefunctor (j : J) : CommonWallComplement W ⥤q WallComplement (W j) where
  obj x := x.project j
  map e := ⟨e.down j⟩

@[simp]
theorem projectPrefunctor_obj (j : J) (x : CommonWallComplement W) :
    (projectPrefunctor j).obj x = x.project j := (rfl)

/-- Projecting a common path preserves its ambient vertex list. -/
theorem vertices_projectPrefunctor (j : J) {x y : CommonWallComplement W}
    (p : Quiver.Path x y) :
    ((projectPrefunctor j).mapPath p).vertices.map WallComplement.val =
      p.vertices.map CommonWallComplement.val := by
  simp [Prefunctor.vertices_mapPath, List.map_map, Function.comp_def]

/-- Reindex the family of wall families along `a : K → J` on vertices and common admissible
segments. The object map computes to the reindexed endpoints so that reindexed paths have the
natural endpoint types, matching `projectPrefunctor`. -/
@[expose]
def reindexPrefunctor {K : Type*} (a : K → J) :
    CommonWallComplement W ⥤q CommonWallComplement (fun k => W (a k)) where
  obj x := x.reindex a
  map e := ⟨fun k => e.down (a k)⟩

/-- The reindexing prefunctor acts on vertices by `reindex`. -/
@[simp]
theorem reindexPrefunctor_obj {K : Type*} (a : K → J) (x : CommonWallComplement W) :
    (reindexPrefunctor a).obj x = x.reindex a := (rfl)

/-- Reindexing a common path preserves its ambient vertex list. -/
theorem vertices_reindexPrefunctor {K : Type*} (a : K → J) {x y : CommonWallComplement W}
    (p : Quiver.Path x y) :
    ((reindexPrefunctor a).mapPath p).vertices.map CommonWallComplement.val =
      p.vertices.map CommonWallComplement.val := by
  simp [Prefunctor.vertices_mapPath, List.map_map, Function.comp_def]

/-- Reindexing followed by projection at `k` is projection at `a k`. -/
@[simp]
theorem reindexPrefunctor_comp_projectPrefunctor {K : Type*} (a : K → J) (k : K) :
    (reindexPrefunctor (W := W) a) ⋙q projectPrefunctor k = projectPrefunctor (a k) := (rfl)

/-- Projecting a reindexed path at `k` agrees with projecting the original path at `a k`. -/
@[simp]
theorem mapPath_projectPrefunctor_reindexPrefunctor {K : Type*} (a : K → J) (k : K)
    {x y : CommonWallComplement W} (p : Quiver.Path x y) :
    (projectPrefunctor k).mapPath ((reindexPrefunctor a).mapPath p) =
      (projectPrefunctor (a k)).mapPath p :=
  -- By `reindexPrefunctor_comp_projectPrefunctor`, the composite prefunctor is definitionally
  -- `projectPrefunctor (a k)`.
  (Prefunctor.mapPath_comp_apply (reindexPrefunctor a) (projectPrefunctor k) p).symm

/-- Reversing an edge preserves admissibility at every index. -/
instance : Quiver.HasInvolutiveReverse (CommonWallComplement W) where
  reverse' e := ⟨fun j => (e.down j).symm⟩
  inv' _ := PLift.ext (Subsingleton.elim _ _)

/-- Projection commutes with edge and path reversal. -/
instance (j : J) : (projectPrefunctor (W := W) j).MapReverse where
  map_reverse' _ := PLift.ext (Subsingleton.elim _ _)

/-- Reindexing commutes with edge and path reversal. -/
instance {K : Type*} (a : K → J) : (reindexPrefunctor (W := W) a).MapReverse where
  map_reverse' _ := PLift.ext (Subsingleton.elim _ _)

/-- Two common endpoints can be joined by a two-segment path whose middle vertex lies in
a prescribed nonempty open set. -/
theorem exists_two_edges_in [Countable J] [∀ j, Countable (ι j)]
    (hpoly : ∀ j i, IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 = Module.finrank ℝ V)
    (x y : CommonWallComplement W) {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (z : CommonWallComplement W) (_ : x ⟶ z) (_ : z ⟶ y), z.val ∈ U := by
  obtain ⟨v, hv, hwall, hseg⟩ :=
    (dense_common_admissibleSegments W hpoly hdim x.notMem y.notMem).inter_open_nonempty U hU hne
  exact ⟨⟨v, hwall⟩, ⟨fun j => (hseg j).1⟩, ⟨fun j => (hseg j).2⟩, hv⟩

/-- When the union of wall families is nonempty, an arbitrarily small translation moves every
point of `f` off all walls and makes every segment between translated points of `f` common
admissible. -/
private theorem exists_translate_admissible_of_nonempty [Countable J] [∀ j, Countable (ι j)]
    (hpoly : ∀ j i, IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 = Module.finrank ℝ V)
    (hne : Nonempty (Σ j, ι j)) {n : ℕ} (f : Fin n → V) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : V, ‖w‖ < ε ∧ (∀ m j i, f m + w ∉ W j i) ∧
      ∀ m k (hm : ∀ j i, f m + w ∉ W j i) (hk : ∀ j i, f k + w ∉ W j i) (j : J),
        WallComplement.AdmissibleSegment
          (⟨f m + w, hm j⟩ : WallComplement (W j)) ⟨f k + w, hk j⟩ := by
  classical
  let : FiniteDimensional ℝ V :=
    .of_finrank_pos (by obtain ⟨⟨j₀, i₀⟩⟩ := hne; have := hdim j₀ i₀; omega)
  let allWalls : (Σ j, ι j) → Set V := fun p => W p.1 p.2
  obtain ⟨S, hcount, hcover, hS⟩ := exists_countable_singularSupport_cover allWalls
    (fun p => hpoly p.1 p.2) (fun p => hdim p.1 p.2)
  let : Countable S := hcount.to_subtype
  let A₁ : Fin n × (Σ j, ι j) → AffineSubspace ℝ V := fun (m, p) =>
    (affineSpan ℝ (W p.1 p.2)).comap (AffineEquiv.constVAdd ℝ V (f m)).toAffineMap
  let A₂ : (Fin n × Fin n) × S → AffineSubspace ℝ V := fun ((m, k), B) =>
    if hB : (B.val : Set V).Nonempty then
      AffineSubspace.mk' (hB.some - f m) (B.val.direction ⊔ Submodule.span ℝ {f k - f m})
    else ⊥
  obtain ⟨w, hw, havoid⟩ := AffineSubspace.exists_mem_open_genericLocus (Sum.elim A₁ A₂) (by
    rintro (⟨_, p⟩ | ⟨⟨m, k⟩, B⟩)
    · exact (affineSpan ℝ (W p.1 p.2)).comap_ne_top_of_finrank_lt _ <| by
        rw [AffineEquiv.linear_toAffineMap, LinearEquiv.range, finrank_top, ← hdim p.1 p.2]
        exact Nat.lt_succ_self _
    · dsimp only [Sum.elim_inr, A₂]
      split_ifs with hB
      · intro htop
        have hfin := congrArg (fun E : AffineSubspace ℝ V => Module.finrank ℝ E.direction) htop
        rw [AffineSubspace.direction_mk', AffineSubspace.direction_top, finrank_top] at hfin
        have := B.val.direction.finrank_sup_span_singleton_le (f k - f m)
        have := hS B.val B.property; omega
      · exact bot_ne_top) Metric.isOpen_ball (Metric.nonempty_ball.mpr hε)
  have hspan (m : Fin n) (j : J) (i : ι j) : f m + w ∉ affineSpan ℝ (W j i) := by
    simpa [A₁, vadd_eq_add] using havoid (.inl (m, ⟨j, i⟩))
  refine ⟨w, mem_ball_zero_iff.mp hw, fun m j i hmem => hspan m j i (subset_affineSpan ℝ _ hmem),
    fun m k _ _ j => ⟨fun i ⟨t, _, ht⟩ hd => hspan m j i ?_, fun t _ hs => ?_⟩⟩
  · have hline : f m + w = (-t) • ((f k + w) - (f m + w)) +ᵥ
        AffineMap.lineMap (f m + w) (f k + w) t := by
      simp only [AffineMap.lineMap_apply_module, vadd_eq_add]; module
    exact hline ▸ AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ (W j i)).direction.smul_mem _ hd) (subset_affineSpan ℝ _ ht)
  · obtain ⟨B, hBS, hmemB⟩ := Set.mem_iUnion₂.mp
      (hcover (singularSupport_comp_subset allWalls (Sigma.mk j) hs))
    have hBne : (B : Set V).Nonempty := ⟨_, hmemB⟩
    have hwB := havoid (.inr ((m, k), ⟨B, hBS⟩))
    simp only [Sum.elim_inr, A₂, hBne, ↓reduceDIte, AffineSubspace.mem_mk', vsub_eq_sub] at hwB
    have hdecomp : w - (hBne.some - f m) =
        (AffineMap.lineMap (f m + w) (f k + w) t - hBne.some) + (-t) • (f k - f m) := by
      simp only [AffineMap.lineMap_apply_module]; module
    exact hwB (hdecomp ▸ Submodule.add_mem _
      (Submodule.mem_sup_left (AffineSubspace.vsub_mem_direction hmemB hBne.some_mem))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))))

/-- Any nonempty list of points can be uniformly translated by an arbitrarily small vector to
form the ambient vertex list of a common admissible path. -/
theorem exists_translate [Countable J] [∀ j, Countable (ι j)]
    (hpoly : ∀ j i, IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 = Module.finrank ℝ V)
    {l : List V} (hl : l ≠ []) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : V) (x y : CommonWallComplement W) (p : Quiver.Path x y),
      ‖w‖ < ε ∧ p.vertices.map CommonWallComplement.val = l.map (· + w) := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons u t =>
    let f : Fin (t.length + 1) → V := fun k => (u :: t)[k]
    obtain ⟨w, hw, hmem, hseg⟩ : ∃ w : V, ‖w‖ < ε ∧ (∀ m j i, f m + w ∉ W j i) ∧
        ∀ m k (hm : ∀ j i, f m + w ∉ W j i) (hk : ∀ j i, f k + w ∉ W j i) (j : J),
          WallComplement.AdmissibleSegment
            (⟨f m + w, hm j⟩ : WallComplement (W j)) ⟨f k + w, hk j⟩ := by
      rcases isEmpty_or_nonempty (Σ j, ι j) with hE | hne
      · exact ⟨0, by simpa using hε, fun _ j i => hE.elim ⟨j, i⟩,
          fun _ _ _ _ j => ⟨fun i _ => hE.elim ⟨j, i⟩, fun _ _ hs => by
            rcases mem_singularSupport.mp hs with ⟨i, _⟩ | ⟨i, _⟩ <;> exact hE.elim ⟨j, i⟩⟩⟩
      · exact exists_translate_admissible_of_nonempty hpoly hdim hne f hε
    let v : Fin (t.length + 1) → CommonWallComplement W := fun m => ⟨f m + w, hmem m⟩
    let p : Quiver.Path (v 0) (v (Fin.last t.length)) :=
      Quiver.Path.ofFn v fun k => ⟨hseg k.castSucc k.succ _ _⟩
    refine ⟨w, v 0, v (Fin.last t.length), p, hw, ?_⟩
    rw [Quiver.Path.vertices_ofFn, List.map_ofFn, ← List.ofFn_getElem (xs := u :: t),
      List.map_ofFn]
    -- By definition, the underlying point of v m is the translated vertex f m + w.
    rfl

/-- A nonempty vertex list can be uniformly translated by an arbitrarily small vector to a common
admissible path simultaneously satisfying finitely many translation-local projection predicates. -/
theorem exists_translate_forall [Countable J] [∀ j, Countable (ι j)]
    {K : Type*} [Finite K]
    (hpoly : ∀ j i, IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 = Module.finrank ℝ V)
    (a : K → J) {l : List V} (hl : l ≠ []) {ε : ℝ} (hε : 0 < ε)
    (P : ∀ k, ∀ {x' y' : WallComplement (W (a k))}, Quiver.Path x' y' → Prop)
    (hP : ∀ k, ∃ r > 0, ∀ (w : V) {x' y' : WallComplement (W (a k))} (q : Quiver.Path x' y'),
      ‖w‖ < r → q.vertices.map WallComplement.val = l.map (· + w) → P k q) :
    ∃ (w : V) (x y : CommonWallComplement W) (p : Quiver.Path x y),
      ‖w‖ < ε ∧ p.vertices.map CommonWallComplement.val = l.map (· + w) ∧
      ∀ k, P k ((projectPrefunctor (a k)).mapPath p) := by
  choose r hr hPr using hP
  obtain ⟨η, hηr, hηε⟩ :=
    ((Filter.eventually_all.mpr fun k => Ioo_mem_nhdsGT (hr k)).and (Ioo_mem_nhdsGT hε)).exists
  obtain ⟨w, x, y, p, hw, hp⟩ := exists_translate hpoly hdim hl hηε.1
  refine ⟨w, x, y, p, hw.trans hηε.2, hp, fun k => hPr k w _ (hw.trans (hηr k).2) ?_⟩
  rw [vertices_projectPrefunctor, hp]

end CommonWallComplement
end TauCeti
