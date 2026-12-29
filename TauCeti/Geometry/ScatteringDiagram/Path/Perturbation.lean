/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Common
import TauCeti.Combinatorics.Quiver.Path.OfFn
import TauCeti.Data.List.Forall2
import TauCeti.Topology.Algebra.Affine.Segment
import Mathlib.Topology.Baire.Lemmas

/-!
# Open and dense loci of admissible polygonal paths

Admissibility for a finite closed wall family is open in the endpoints of a segment.
For polyhedral walls of codimension one, paths between fixed allowed endpoints
with any positive number of free vertices form an open dense set of vertex lists.
For countably many such families the common locus is dense and Gδ, even if the
union of the walls is not locally finite. The same density holds when both endpoints
are free, so a finite-order test path can move its endpoints into the set allowed at
all orders.

The segment openness argument is adapted from
`Mei/Geometry/Convex/Polyhedron/SimultaneousPath.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set

namespace TauCeti.WallComplement

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Endpoints off every wall whose joining segment is admissible. -/
def admissiblePairs (W : ι → Set V) : Set (V × V) :=
  {p | ∃ (hx : ∀ i, p.1 ∉ W i) (hy : ∀ i, p.2 ∉ W i),
    AdmissibleSegment (⟨p.1, hx⟩ : WallComplement W) ⟨p.2, hy⟩}

variable {W : ι → Set V}

/-- Membership gives allowed endpoints and an admissible segment between them. -/
theorem mem_admissiblePairs {x y : V} :
    (x, y) ∈ admissiblePairs W ↔
      ∃ (hx : ∀ i, x ∉ W i) (hy : ∀ i, y ∉ W i),
        AdmissibleSegment (⟨x, hx⟩ : WallComplement W) ⟨y, hy⟩ :=
  (Iff.rfl)

/-- For already allowed endpoints, pair membership is exactly segment admissibility. -/
@[simp]
theorem mem_admissiblePairs_iff (x y : WallComplement W) :
    (x.val, y.val) ∈ admissiblePairs W ↔ AdmissibleSegment x y := by
  constructor
  · rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    rintro ⟨_, _, h⟩
    exact h
  · exact fun h => ⟨x.notMem, y.notMem, h⟩

/-- Reversing the endpoints preserves admissibility. -/
theorem mem_admissiblePairs_swap {x y : V} :
    (y, x) ∈ admissiblePairs W ↔ (x, y) ∈ admissiblePairs W := by
  simp only [mem_admissiblePairs]
  exact ⟨fun ⟨hy, hx, e⟩ => ⟨hx, hy, e.symm⟩, fun ⟨hx, hy, e⟩ => ⟨hy, hx, e.symm⟩⟩

variable [FiniteDimensional ℝ V]

/-- Admissibility for a finite family of closed walls is open in the pair of endpoints. -/
theorem isOpen_admissiblePairs [Finite ι] (hclosed : ∀ i, IsClosed (W i)) :
    IsOpen (admissiblePairs W) := by
  let U := ⋂ i, (W i)ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => (hclosed i).isOpen_compl
  let T (i : ι) := {p : V × V | ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p.1 p.2 t ∉ W i} ∪
    (fun p : V × V => p.2 - p.1) ⁻¹' ((affineSpan ℝ (W i)).direction : Set V)ᶜ
  have hT (i : ι) : IsOpen (T i) :=
    (hclosed i).isOpen_setOf_lineMap_notMem.union
      ((affineSpan ℝ (W i)).direction.isClosed_of_finiteDimensional.isOpen_compl.preimage
        (continuous_snd.sub continuous_fst))
  have hs := (isClosed_singularSupport W hclosed).isOpen_setOf_lineMap_notMem
  convert ((hU.prod hU).inter (isOpen_iInter_of_finite hT)).inter hs using 1
  ext ⟨x, y⟩
  simp only [mem_admissiblePairs, mem_inter_iff, mem_prod, U, T, mem_iInter, mem_compl_iff,
    mem_union, mem_ofPred_eq, mem_preimage]
  constructor
  · rintro ⟨hx, hy, e⟩
    refine ⟨⟨⟨hx, hy⟩, fun i => ?_⟩, e.regular⟩
    by_cases h : ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ W i
    · exact Or.inr (e.transverse i h)
    · exact Or.inl fun t ht hm => h ⟨t, ht, hm⟩
  · rintro ⟨⟨⟨hx, hy⟩, ht⟩, hr⟩
    refine ⟨hx, hy, ⟨fun i ⟨t, hs, hm⟩ => ?_, hr⟩⟩
    exact (ht i).elim (fun ha => (ha t hs hm).elim) id

omit [FiniteDimensional ℝ V] in
/-- With one endpoint fixed off the walls, a dense set of other endpoints gives
an admissible segment. -/
theorem dense_admissiblePairs_right [Countable ι]
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    {x : V} (hx : ∀ i, x ∉ W i) :
    Dense {z | (x, z) ∈ admissiblePairs W} := by
  apply (dense_common_admissibleSegments (fun _ : Unit => W) (fun _ => hpoly) (fun _ => hdim)
      (x := x) (y := x) (fun _ => hx) (fun _ => hx)).mono
  rintro z ⟨hz, he⟩
  exact mem_admissiblePairs.mpr ⟨hx, hz (), (he ()).1⟩

/-- When both endpoints are free, admissible endpoint pairs are dense. -/
theorem dense_admissiblePairs [Countable ι]
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V) :
    Dense (admissiblePairs W) := by
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_forall fun p => ?_
  have hprod := (dense_setOf_forall_notMem_of_affineSpan_ne_top W fun i =>
    (affineSpan ℝ (W i)).ne_top_of_finrank_direction_add_one_eq (hdim i)).prod
      (dense_univ (X := V))
  have hsub : {x | ∀ i, x ∉ W i} ×ˢ (univ : Set V) ⊆ closure (admissiblePairs W) := by
    rintro ⟨x, y⟩ ⟨hx, _⟩
    exact (continuous_const.prodMk continuous_id).closure_preimage_subset (admissiblePairs W)
      ((dense_admissiblePairs_right hpoly hdim hx) y)
  exact (closure_minimal hsub isClosed_closure) (hprod p)


/-- Vertex lists of length `n + 1` starting off the walls and having admissible segments
between successive vertices. For a singleton list this requires its sole vertex off the walls. -/
def admissibleChains (W : ι → Set V) (n : ℕ) : Set (Fin (n + 1) → V) :=
  Function.eval 0 ⁻¹' (⋂ i, (W i)ᶜ) ∩
    ⋂ i : Fin n, (fun v => (v i.castSucc, v i.succ)) ⁻¹' admissiblePairs W

omit [FiniteDimensional ℝ V] in
/-- The starting point must be allowed and each consecutive pair must be admissible. -/
@[simp]
theorem mem_admissibleChains {n : ℕ} {v : Fin (n + 1) → V} :
    v ∈ admissibleChains W n ↔
      (∀ i, v 0 ∉ W i) ∧ ∀ i : Fin n, (v i.castSucc, v i.succ) ∈ admissiblePairs W := by
  simp [admissibleChains, Function.eval]

variable [Finite ι]

/-- Segment admissibility imposes an open condition on a vertex list. -/
theorem isOpen_admissibleChains (hclosed : ∀ i, IsClosed (W i)) (n : ℕ) :
    IsOpen (admissibleChains W n) := by
  exact ((isOpen_iInter_of_finite fun i => (hclosed i).isOpen_compl).preimage
    (continuous_apply 0)).inter
    (isOpen_iInter_of_finite fun i => (isOpen_admissiblePairs hclosed).preimage
      ((continuous_apply i.castSucc).prodMk (continuous_apply i.succ)))

/-- For polyhedral walls of codimension one, admissible chains with freely varying endpoints
are dense in the space of vertex lists of the same length. -/
theorem dense_admissibleChains
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (n : ℕ) : Dense (admissibleChains W n) := by
  have hedge (i : Fin n) : Dense {v : Fin (n + 1) → V |
      (v i.castSucc, v i.succ) ∈ admissiblePairs W} := by
    let f : (Fin (n + 1) → V) →ₗ[ℝ] V × V :=
      (LinearMap.proj i.castSucc).prod (LinearMap.proj i.succ)
    apply (dense_admissiblePairs hpoly hdim).preimage
      (LinearMap.isOpenMap_of_finiteDimensional f ?_)
    rintro ⟨x, y⟩
    exact ⟨Function.update (fun _ => y) i.castSucc x, by
      simp [f, Function.update_of_ne i.castSucc_lt_succ.ne']⟩
  have hopen := isOpen_admissiblePairs fun j => (hpoly j).isClosed
  have hedgeOpen (i : Fin n) : IsOpen
      ((fun v : Fin (n + 1) → V => (v i.castSucc, v i.succ)) ⁻¹' admissiblePairs W) :=
    hopen.preimage ((continuous_apply i.castSucc).prodMk (continuous_apply i.succ))
  have hstart : Dense (⋂ i, (W i)ᶜ) := by
    convert dense_setOf_forall_notMem_of_affineSpan_ne_top W (fun i =>
      (affineSpan ℝ (W i)).ne_top_of_finrank_direction_add_one_eq (hdim i)) using 1
    ext x
    simp
  exact (hstart.preimage (isOpenMap_eval 0)).inter_of_isOpen_right
    (dense_iInter_of_isOpen hedgeOpen hedge) (isOpen_iInter_of_finite hedgeOpen)

/-- Lists of `n + 1` free interior vertices of admissible paths between `x` and `y`. -/
def admissibleInteriorVertices (W : ι → Set V) (n : ℕ) (x y : V) :
    Set (Fin (n + 1) → V) :=
  (fun v => (x, v 0)) ⁻¹' admissiblePairs W ∩
    (admissibleChains W n ∩ (fun v => (v (Fin.last n), y)) ⁻¹' admissiblePairs W)

omit [FiniteDimensional ℝ V] [Finite ι] in
/-- The interior vertices must give admissible boundary edges and an admissible interior chain. -/
@[simp]
theorem mem_admissibleInteriorVertices {n : ℕ} {x y : V} {v : Fin (n + 1) → V} :
    v ∈ admissibleInteriorVertices W n x y ↔
      (x, v 0) ∈ admissiblePairs W ∧ v ∈ admissibleChains W n ∧
        (v (Fin.last n), y) ∈ admissiblePairs W :=
  (Iff.rfl)

/-- Admissibility between fixed endpoints is open in the interior vertices. -/
theorem isOpen_admissibleInteriorVertices (hclosed : ∀ i, IsClosed (W i)) (n : ℕ) (x y : V) :
    IsOpen (admissibleInteriorVertices W n x y) :=
  ((isOpen_admissiblePairs hclosed).preimage
    (continuous_const.prodMk (continuous_apply 0))).inter
      ((isOpen_admissibleChains hclosed n).inter
        ((isOpen_admissiblePairs hclosed).preimage
          ((continuous_apply (Fin.last n)).prodMk continuous_const)))

/-- With allowed endpoints and at least one free interior vertex, admissible paths are dense
in the space of interior vertex lists. -/
theorem dense_admissibleInteriorVertices
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (n : ℕ) {x y : V} (hx : ∀ i, x ∉ W i) (hy : ∀ i, y ∉ W i) :
    Dense (admissibleInteriorVertices W n x y) := by
  have hopen := isOpen_admissiblePairs fun i => (hpoly i).isClosed
  have hleft := (dense_admissiblePairs_right hpoly hdim hx).preimage
    (isOpenMap_eval (X := fun _ : Fin (n + 1) => V) 0)
  have hright : Dense {v : Fin (n + 1) → V |
      (v (Fin.last n), y) ∈ admissiblePairs W} := by
    simp only [mem_admissiblePairs_swap (x := y)]
    exact (dense_admissiblePairs_right hpoly hdim hy).preimage
      (isOpenMap_eval (X := fun _ : Fin (n + 1) => V) (Fin.last n))
  have hleftOpen : IsOpen ((fun v : Fin (n + 1) → V => (x, v 0)) ⁻¹' admissiblePairs W) :=
    hopen.preimage (continuous_const.prodMk (continuous_apply 0))
  exact Dense.inter_of_isOpen_left hleft
    ((dense_admissibleChains hpoly hdim n).inter_of_isOpen_left hright
      (isOpen_admissibleChains (fun i => (hpoly i).isClosed) n)) hleftOpen

omit [FiniteDimensional ℝ V] [Finite ι] in
/-- Each vertex of an admissible chain lies off the walls. -/
theorem notMem_of_mem_admissibleChains {n : ℕ} {v : Fin (n + 1) → V}
    (hv : v ∈ admissibleChains W n) (j : Fin (n + 1)) (i : ι) : v j ∉ W i := by
  obtain ⟨hstart, hedge⟩ := mem_admissibleChains.mp hv
  refine Fin.cases (hstart i) (fun k => ?_) j
  obtain ⟨_, hk, _⟩ := mem_admissiblePairs.mp (hedge k)
  exact hk i

omit [FiniteDimensional ℝ V] [Finite ι] in
/-- An admissible vertex chain gives a polygonal path with exactly that vertex list. -/
theorem exists_path_of_mem_admissibleChains {n : ℕ} {v : Fin (n + 1) → V}
    (hv : v ∈ admissibleChains W n) :
    ∃ (hx : ∀ i, v 0 ∉ W i) (hy : ∀ i, v (Fin.last n) ∉ W i)
      (p : AdmissiblePLPath (⟨v 0, hx⟩ : WallComplement W) ⟨v (Fin.last n), hy⟩),
      p.vertices.map WallComplement.val = List.ofFn v := by
  let a (j) : WallComplement W := ⟨v j, notMem_of_mem_admissibleChains hv j⟩
  let e (i : Fin n) : a i.castSucc ⟶ a i.succ :=
    PLift.up ((mem_admissiblePairs_iff _ _).mp ((mem_admissibleChains.mp hv).2 i))
  refine ⟨(a 0).notMem, (a (Fin.last n)).notMem, Quiver.Path.ofFn a e, ?_⟩
  rw [Quiver.Path.vertices_ofFn, List.map_ofFn]
  rfl

omit [FiniteDimensional ℝ V] [Finite ι] in
/-- Admissible interior vertices give an admissible polygonal path with the fixed endpoints. -/
theorem exists_path_of_mem_admissibleInteriorVertices {n : ℕ} {v : Fin (n + 1) → V}
    {x y : WallComplement W} (hv : v ∈ admissibleInteriorVertices W n x.val y.val) :
    ∃ p : AdmissiblePLPath x y,
      p.vertices.map WallComplement.val = x.val :: (List.ofFn v).concat y.val := by
  obtain ⟨h₁, hv, h₂⟩ := mem_admissibleInteriorVertices.mp hv
  obtain ⟨ha, hb, p, hp⟩ := exists_path_of_mem_admissibleChains hv
  let e₁ : x ⟶ (⟨v 0, ha⟩ : WallComplement W) := PLift.up ((mem_admissiblePairs_iff _ _).mp h₁)
  let e₂ : (⟨v (Fin.last n), hb⟩ : WallComplement W) ⟶ y :=
    PLift.up ((mem_admissiblePairs_iff _ _).mp h₂)
  refine ⟨(e₁.toPath.comp p).cons e₂, ?_⟩
  simp [hp]


section Countable

variable {J : Type*} [Countable J] {I : J → Type*} [∀ j, Finite (I j)]
  (W : ∀ j, I j → Set V)

/-- For countably many finite closed wall families, the vertex lists admissible for every
family between fixed endpoints form a Gδ set. -/
theorem isGδ_iInter_admissibleInteriorVertices (hclosed : ∀ j i, IsClosed (W j i))
    (n : ℕ) (x y : V) : IsGδ (⋂ j, admissibleInteriorVertices (W j) n x y) :=
  IsGδ.iInter_of_isOpen fun j => isOpen_admissibleInteriorVertices (hclosed j) n x y

/-- With endpoints off every wall and at least one free vertex, paths admissible for every
family in a countable collection of finite polyhedral wall families are dense. -/
theorem dense_iInter_admissibleInteriorVertices
    (hpoly : ∀ j i, IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 = Module.finrank ℝ V)
    (n : ℕ) {x y : V} (hx : ∀ j i, x ∉ W j i) (hy : ∀ j i, y ∉ W j i) :
    Dense (⋂ j, admissibleInteriorVertices (W j) n x y) :=
  dense_iInter_of_isOpen
    (fun j => isOpen_admissibleInteriorVertices (fun i => (hpoly j i).isClosed) n x y)
    (fun j => dense_admissibleInteriorVertices (hpoly j) (hdim j) n (hx j) (hy j))

/-- The common admissible locus for vertex lists with free endpoints is Gδ. -/
theorem isGδ_iInter_admissibleChains (hclosed : ∀ j i, IsClosed (W j i)) (n : ℕ) :
    IsGδ (⋂ j, admissibleChains (W j) n) :=
  IsGδ.iInter_of_isOpen fun j => isOpen_admissibleChains (hclosed j) n

/-- If the endpoints can move as well, the common admissible vertex lists are dense without
requiring an interior vertex. -/
theorem dense_iInter_admissibleChains
    (hpoly : ∀ j i, IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 = Module.finrank ℝ V)
    (n : ℕ) :
    Dense (⋂ j, admissibleChains (W j) n) :=
  dense_iInter_of_isOpen
    (fun j => isOpen_admissibleChains (fun i => (hpoly j i).isClosed) n)
    (fun j => dense_admissibleChains (hpoly j) (hdim j) n)

omit [Finite ι] in
/-- Perturb a loop with at least two edges while fixing its basepoint. The resulting vertex
list gives an admissible loop in each of countably many finite polyhedral wall families. -/
theorem exists_admissible_loops_forall₂_dist_lt
    (hpoly : ∀ j i, IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 = Module.finrank ℝ V)
    {A : ι → Set V} {b x y : WallComplement A} (hb : ∀ j i, b.val ∉ W j i)
    (q : AdmissiblePLPath b x) (e : x ⟶ y) (last : y ⟶ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List V, List.Forall₂ (fun a c => dist a c < ε)
      (((q.cons e).cons last).vertices.map val) l ∧
      ∀ j, ∃ p : AdmissiblePLPath (⟨b.val, hb j⟩ : WallComplement (W j)) ⟨b.val, hb j⟩,
        p.vertices.map val = l := by
  let l := (q.vertices.map val).tail.concat (q.cons e).end.val
  have hl : l.length = (q.vertices.map val).tail.length + 1 := by simp [l]
  let v : Fin _ → V := fun j => l.get (Fin.cast hl.symm j)
  have hv : List.ofFn v = l := (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
  obtain ⟨w, hw, hdist⟩ := (dense_iInter_admissibleInteriorVertices W hpoly hdim _ hb hb
    ).exists_dist_lt v hε
  refine ⟨b.val :: (List.ofFn w).concat b.val, ?_, fun j =>
    exists_path_of_mem_admissibleInteriorVertices (Set.mem_iInter.mp hw j)⟩
  have hvw : List.Forall₂ (fun a c => dist a c < ε) (List.ofFn v) (List.ofFn w) :=
    List.forall₂_ofFn_left_iff.mpr ⟨w, (dist_pi_lt_iff hε).mp hdist, rfl⟩
  have hq : q.vertices.map val = b.val :: (q.vertices.map val).tail :=
    (List.cons_head_tail (by simpa using q.vertices_ne_nil)).symm.trans (by simp)
  have hp : ((q.cons e).cons last).vertices.map val = b.val :: (List.ofFn v).concat b.val := by
    simp only [Quiver.Path.vertices_cons, List.map_concat, hv, l, Quiver.Path.end_cons]
    rw [hq]; simp only [List.tail_cons, List.concat_eq_append, List.cons_append]
  rw [hp]
  simp only [List.concat_eq_append]
  exact .cons (by simpa using hε) (List.rel_append hvw (.cons (by simpa using hε) .nil))

/-- Within any positive entrywise tolerance, a nonempty vertex list can be approximated
by one list admissible simultaneously for countably many finite families of codimension-one
convex polyhedral walls. Both endpoints are free to move. -/
theorem exists_admissibleChains_forall₂_dist_lt
    (hpoly : ∀ j i, IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 = Module.finrank ℝ V)
    {l : List V} (hl : l ≠ []) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (v : Fin (n + 1) → V), (∀ j, v ∈ admissibleChains (W j) n) ∧
      List.Forall₂ (fun a b => dist a b < ε) l (List.ofFn v) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hl).ne'
  let v : Fin (n + 1) → V := fun j => l.get (Fin.cast hn.symm j)
  have hv : List.ofFn v = l := (List.ofFn_congr hn l.get).symm.trans (List.ofFn_get l)
  obtain ⟨w, hw, hd⟩ := (dense_iInter_admissibleChains W hpoly hdim n).exists_dist_lt v hε
  refine ⟨n, w, Set.mem_iInter.mp hw, ?_⟩
  rw [← hv, List.forall₂_ofFn_left_iff]
  exact ⟨w, (dist_pi_lt_iff hε).mp hd, rfl⟩

end Countable

end TauCeti.WallComplement
