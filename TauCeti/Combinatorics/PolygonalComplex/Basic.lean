/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Path.Basic
public import TauCeti.Logic.Equiv.Fin.Rotate
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Polygonal complexes and their vertex links

A polygonal complex is a Serre graph, its one-skeleton, together with a family of faces. Each
face is a polygon whose sides are attached, in cyclic order, to a closed sequence of darts of the
one-skeleton: the `i`-th side of a face ends where its `(i + 1)`-st side starts, cyclically. Loops,
parallel edges and repeated darts along a face are all allowed, so the one-vertex polygons
`a b a⁻¹ b⁻¹` (a torus) and `a a` (a projective plane) are polygonal complexes. Read from its
first corner, the sides of a face are the darts of a closed path in the one-skeleton
(`PolygonalComplex.facePath`).

Distinct occurrences of the same vertex along the faces are kept apart as *corners*
(`PolygonalComplex.Corner`): the corner `(f, i)` of the face `f` sits at the start of its `i`-th
side, between the incoming side `i - 1` and the outgoing side `i`. A corner has two *germs*, darts
starting at its vertex: the reverse of its incoming side and its outgoing side
(`PolygonalComplex.cornerEnds`).

The *link* of a vertex `v` (`PolygonalComplex.vertexLink`) is the Serre graph whose vertices are
the darts starting at `v` and which has one edge, joining its two germs, for every corner at `v`.
Its degrees are counted with darts (`PolygonalComplex.linkDegree`), so that a corner whose two
germs coincide is a loop of the link contributing two. A neighbourhood of `v` in the realization
of the complex is the cone on this link, so it is a disc or a half-disc exactly when the link is
a finite circle or a finite interval (`PolygonalComplex.HasSurfaceLink`).

The degree of a germ `e` in its link counts the face sides traversing `e` or its reverse
(`PolygonalComplex.linkDegree_eq_sideCount_rev_add_sideCount`): every side through the edge of
`e` contributes exactly one corner at `src e` having `e` as a germ. This turns the local surface
condition into the global statement that every edge lies on one or two face sides.

## Main definitions

* `TauCeti.PolygonalComplex`: a Serre graph with faces attached along closed dart sequences.
* `TauCeti.PolygonalComplex.Corner`, `TauCeti.PolygonalComplex.cornerEnds`: corners of faces and
  their two germs.
* `TauCeti.PolygonalComplex.facePath`: the closed path along the sides of a face.
* `TauCeti.PolygonalComplex.vertexLink`: the link of a vertex.
* `TauCeti.PolygonalComplex.linkDegree`: the degree of a germ in its link.
* `TauCeti.PolygonalComplex.sideCount`: the number of face sides traversing a dart.
* `TauCeti.PolygonalComplex.HasSurfaceLink`: the link of a vertex is a finite circle or a finite
  interval.
* `TauCeti.PolygonalComplex.eulerChar`: vertices minus geometric edges plus faces.
* `TauCeti.PolygonalComplex.IsOrientable`: the faces can be oriented so that any two distinct
  side occurrences along the same geometric edge traverse it in opposite directions.

## Main results

* `TauCeti.PolygonalComplex.nonempty_path_cornerVertex`: the corners of a face are joined along its
  sides in the one-skeleton.
* `TauCeti.PolygonalComplex.nonempty_vertexLink_path_of_path`: a map of germs that joins the images
  of the two germs of every corner carries paths in a vertex link to paths in the target link.
* `TauCeti.PolygonalComplex.linkDegree_eq_natCard_sum`: the degree of the germ `e` is the
  `Nat.card` of the face sides traversing `rev e` or `e`.
* `TauCeti.PolygonalComplex.linkDegree_eq_sideCount_rev_add_sideCount`: when finitely many face
  sides traverse `e` or its reverse, the degree of the germ `e` is the number of such sides.
* `TauCeti.PolygonalComplex.isOrientable_iff_forall_outgoing`: orientability in terms of the darts
  of the side occurrences, without geometric edges.

## References

* J. Gallier, D. Xu, *A Guide to the Classification Theorem for Compact Surfaces*, Springer, 2013,
  Chapter 6, Definitions 6.1, 6.2 and 6.4.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §2.1.
-/

public section

universe u v w u' v' w'

namespace TauCeti

/-- A polygonal complex: a Serre graph, the one-skeleton, with a family of faces. The face `f` is a
polygon with `sides f ≥ 1` sides, and its `i`-th side is attached along the dart `side f i`; the
sides of a face form a closed dart sequence, read cyclically. -/
structure PolygonalComplex where
  /-- The one-skeleton. -/
  graph : SerreGraph.{u, v}
  /-- The faces. -/
  Face : Type w
  /-- The number of sides of a face. -/
  sides : Face → ℕ
  /-- Every face has at least one side. -/
  sides_pos : ∀ f, 0 < sides f
  /-- The dart along which the `i`-th side of the face `f` is attached. -/
  side : (f : Face) → Fin (sides f) → graph.E
  /-- Each side of a face ends where the cyclically next side starts. -/
  tgt_side : ∀ f i, graph.tgt (side f i) = graph.src (side f (finRotate (sides f) i))

namespace PolygonalComplex

variable (C : PolygonalComplex.{u, v, w})

/-! ### Corners and their germs -/

/-- The corners of the faces. The corner `⟨f, i⟩` sits at the start of the `i`-th side of the
face `f`; distinct occurrences of a vertex along the faces are distinct corners. Corners are also
the side occurrences of the faces: `⟨f, i⟩` indexes the `i`-th side of `f`. -/
abbrev Corner : Type w := Σ f : C.Face, Fin (C.sides f)

/-- The outgoing side of a corner: the side of its face starting at the corner. -/
def outgoing (c : C.Corner) : C.graph.E := C.side c.1 c.2

/-- The incoming side of a corner: the side of its face ending at the corner. -/
def incoming (c : C.Corner) : C.graph.E := C.side c.1 ((finRotate (C.sides c.1)).symm c.2)

theorem outgoing_def (c : C.Corner) : C.outgoing c = C.side c.1 c.2 := (rfl)

theorem incoming_def (c : C.Corner) :
    C.incoming c = C.side c.1 ((finRotate (C.sides c.1)).symm c.2) := (rfl)

/-- The corner following `c` along its face. -/
def nextCorner (c : C.Corner) : C.Corner := ⟨c.1, finRotate (C.sides c.1) c.2⟩

/-- The corner preceding `c` along its face. -/
def prevCorner (c : C.Corner) : C.Corner := ⟨c.1, (finRotate (C.sides c.1)).symm c.2⟩

theorem nextCorner_def (c : C.Corner) : C.nextCorner c = ⟨c.1, finRotate (C.sides c.1) c.2⟩ :=
  (rfl)

theorem prevCorner_def (c : C.Corner) :
    C.prevCorner c = ⟨c.1, (finRotate (C.sides c.1)).symm c.2⟩ := (rfl)

/-- The corner following `c` lies on the same face. -/
@[simp] theorem nextCorner_fst (c : C.Corner) : (C.nextCorner c).1 = c.1 := (rfl)

/-- The corner preceding `c` lies on the same face. -/
@[simp] theorem prevCorner_fst (c : C.Corner) : (C.prevCorner c).1 = c.1 := (rfl)

@[simp] theorem prevCorner_nextCorner (c : C.Corner) : C.prevCorner (C.nextCorner c) = c :=
  Sigma.ext rfl (heq_of_eq ((finRotate _).symm_apply_apply c.2))

@[simp] theorem nextCorner_prevCorner (c : C.Corner) : C.nextCorner (C.prevCorner c) = c :=
  Sigma.ext rfl (heq_of_eq ((finRotate _).apply_symm_apply c.2))

/-- The incoming side of a corner is the outgoing side of the preceding corner. -/
theorem incoming_eq_outgoing_prevCorner (c : C.Corner) :
    C.incoming c = C.outgoing (C.prevCorner c) := (rfl)

@[simp] theorem incoming_nextCorner (c : C.Corner) :
    C.incoming (C.nextCorner c) = C.outgoing c := by
  rw [incoming_eq_outgoing_prevCorner, prevCorner_nextCorner]

/-- The vertex at which a corner sits. -/
def cornerVertex (c : C.Corner) : C.graph.V := C.graph.src (C.outgoing c)

@[simp] theorem src_outgoing (c : C.Corner) : C.graph.src (C.outgoing c) = C.cornerVertex c :=
  (rfl)

@[simp] theorem tgt_outgoing (c : C.Corner) :
    C.graph.tgt (C.outgoing c) = C.cornerVertex (C.nextCorner c) :=
  C.tgt_side c.1 c.2

@[simp] theorem tgt_incoming (c : C.Corner) : C.graph.tgt (C.incoming c) = C.cornerVertex c := by
  rw [incoming_eq_outgoing_prevCorner, tgt_outgoing, nextCorner_prevCorner]

/-- The corner following the corner at a position `i` of a face, other than its last position, is
at the position `i + 1`. -/
theorem nextCorner_mk_of_add_one_lt {f : C.Face} {i : Fin (C.sides f)}
    (hi : (i : ℕ) + 1 < C.sides f) : C.nextCorner ⟨f, i⟩ = ⟨f, ⟨(i : ℕ) + 1, hi⟩⟩ :=
  Sigma.ext rfl (heq_of_eq (Fin.ext (Fin.coe_finRotate_of_add_one_lt hi)))

/-- Any two corners of a face are joined by a path in the one-skeleton, along the sides of the
face. -/
theorem nonempty_path_cornerVertex (f : C.Face) (i j : Fin (C.sides f)) :
    Nonempty (C.graph.Path (C.cornerVertex ⟨f, i⟩) (C.cornerVertex ⟨f, j⟩)) := by
  have key (k : ℕ) (hk : k < C.sides f) : Nonempty (C.graph.Path
      (C.cornerVertex ⟨f, ⟨0, C.sides_pos f⟩⟩) (C.cornerVertex ⟨f, ⟨k, hk⟩⟩)) := by
    induction k with
    | zero => exact ⟨.nil⟩
    | succ k ih =>
      obtain ⟨P⟩ := ih (by omega)
      exact ⟨P.cons ⟨C.outgoing ⟨f, ⟨k, by omega⟩⟩, rfl,
        by rw [tgt_outgoing, C.nextCorner_mk_of_add_one_lt hk]⟩⟩
  obtain ⟨P⟩ := key i i.isLt
  obtain ⟨Q⟩ := key j j.isLt
  exact ⟨P.reverse.comp Q⟩

/-- A side of a face ends where the side at the cyclically next position starts. -/
theorem tgt_side_eq_src_side {f : C.Face} {i j : Fin (C.sides f)}
    (h : (j : ℕ) = if (i : ℕ) + 1 = C.sides f then 0 else (i : ℕ) + 1) :
    C.graph.tgt (C.side f i) = C.graph.src (C.side f j) := by
  rw [C.tgt_side, Fin.ext (h.trans (Fin.coe_finRotate_eq_ite i).symm)]

/-- The incoming side of the corner at a positive position `j` is the side at position `j - 1`. -/
theorem incoming_mk_of_ne_zero {f : C.Face} {i j : Fin (C.sides f)} (hj : (j : ℕ) ≠ 0)
    (hi : (i : ℕ) = j - 1) : C.incoming ⟨f, j⟩ = C.outgoing ⟨f, i⟩ := by
  have h : finRotate _ i = j := Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; split_ifs <;> omega)
  rw [← h]
  exact C.incoming_nextCorner ⟨f, i⟩

/-- The incoming side of the corner at the position `0` is the last side of its face. -/
theorem incoming_mk_of_eq_zero {f : C.Face} {i j : Fin (C.sides f)} (hj : (j : ℕ) = 0)
    (hi : (i : ℕ) = C.sides f - 1) : C.incoming ⟨f, j⟩ = C.outgoing ⟨f, i⟩ := by
  have h : finRotate _ i = j := Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; split_ifs <;> omega)
  rw [← h]
  exact C.incoming_nextCorner ⟨f, i⟩

/-- The incoming side of the first corner of a face is its last side. -/
theorem incoming_mk_zero (f : C.Face) :
    C.incoming ⟨f, ⟨0, C.sides_pos f⟩⟩ =
      C.side f ⟨C.sides f - 1, Nat.sub_lt (C.sides_pos f) Nat.one_pos⟩ :=
  C.incoming_mk_of_eq_zero rfl rfl

/-- The corner preceding the first corner of a face is its last corner. -/
theorem prevCorner_mk_zero (f : C.Face) :
    C.prevCorner ⟨f, ⟨0, C.sides_pos f⟩⟩ =
      ⟨f, ⟨C.sides f - 1, Nat.sub_lt (C.sides_pos f) Nat.one_pos⟩⟩ := by
  rw [prevCorner_def]
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  have h := Fin.coe_finRotate_eq_ite ((finRotate (C.sides f)).symm ⟨0, C.sides_pos f⟩)
  rw [Equiv.apply_symm_apply] at h
  dsimp only at h ⊢
  split_ifs at h
  omega

/-- The corner preceding the corner at a positive position `j` of a face is at the position
`j - 1`. -/
theorem prevCorner_mk_of_ne_zero {f : C.Face} {i j : Fin (C.sides f)} (hj : (j : ℕ) ≠ 0)
    (hi : (i : ℕ) = j - 1) : C.prevCorner ⟨f, j⟩ = ⟨f, i⟩ := by
  have h : finRotate _ i = j := Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; split_ifs <;> omega)
  rw [← h]
  exact C.prevCorner_nextCorner ⟨f, i⟩

/-- A corner is its own successor exactly on a monogon. -/
@[simp] theorem nextCorner_eq_self_iff {c : C.Corner} : C.nextCorner c = c ↔ C.sides c.1 = 1 := by
  obtain ⟨f, k⟩ := c
  have hk := Fin.coe_finRotate_eq_ite k
  have := k.isLt
  rw [nextCorner_def, Sigma.ext_iff]
  simp only [heq_eq_eq, true_and, Fin.ext_iff]
  split_ifs at hk <;> omega

/-- A corner is its own predecessor exactly on a monogon. -/
@[simp] theorem prevCorner_eq_self_iff {c : C.Corner} : C.prevCorner c = c ↔ C.sides c.1 = 1 := by
  rw [← C.nextCorner_eq_self_iff]
  constructor <;> intro hc
  · conv_lhs => rw [← hc]
    exact C.nextCorner_prevCorner c
  · conv_lhs => rw [← hc]
    exact C.prevCorner_nextCorner c

variable {C} in
/-- Positions along faces with equally many sides advance in step: if `c'` sits at the position of a
corner `c` of a possibly different complex, on a face with as many sides as that of `c`, then the
corner `x` of the face of `c'` at the position of the corner following `c` follows `c'`. -/
theorem eq_nextCorner_of_coe_snd {D : PolygonalComplex.{u', v', w'}} {c : D.Corner}
    {c' x : C.Corner} (hfst : x.1 = c'.1) (hs : C.sides c'.1 = D.sides c.1)
    (hx : (x.2 : ℕ) = (D.nextCorner c).2) (hc' : (c'.2 : ℕ) = c.2) : x = C.nextCorner c' := by
  obtain ⟨g, k⟩ := c'
  obtain ⟨g', k'⟩ := x
  obtain rfl : g' = g := hfst
  rw [nextCorner_def]
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  rw [nextCorner_def] at hx
  have h₁ := Fin.coe_finRotate_eq_ite c.2
  have h₂ := Fin.coe_finRotate_eq_ite k
  dsimp only at hx hc' hs ⊢
  split_ifs at h₁ h₂ <;> omega

/-- A face with a single side is attached along a loop. -/
theorem tgt_side_eq_src_side_of_sides_eq_one {f : C.Face} (hf : C.sides f = 1)
    (i : Fin (C.sides f)) : C.graph.tgt (C.side f i) = C.graph.src (C.side f i) :=
  C.tgt_side_eq_src_side (by split_ifs <;> omega)

/-- The two germs of a corner, both starting at its vertex: the reverse of its incoming side and
its outgoing side. -/
def cornerEnds (c : C.Corner) : C.graph.E × C.graph.E :=
  (C.graph.rev (C.incoming c), C.outgoing c)

@[simp] theorem cornerEnds_fst (c : C.Corner) :
    (C.cornerEnds c).1 = C.graph.rev (C.incoming c) := (rfl)

@[simp] theorem cornerEnds_snd (c : C.Corner) : (C.cornerEnds c).2 = C.outgoing c := (rfl)

/-! ### Face paths -/

-- The sides of a face, read from its first corner, form a closed path.
private theorem exists_path_darts_eq_ofFn_side (f : C.Face) :
    ∃ p : C.graph.Path (C.cornerVertex ⟨f, ⟨0, C.sides_pos f⟩⟩)
        (C.cornerVertex ⟨f, ⟨0, C.sides_pos f⟩⟩),
      SerreGraph.Path.darts C.graph p = List.ofFn (C.side f) := by
  refine SerreGraph.exists_path_darts_eq C.graph _ (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
  rcases i with _ | i
  · simp only [← src_outgoing, outgoing_def]
    simp [C.sides_pos f]
  · simp only [List.length_cons, List.length_map, List.length_ofFn] at h₁
    simp only [List.getElem_cons_succ, List.getElem_append, List.getElem_map, List.getElem_ofFn,
      List.length_map, List.length_ofFn, List.getElem_singleton]
    split_ifs
    · exact C.tgt_side_eq_src_side (by dsimp only; split_ifs <;> lia)
    · rw [← src_outgoing, outgoing_def]
      exact C.tgt_side_eq_src_side (by dsimp only; split_ifs <;> lia)

/-- The boundary path of a face: the closed path at its first corner whose darts are the sides
of the face, in order. -/
noncomputable def facePath (f : C.Face) :
    C.graph.Path (C.cornerVertex ⟨f, ⟨0, C.sides_pos f⟩⟩)
      (C.cornerVertex ⟨f, ⟨0, C.sides_pos f⟩⟩) :=
  (C.exists_path_darts_eq_ofFn_side f).choose

/-- The darts of the boundary path of a face are its sides, in order. -/
@[simp] theorem darts_facePath (f : C.Face) :
    SerreGraph.Path.darts C.graph (C.facePath f) = List.ofFn (C.side f) :=
  (C.exists_path_darts_eq_ofFn_side f).choose_spec

/-- The boundary path of a face has one dart for each side. -/
@[simp] theorem length_facePath (f : C.Face) : (C.facePath f).length = C.sides f := by
  rw [← SerreGraph.Path.length_darts, darts_facePath, List.length_ofFn]

/-! ### Vertex links -/

/-- The link of the vertex `v`. Its vertices are the germs at `v`, the darts starting at `v`, and
it has one geometric edge for each corner at `v`, joining the two germs of that corner. The link
dart `(c, true)` starts at the outgoing side of `c` and its reverse `(c, false)` starts at the
reverse of the incoming side. A corner whose two germs coincide is a loop of the link. The
vertex and dart types are exposed, so that germs and corners are vertices and darts of the link. -/
@[expose] def vertexLink (v : C.graph.V) : SerreGraph.{v, w} where
  V := {e : C.graph.E // C.graph.src e = v}
  E := {c : C.Corner // C.cornerVertex c = v} × Bool
  src d := ⟨cond d.2 (C.cornerEnds d.1.val).2 (C.cornerEnds d.1.val).1, by
    rcases d with ⟨⟨c, rfl⟩, _ | _⟩ <;> simp⟩
  rev d := (d.1, !d.2)
  rev_rev d := by simp
  rev_ne d := by simp [Prod.ext_iff]

@[simp] theorem vertexLink_rev {v : C.graph.V} (d : (C.vertexLink v).E) :
    (C.vertexLink v).rev d = (d.1, !d.2) := (rfl)

/-- The link dart `d` ends where its reverse starts. -/
@[simp] theorem vertexLink_tgt {v : C.graph.V} (d : (C.vertexLink v).E) :
    (C.vertexLink v).tgt d = (C.vertexLink v).src (d.1, !d.2) := (rfl)

@[simp] theorem vertexLink_src_true {v : C.graph.V} (c : {c : C.Corner // C.cornerVertex c = v}) :
    ((C.vertexLink v).src (c, true)).val = C.outgoing c.val := (rfl)

@[simp] theorem vertexLink_src_false {v : C.graph.V}
    (c : {c : C.Corner // C.cornerVertex c = v}) :
    ((C.vertexLink v).src (c, false)).val = C.graph.rev (C.incoming c.val) := (rfl)

/-- In a complex with finitely many faces, each vertex link has finitely many darts. -/
instance [Finite C.Face] (v : C.graph.V) : Finite (C.vertexLink v).E :=
  inferInstanceAs (Finite ({c : C.Corner // C.cornerVertex c = v} × Bool))

/-- In the link of `x`, a corner at `x` joins its outgoing side to the reverse of its incoming
side. -/
theorem nonempty_vertexLink_path {x : C.graph.V} (c : {c : C.Corner // C.cornerVertex c = x})
    {a b : (C.vertexLink x).V} (ha : a.val = C.outgoing c.val)
    (hb : b.val = C.graph.rev (C.incoming c.val)) : Nonempty ((C.vertexLink x).Path a b) :=
  ⟨Quiver.Hom.toPath (⟨(c, true), Subtype.ext ha.symm, Subtype.ext hb.symm⟩ : Quiver.Hom a b)⟩

/-- In the link of `x`, a corner whose outgoing side is a germ at `x` joins that germ to the
reverse of its incoming side. -/
theorem nonempty_vertexLink_path_of_corner {x : C.graph.V} (c : C.Corner)
    {a b : (C.vertexLink x).V} (ha : a.val = C.outgoing c)
    (hb : b.val = C.graph.rev (C.incoming c)) : Nonempty ((C.vertexLink x).Path a b) :=
  C.nonempty_vertexLink_path ⟨c, by rw [← src_outgoing, ← ha]; exact a.property⟩ ha hb

variable {C} in
/-- Let `φ` send the germs of `C` at `v` to germs of `D` at `x`. If, for each corner of `C` at `v`,
the images of its two germs are joined in the link of `x`, then `φ` carries paths in the link of
`v` to paths in the link of `x`. -/
theorem nonempty_vertexLink_path_of_path {D : PolygonalComplex.{u', v', w'}} {v : C.graph.V}
    {x : D.graph.V} (φ : C.graph.E → D.graph.E)
    (hφ : ∀ e, C.graph.src e = v → D.graph.src (φ e) = x)
    (hc : ∀ c : C.Corner, C.cornerVertex c = v → ∀ {a b : (D.vertexLink x).V},
      a.val = φ (C.outgoing c) → b.val = φ (C.graph.rev (C.incoming c)) →
        Nonempty ((D.vertexLink x).Path a b))
    {a b : (C.vertexLink v).V} (P : (C.vertexLink v).Path a b) {a' b' : (D.vertexLink x).V}
    (ha : a'.val = φ a.val) (hb : b'.val = φ b.val) : Nonempty ((D.vertexLink x).Path a' b') := by
  obtain rfl : a' = ⟨φ a.val, hφ a.val a.property⟩ := Subtype.ext ha
  obtain rfl : b' = ⟨φ b.val, hφ b.val b.property⟩ := Subtype.ext hb
  refine SerreGraph.nonempty_path_of_path (Γ := C.vertexLink v) (Δ := D.vertexLink x)
    (fun a => ⟨φ a.val, hφ a.val a.property⟩) (fun e => ?_) P
  obtain ⟨c, _ | _⟩ := e
  · exact (hc c.val c.property rfl rfl).map Quiver.Path.reverse
  · exact hc c.val c.property rfl rfl

/-- The degree of the germ `e` in the link of its source: the `Nat.card` of the link darts
starting at `e`. A corner both of whose germs are `e` contributes two. As with `Nat.card`, this is
`0` when there are infinitely many such darts; it is the ordinary count when `C.Face` is finite. -/
noncomputable def linkDegree (e : C.graph.E) : ℕ :=
  Nat.card {d : (C.vertexLink (C.graph.src e)).E // ((C.vertexLink _).src d).val = e}

theorem linkDegree_def (e : C.graph.E) :
    C.linkDegree e =
      Nat.card {d : (C.vertexLink (C.graph.src e)).E // ((C.vertexLink _).src d).val = e} :=
  (rfl)

/-- The degree of a germ `e` at the vertex `v` is the number of darts of the link of `v` starting
at `e`. -/
theorem linkDegree_eq_card_of_src_eq {e : C.graph.E} {v : C.graph.V} (h : C.graph.src e = v) :
    C.linkDegree e = Nat.card {d : (C.vertexLink v).E // ((C.vertexLink v).src d).val = e} := by
  subst h
  rfl

/-- The number of face sides attached along the dart `e`, as the `Nat.card` of the corners whose
outgoing side is `e`. As with `Nat.card`, this is `0` when there are infinitely many such corners;
it is the ordinary count when `C.Face` is finite. -/
noncomputable def sideCount (e : C.graph.E) : ℕ := Nat.card {c : C.Corner // C.outgoing c = e}

theorem sideCount_def (e : C.graph.E) :
    C.sideCount e = Nat.card {c : C.Corner // C.outgoing c = e} := (rfl)

/-- A dart traversed by finitely many face sides lies on a face side exactly when its side count
is positive. -/
theorem sideCount_pos_iff {e : C.graph.E} [Finite {c : C.Corner // C.outgoing c = e}] :
    0 < C.sideCount e ↔ ∃ c, C.outgoing c = e := by
  rw [sideCount_def, Nat.card_pos_iff]
  simp only [nonempty_subtype, and_iff_left_iff_imp]
  exact fun _ => inferInstance

/-- The link darts starting at the germ `e` are the corners whose outgoing side is `e`, together
with the corners whose incoming side is `rev e`; the latter are the successors of the corners whose
outgoing side is `rev e`. -/
private def linkFiberEquiv (e : C.graph.E) :
    {d : (C.vertexLink (C.graph.src e)).E // ((C.vertexLink _).src d).val = e} ≃
      {c : C.Corner // C.outgoing c = C.graph.rev e} ⊕ {c : C.Corner // C.outgoing c = e} where
  toFun d := match d with
    | ⟨(c, false), h⟩ => .inl ⟨C.prevCorner c.val, by
        rw [← incoming_eq_outgoing_prevCorner, ← C.graph.rev_rev (C.incoming _)]
        exact congrArg C.graph.rev h⟩
    | ⟨(c, true), h⟩ => .inr ⟨c.val, h⟩
  invFun s := match s with
    | .inl c => ⟨(⟨C.nextCorner c.val, by
        rw [← tgt_outgoing, c.property, SerreGraph.tgt_rev]⟩, false), by
        simp [c.property]⟩
    | .inr c => ⟨(⟨c.val, by rw [← src_outgoing, c.property]⟩, true), c.property⟩
  left_inv d := by
    rcases d with ⟨⟨c, _ | _⟩, h⟩ <;> simp
  right_inv s := by
    rcases s with c | c <;> simp

/-- The degree of a germ `e` in its link counts the face sides attached along `rev e` together with
those attached along `e`, finitely many or not: every such side gives exactly one corner at
`src e` having `e` as a germ. -/
theorem linkDegree_eq_natCard_sum (e : C.graph.E) :
    C.linkDegree e = Nat.card ({c : C.Corner // C.outgoing c = C.graph.rev e} ⊕
      {c : C.Corner // C.outgoing c = e}) :=
  Nat.card_congr (C.linkFiberEquiv e)

/-- The degree of a germ `e` in its link is the number of face sides attached along `e` or along
its reverse, when there are finitely many such sides: every such side gives exactly one corner at
`src e` having `e` as a germ. -/
theorem linkDegree_eq_sideCount_rev_add_sideCount (e : C.graph.E)
    [Finite {c : C.Corner // C.outgoing c = C.graph.rev e}]
    [Finite {c : C.Corner // C.outgoing c = e}] :
    C.linkDegree e = C.sideCount (C.graph.rev e) + C.sideCount e := by
  rw [linkDegree_eq_natCard_sum, Nat.card_sum, sideCount_def, sideCount_def]

/-- A germ of nonzero link degree, or its reverse, is attached to a face side. -/
theorem exists_outgoing_of_linkDegree_ne_zero {e : C.graph.E} (h : C.linkDegree e ≠ 0) :
    ∃ c : C.Corner, C.outgoing c = e ∨ C.outgoing c = C.graph.rev e := by
  rw [linkDegree_eq_natCard_sum] at h
  obtain ⟨⟨c, hc⟩ | ⟨c, hc⟩⟩ := (Nat.card_ne_zero.1 h).1
  exacts [⟨c, .inr hc⟩, ⟨c, .inl hc⟩]

/-- A germ and its reverse have the same link degree: both count the face sides along their
common edge. -/
@[simp] theorem linkDegree_rev (e : C.graph.E) :
    C.linkDegree (C.graph.rev e) = C.linkDegree e := by
  rw [linkDegree_eq_natCard_sum, linkDegree_eq_natCard_sum, SerreGraph.rev_rev]
  exact Nat.card_congr (Equiv.sumComm _ _)

/-! ### Surface links -/

/-- The link of `v` is a finite circle or a finite interval: it is finite, nonempty and connected,
and either every germ at `v` has degree two, or exactly two distinct germs have degree one and all
others have degree two. A one-edge circle is a link loop, and a one-edge interval is a single link
edge between two distinct germs. These are exactly the vertices with a disc or half-disc
neighbourhood in the realization; the condition excludes pinched vertices. -/
def HasSurfaceLink (v : C.graph.V) : Prop :=
  Finite (C.vertexLink v).E ∧ (C.vertexLink v).Connected ∧
    ((∀ e, C.graph.src e = v → C.linkDegree e = 2) ∨
      ∃ e₁ e₂, e₁ ≠ e₂ ∧ C.graph.src e₁ = v ∧ C.graph.src e₂ = v ∧ C.linkDegree e₁ = 1 ∧
        C.linkDegree e₂ = 1 ∧ ∀ e, C.graph.src e = v → e ≠ e₁ → e ≠ e₂ → C.linkDegree e = 2)

theorem hasSurfaceLink_iff (v : C.graph.V) :
    C.HasSurfaceLink v ↔ Finite (C.vertexLink v).E ∧ (C.vertexLink v).Connected ∧
      ((∀ e, C.graph.src e = v → C.linkDegree e = 2) ∨
        ∃ e₁ e₂, e₁ ≠ e₂ ∧ C.graph.src e₁ = v ∧ C.graph.src e₂ = v ∧ C.linkDegree e₁ = 1 ∧
          C.linkDegree e₂ = 1 ∧ ∀ e, C.graph.src e = v → e ≠ e₁ → e ≠ e₂ → C.linkDegree e = 2) :=
  Iff.rfl

/-- At a vertex with a surface link every germ has degree one or two. -/
theorem HasSurfaceLink.linkDegree_eq_one_or_two {e : C.graph.E}
    (h : C.HasSurfaceLink (C.graph.src e)) : C.linkDegree e = 1 ∨ C.linkDegree e = 2 := by
  obtain ⟨-, -, hcirc | ⟨e₁, e₂, -, -, -, h₁, h₂, h⟩⟩ := h
  · exact .inr (hcirc e rfl)
  · by_cases he₁ : e = e₁
    · exact .inl (he₁ ▸ h₁)
    by_cases he₂ : e = e₂
    · exact .inl (he₂ ▸ h₂)
    exact .inr (h e rfl he₁ he₂)

/-- At a vertex with a surface link, the germs of degree one are either absent (a circle link) or
exactly two (an interval link). -/
theorem HasSurfaceLink.eq_empty_or_eq_pair {v : C.graph.V} (h : C.HasSurfaceLink v) :
    {e | C.graph.src e = v ∧ C.linkDegree e = 1} = ∅ ∨
      ∃ e₁ e₂, e₁ ≠ e₂ ∧ {e | C.graph.src e = v ∧ C.linkDegree e = 1} = {e₁, e₂} := by
  obtain ⟨-, -, hcirc | ⟨e₁, e₂, hne, hs₁, hs₂, h₁, h₂, h⟩⟩ := h
  · refine .inl (Set.eq_empty_of_forall_notMem fun e ⟨hs, he⟩ => ?_)
    rw [hcirc e hs] at he
    exact absurd he (by decide)
  · refine .inr ⟨e₁, e₂, hne, Set.ext fun e => ⟨fun ⟨hs, he⟩ => ?_, ?_⟩⟩
    · by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      rw [h e hs hmem.1 hmem.2] at he
      exact absurd he (by decide)
    · rintro (rfl | rfl)
      exacts [⟨hs₁, h₁⟩, ⟨hs₂, h₂⟩]

/-! ### Euler characteristic and orientability -/

/-- The Euler characteristic of a polygonal complex: the number of vertices, minus the number of
geometric edges, plus the number of faces. It is meaningful for finite complexes. -/
noncomputable def eulerChar : ℤ := Nat.card C.graph.V - Nat.card C.graph.GeomEdge + Nat.card C.Face

theorem eulerChar_def :
    C.eulerChar = Nat.card C.graph.V - Nat.card C.graph.GeomEdge + Nat.card C.Face := (rfl)

/-- The dart traversed by the side occurrence `c` once the face of `c` is given the orientation
`σ`: the attaching dart if `σ` keeps the face orientation, its reverse otherwise. Reversing a face
reverses each of its sides. -/
def orientedSide (σ : C.Face → Bool) (c : C.Corner) : C.graph.E :=
  cond (σ c.1) (C.outgoing c) (C.graph.rev (C.outgoing c))

@[simp] theorem orientedSide_of_eq_true {σ : C.Face → Bool} {c : C.Corner} (h : σ c.1 = true) :
    C.orientedSide σ c = C.outgoing c := by
  simp [orientedSide, h]

@[simp] theorem orientedSide_of_eq_false {σ : C.Face → Bool} {c : C.Corner} (h : σ c.1 = false) :
    C.orientedSide σ c = C.graph.rev (C.outgoing c) := by
  simp [orientedSide, h]

/-- A polygonal complex is orientable when its faces can be oriented so that any two distinct
side occurrences along the same geometric edge traverse it in opposite directions. -/
def IsOrientable : Prop :=
  ∃ σ : C.Face → Bool, ∀ c c' : C.Corner, c ≠ c' →
    C.graph.toGeomEdge (C.outgoing c) = C.graph.toGeomEdge (C.outgoing c') →
      C.orientedSide σ c' = C.graph.rev (C.orientedSide σ c)

theorem isOrientable_iff : C.IsOrientable ↔ ∃ σ : C.Face → Bool, ∀ c c' : C.Corner, c ≠ c' →
    C.graph.toGeomEdge (C.outgoing c) = C.graph.toGeomEdge (C.outgoing c') →
      C.orientedSide σ c' = C.graph.rev (C.orientedSide σ c) :=
  Iff.rfl

/-- Two side occurrences are traversed in opposite directions, for the face orientations `σ`,
exactly when either their faces are oriented alike and their darts are mutually reverse, or their
faces are oriented differently and their darts agree. -/
theorem orientedSide_eq_rev_orientedSide_iff (σ : C.Face → Bool) (c c' : C.Corner) :
    C.orientedSide σ c' = C.graph.rev (C.orientedSide σ c) ↔
      (σ c.1 = σ c'.1 ∧ C.outgoing c' = C.graph.rev (C.outgoing c)) ∨
        (σ c.1 ≠ σ c'.1 ∧ C.outgoing c' = C.outgoing c) := by
  cases h : σ c.1 <;> cases h' : σ c'.1 <;>
    simp [orientedSide, h, h', C.graph.rev_injective.eq_iff,
      ← C.graph.rev_injective.eq_iff (a := C.graph.rev (C.outgoing c'))]

/-- A polygonal complex is orientable exactly when its faces can be oriented so that two distinct
side occurrences along the same dart lie on faces oriented differently, and two side occurrences
along mutually reverse darts lie on faces oriented alike. -/
theorem isOrientable_iff_forall_outgoing :
    C.IsOrientable ↔ ∃ σ : C.Face → Bool, ∀ c c' : C.Corner, c ≠ c' →
      (C.outgoing c' = C.outgoing c → σ c.1 ≠ σ c'.1) ∧
        (C.outgoing c' = C.graph.rev (C.outgoing c) → σ c.1 = σ c'.1) := by
  refine exists_congr fun σ => forall₃_congr fun c c' _ => ?_
  rw [SerreGraph.toGeomEdge_eq_toGeomEdge_iff, orientedSide_eq_rev_orientedSide_iff]
  have := C.graph.rev_ne (C.outgoing c)
  grind

end PolygonalComplex

end TauCeti
