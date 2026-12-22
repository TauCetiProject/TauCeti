/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Quotient
public import TauCeti.GroupTheory.GroupAction.Hom
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Combinatorics.Graph.Serre.Between

/-!
# Group actions on trees

A `G`-tree is a Serre tree with an action of `G` by graph automorphisms without inversions: no
element maps a dart to its reverse. This file sets up the vocabulary of Bass–Serre theory for
such actions.

* The quotient graph `T / G` of a `G`-tree (`GTree.quotient`) has the orbits of vertices and
  of darts as its vertices and darts; it is connected, and the projection `GTree.quotientMap`
  onto it is surjective with the orbits as fibres. It has finitely many vertices (darts) as soon
  as a finite set of vertices (darts) meets every orbit.
* An element is *elliptic* when it fixes a vertex and *hyperbolic* otherwise; a subgroup is
  elliptic when it fixes a vertex. The stabilizer of a dart fixes a dart of a `G`-tree `T'` as
  soon as an equivariant map to `T'` sends the ends of the dart to distinct vertices
  (`GTree.exists_stabilizer_le_of_apply_ne`). The vertices fixed by an element or a subgroup form
  a convex set, an elliptic subgroup fixes a vertex of every nonempty convex set of vertices it
  preserves, and a `G`-set whose point stabilizers are elliptic maps equivariantly to the
  vertices. An element is elliptic exactly when its translation length `ℓ(g) = min_v d(v, g v)`
  vanishes. Translation length is invariant under conjugation and inversion, it does not increase
  along an equivariant map that does not increase distances, and equivariantly isomorphic trees
  have the same translation lengths. A vertex `x` is moved by
  exactly `ℓ(g)` if and only if the reduced path from `x` to `g • x` is followed by its translate
  under `g` without backtracking; the translates of the path by the powers of `g` then line up
  into a reduced path, so `d(x, gⁿ x) = n d(x, g x)`, and `g` is hyperbolic as soon as it moves
  `x`. In particular an element of finite order is elliptic. The action maps convex sets of
  vertices to convex sets and commutes with convex hulls; the segment from `x` to `(g h) x` lies
  in the union of `[x, g x]` and `g [x, h x]`.
* A `G`-tree is *minimal* when no nonempty convex `G`-invariant proper set of vertices exists,
  and it is *relative* to families `𝒜` and `ℋ` of subgroups when its dart stabilizers lie in `𝒜`
  and every member of `ℋ` is elliptic.
* A `G`-tree `T` *dominates* `T'` when there is a `G`-equivariant map from the vertices of `T`
  to those of `T'`. Since the targets are trees, such a map extends to an equivariant continuous
  map of geometric realizations sending each edge to a geodesic segment, and an element fixing a
  point of an edge fixes the edge because there are no inversions. By `GTree.dominates_iff`,
  `T` dominates `T'` exactly when every vertex stabilizer of `T` is elliptic in `T'`. Two
  `G`-trees lie in the same deformation space when each dominates the other.
* A `G`-tree `T` is *elliptic with respect to* `T'` when every dart stabilizer of `T` is elliptic
  in `T'`. This holds when `T` dominates `T'`, and then also with respect to every tree that `T'`
  dominates.

A `G`-tree has at most one vertex exactly when it has no darts. Such a tree is minimal and relative
to all families of subgroups, every subgroup is elliptic in it, and it is dominated by every
`G`-tree; it dominates exactly the `G`-trees in which `G` fixes a vertex, and it is elliptic with
respect to every `G`-tree. The one-vertex `G`-tree is such a tree. In a `G`-tree with trivial vertex
stabilizers only the trivial subgroup is elliptic, so such a tree is relative to every family
containing the trivial subgroup and every family of trivial subgroups. The line, a `G`-tree for the
infinite cyclic group, is in `TauCeti.GroupTheory.GTree.Line`, and the axis of a hyperbolic element
is in `TauCeti.GroupTheory.GTree.Axis`. The automorphism of the segment exchanging its vertices
inverts its edge (`TauCeti.SerreGraph.segmentSwap_smul`); more generally, no element of a `G`-tree
exchanges the endpoints of a dart.

## Main declarations

* `TauCeti.GTree`: a Serre tree with an action of `G` without inversions.
* `TauCeti.GTree.quotient`, `TauCeti.GTree.quotientMap`: the quotient graph and the projection
  onto it.
* `TauCeti.GTree.IsElliptic`, `TauCeti.GTree.IsHyperbolic`,
  `TauCeti.GTree.IsEllipticSubgroup`: elliptic and hyperbolic elements, elliptic subgroups.
* `TauCeti.GTree.translationLength`: the translation length of an element.
* `TauCeti.GTree.isHyperbolic_of_isReduced`: a criterion for hyperbolicity, with the vertices
  moved by the translation length (`TauCeti.GTree.dist_smul_eq_translationLength_of_isReduced`,
  `TauCeti.GTree.smul_ne_rev_of_dist_smul_eq_translationLength`).
* `TauCeti.GTree.isElliptic_of_isOfFinOrder`: an element of finite order is elliptic.
* `TauCeti.GTree.IsMinimal`, `TauCeti.GTree.IsRelative`: minimal and relative trees.
* `TauCeti.GTree.incidentSubgroups`: the stabilizers of the darts at a vertex and the
  intersections of its stabilizer with the conjugates of the members of a family `ℋ`.
* `TauCeti.GTree.Dominates`, `TauCeti.GTree.SameDeformationSpace`: domination and deformation
  spaces, with `TauCeti.GTree.dominates_iff`.
* `TauCeti.GTree.IsEllipticWith`: ellipticity of one tree with respect to another.
* `TauCeti.GTree.point`: the one-vertex tree.

## References

* J.-P. Serre, *Trees*, Chapter I, §3.1 and §6.
* V. Guirardel and G. Levitt, *JSJ decompositions of groups*, Astérisque 395 (2017), §1.1,
  Definition 2.1, §2.2 and Definitions 4.3–4.5.
-/

public section

universe u v u' v' u'' v'' w

namespace TauCeti

open SerreGraph _root_.MulAction

/-- A `G`-tree: a Serre tree with an action of `G` by graph automorphisms without inversions. -/
structure GTree (G : Type w) [Group G] extends SerreGraph.{u, v} where
  /-- The underlying graph is a tree. -/
  isTree : toSerreGraph.IsTree
  /-- The action, as a homomorphism to the automorphism group of the tree. -/
  action : G →* toSerreGraph.Aut
  /-- No element maps a dart to its reverse. -/
  action_smul_ne_rev : ∀ (g : G) (e : E), (action g).equivE e ≠ rev e

namespace GTree

section

variable {G : Type w} [Group G]

section Basic

variable (T : GTree.{u, v} G)

/-- `G` acts on the vertices of a `G`-tree. -/
instance : MulAction G T.V := MulAction.compHom T.V T.action

/-- `G` acts on the darts of a `G`-tree. -/
instance : MulAction G T.E := MulAction.compHom T.E T.action

theorem smul_vertex_def (g : G) (v : T.V) : g • v = T.action g • v := (rfl)

theorem smul_dart_def (g : G) (e : T.E) : g • e = T.action g • e := (rfl)

theorem action_toHom_mapV (g : G) (v : T.V) : (T.action g).toHom.mapV v = g • v := (rfl)

theorem action_toHom_mapE (g : G) (e : T.E) : (T.action g).toHom.mapE e = g • e := (rfl)

@[simp] theorem src_smul (g : G) (e : T.E) : T.src (g • e) = g • T.src e :=
  Aut.src_smul (T.action g) e

@[simp] theorem rev_smul (g : G) (e : T.E) : T.rev (g • e) = g • T.rev e :=
  Aut.rev_smul (T.action g) e

@[simp] theorem tgt_smul (g : G) (e : T.E) : T.tgt (g • e) = g • T.tgt e :=
  Aut.tgt_smul (T.action g) e

/-- The action has no inversions. -/
theorem smul_ne_rev (g : G) (e : T.E) : g • e ≠ T.rev e :=
  T.action_smul_ne_rev g e

/-- The action preserves distances. -/
@[simp] theorem dist_smul (g : G) (a b : T.V) : T.dist (g • a) (g • b) = T.dist a b :=
  Aut.dist_smul (T.action g) a b

/-- The underlying graph of a `G`-tree is preconnected. -/
theorem preconnected : T.Preconnected :=
  (T.connected_iff.1 (SerreGraph.IsTree.connected _ T.isTree)).2

/-- Any two vertices of a `G`-tree are joined by a path. -/
theorem nonempty_path (a b : T.V) : Nonempty (T.Path a b) :=
  T.isTree.nonempty_path a b

/-- The underlying graph of a `G`-tree is acyclic. -/
@[simp] theorem isAcyclic : T.IsAcyclic :=
  T.isTree.isAcyclic

/-! ### The quotient graph -/

section Quotient

/-- The quotient graph `T / G` of a `G`-tree. -/
abbrev quotient : SerreGraph.{u, v} :=
  T.toSerreGraph.quotient T.action T.smul_ne_rev

/-- The projection of a `G`-tree to its quotient graph. -/
abbrev quotientMap : T.toSerreGraph.Hom T.quotient :=
  T.toSerreGraph.quotientMap T.action T.smul_ne_rev

/-- Every vertex of the quotient graph is the image of a vertex of the tree. -/
theorem quotientMap_mapV_surjective : Function.Surjective T.quotientMap.mapV :=
  SerreGraph.quotientMap_mapV_surjective _ _ _

/-- Every dart of the quotient graph is the image of a dart of the tree. -/
theorem quotientMap_mapE_surjective : Function.Surjective T.quotientMap.mapE :=
  SerreGraph.quotientMap_mapE_surjective _ _ _

/-- The quotient graph of a `G`-tree is connected. -/
theorem quotient_connected : T.quotient.Connected :=
  SerreGraph.quotient_connected T.isTree.connected

variable {T}

/-- Two vertices of a `G`-tree have the same image in the quotient graph exactly when they are in
the same orbit. -/
theorem quotientMap_mapV_eq_iff {a b : T.V} :
    T.quotientMap.mapV a = T.quotientMap.mapV b ↔ ∃ g : G, g • a = b :=
  SerreGraph.quotientMap_mapV_eq_iff

/-- Two darts of a `G`-tree have the same image in the quotient graph exactly when they are in
the same orbit. -/
theorem quotientMap_mapE_eq_iff {e f : T.E} :
    T.quotientMap.mapE e = T.quotientMap.mapE f ↔ ∃ g : G, g • e = f :=
  SerreGraph.quotientMap_mapE_eq_iff

/-- A vertex of a `G`-tree and its translates have the same image in the quotient graph. -/
@[simp] theorem quotientMap_mapV_smul (g : G) (a : T.V) :
    T.quotientMap.mapV (g • a) = T.quotientMap.mapV a :=
  SerreGraph.quotientMap_mapV_smul g a

/-- A dart of a `G`-tree and its translates have the same image in the quotient graph. -/
@[simp] theorem quotientMap_mapE_smul (g : G) (e : T.E) :
    T.quotientMap.mapE (g • e) = T.quotientMap.mapE e :=
  SerreGraph.quotientMap_mapE_smul g e

/-- If a finite set of vertices meets every orbit, the quotient graph has finitely many
vertices. -/
theorem finite_quotient_V_of_forall_exists_smul_mem {K : Set T.V} (hK : K.Finite)
    (h : ∀ v : T.V, ∃ g : G, g • v ∈ K) : Finite T.quotient.V := by
  have := hK.to_subtype
  refine Finite.of_surjective (fun k : K => T.quotientMap.mapV k) fun b => ?_
  obtain ⟨v, rfl⟩ := T.quotientMap_mapV_surjective b
  obtain ⟨g, hg⟩ := h v
  exact ⟨⟨g • v, hg⟩, quotientMap_mapV_smul g v⟩

/-- If a finite set of darts meets every orbit, the quotient graph has finitely many darts. -/
theorem finite_quotient_E_of_forall_exists_smul_mem {K : Set T.E} (hK : K.Finite)
    (h : ∀ e : T.E, ∃ g : G, g • e ∈ K) : Finite T.quotient.E := by
  have := hK.to_subtype
  refine Finite.of_surjective (fun k : K => T.quotientMap.mapE k) fun b => ?_
  obtain ⟨e, rfl⟩ := T.quotientMap_mapE_surjective b
  obtain ⟨g, hg⟩ := h e
  exact ⟨⟨g • e, hg⟩, quotientMap_mapE_smul g e⟩

end Quotient

section Translate

variable {T}

/-- The translate of a path by an element of the group: the path through the translates of its
darts. -/
def smulPath (g : G) {a b : T.V} (p : T.Path a b) : T.Path (g • a) (g • b) :=
  (T.action g).smulPath p

/-- The translate of a path by `g` is its translate by the automorphism by which `g` acts. -/
theorem smulPath_def (g : G) {a b : T.V} (p : T.Path a b) :
    smulPath g p = (T.action g).smulPath p := (rfl)

/-- The translate of the empty path is empty. -/
@[simp] theorem smulPath_nil (g : G) (a : T.V) :
    smulPath g (Quiver.Path.nil : T.Path a a) = Quiver.Path.nil :=
  Aut.smulPath_nil (T.action g) a

/-- The translate of a path extended by a dart is the translate extended by the translated
dart. -/
@[simp] theorem smulPath_cons (g : G) {a b c : T.V} (p : T.Path a b) (e : Quiver.Hom b c) :
    smulPath g (p.cons e) =
      (smulPath g p).cons ⟨g • e.val, by rw [src_smul, e.property.1], by rw [tgt_smul,
          e.property.2]⟩ :=
  Aut.smulPath_cons (T.action g) p e

/-- The translate of a one-dart path is the one-dart path through the translated dart. -/
@[simp] theorem smulPath_toPath (g : G) {a b : T.V} (e : Quiver.Hom a b) :
    smulPath g e.toPath =
      Quiver.Hom.toPath (⟨g • e.val, by rw [src_smul, e.property.1], by rw [tgt_smul,
          e.property.2]⟩ :
        Quiver.Hom (g • a) (g • b)) :=
  Aut.smulPath_toPath (T.action g) e

/-- The translate of a concatenation is the concatenation of the translates. -/
@[simp] theorem smulPath_comp (g : G) {a b c : T.V} (p : T.Path a b) (q : T.Path b c) :
    smulPath g (p.comp q) = (smulPath g p).comp (smulPath g q) :=
  Aut.smulPath_comp (T.action g) p q

/-- The translate of a reversed path is the reverse of the translate. -/
@[simp] theorem smulPath_reverse (g : G) {a b : T.V} (p : T.Path a b) :
    smulPath g p.reverse = (smulPath g p).reverse :=
  Aut.smulPath_reverse (T.action g) p

/-- The translate of a path passes through the translates of its vertices. -/
@[simp] theorem vertices_smulPath (g : G) {a b : T.V} (p : T.Path a b) :
    (smulPath g p).vertices = p.vertices.map (g • ·) :=
  Aut.vertices_smulPath (T.action g) p

/-- The identity translates every path to itself. -/
theorem one_smulPath {a b : T.V} (p : T.Path a b) :
    smulPath (1 : G) p = p.cast (one_smul G a).symm (one_smul G b).symm := by
  rw [Quiver.Path.eq_cast_iff_heq]
  exact (congr_arg_heq (fun φ : T.Aut => φ.smulPath p) (map_one T.action)).trans
    (heq_of_eq (Aut.one_smulPath p))

/-- Translating by a product is translating by each factor in turn. -/
theorem mul_smulPath (g h : G) {a b : T.V} (p : T.Path a b) :
    smulPath (g * h) p = (smulPath g (smulPath h p)).cast (mul_smul g h a).symm
      (mul_smul g h b).symm := by
  rw [Quiver.Path.eq_cast_iff_heq]
  exact (congr_arg_heq (fun φ : T.Aut => φ.smulPath p) (map_mul T.action g h)).trans
    (heq_of_eq (Aut.mul_smulPath _ _ p))

/-- The translate of a path traverses the translates of its darts. -/
@[simp] theorem darts_smulPath (g : G) {a b : T.V} (p : T.Path a b) :
    Path.darts T.toSerreGraph (smulPath g p) = (Path.darts T.toSerreGraph p).map (g • ·) :=
  Aut.darts_smulPath (T.action g) p

/-- The translate of a path is reduced exactly when the path is. -/
@[simp] theorem isReduced_smulPath (g : G) {a b : T.V} (p : T.Path a b) :
    Path.IsReduced T.toSerreGraph (smulPath g p) ↔ Path.IsReduced T.toSerreGraph p :=
  Aut.isReduced_smulPath (T.action g) p

/-- The translate of a path has the same length as the path. -/
@[simp] theorem length_smulPath (g : G) {a b : T.V} (p : T.Path a b) :
    (smulPath g p).length = p.length :=
  Aut.length_smulPath (T.action g) p

end Translate

/-- The `n`-th power of an element moves a vertex by at most `n` times as much as the element. -/
theorem dist_pow_smul_le (g : G) (v : T.V) (n : ℕ) :
    T.dist v (g ^ n • v) ≤ n * T.dist v (g • v) := by
  rw [smul_vertex_def, smul_vertex_def, map_pow]
  exact Aut.dist_pow_smul_le (T.action g) (T.nonempty_path _ _) n

/-- The `n`-th power of an element moves a vertex by at most `|n|` times as much as the
element. -/
theorem dist_zpow_smul_le (g : G) (v : T.V) (n : ℤ) :
    T.dist v (g ^ n • v) ≤ n.natAbs * T.dist v (g • v) := by
  rw [smul_vertex_def, smul_vertex_def, map_zpow]
  exact Aut.dist_zpow_smul_le (T.action g) (T.nonempty_path _ _) n

/-- A vertex `v` is moved by at most the displacement of another vertex `a` plus twice the
distance between them. -/
theorem dist_smul_le_dist_smul_add_two_mul_dist (g : G) (a v : T.V) :
    T.dist v (g • v) ≤ T.dist a (g • a) + 2 * T.dist v a := by
  have h₁ := dist_triangle (T.nonempty_path v a) (T.nonempty_path a (g • v))
  have h₂ := dist_triangle (T.nonempty_path a (g • a)) (T.nonempty_path (g • a) (g • v))
  rw [dist_smul, dist_comm a v] at h₂
  omega

instance : Nonempty T.V := ((connected_iff _).mp (IsTree.connected _ T.isTree)).1

/-- No element exchanges the endpoints of a dart. -/
theorem smul_tgt_ne_src_of_smul_src_eq_tgt {g : G} {e : T.E} (h : g • T.src e = T.tgt e) :
    g • T.tgt e ≠ T.src e := by
  intro h'
  let x : Quiver.Hom (T.tgt e) (T.src e) := ⟨g • e, by rw [src_smul, h], by rw [tgt_smul, h']⟩
  let y : Quiver.Hom (T.tgt e) (T.src e) := ⟨T.rev e, T.src_rev e, T.tgt_rev e⟩
  have hxy := congrArg (Path.darts T.toSerreGraph)
    ((IsTree.isAcyclic _ T.isTree).eq_of_isReduced (Path.isReduced_toPath _ x)
      (Path.isReduced_toPath _ y))
  simp only [Path.darts_toPath, List.cons.injEq, and_true, x, y] at hxy
  exact T.smul_ne_rev g e hxy

end Basic

/-! ### Elliptic and hyperbolic elements -/

section Elliptic

variable (T : GTree.{u, v} G)

/-- An element is elliptic when it fixes a vertex. -/
def IsElliptic (g : G) : Prop :=
  ∃ v : T.V, g • v = v

/-- An element is hyperbolic when it fixes no vertex. -/
def IsHyperbolic (g : G) : Prop :=
  ¬T.IsElliptic g

/-- A subgroup is elliptic when it fixes a vertex. -/
def IsEllipticSubgroup (H : Subgroup G) : Prop :=
  ∃ v : T.V, H ≤ stabilizer G v

@[simp] theorem isElliptic_one : T.IsElliptic 1 :=
  ⟨Classical.arbitrary T.V, one_smul G _⟩

@[simp] theorem isEllipticSubgroup_bot : T.IsEllipticSubgroup ⊥ :=
  ⟨Classical.arbitrary T.V, bot_le⟩

/-- Vertex stabilizers are elliptic. -/
theorem isEllipticSubgroup_stabilizer (v : T.V) : T.IsEllipticSubgroup (stabilizer G v) :=
  ⟨v, le_rfl⟩

/-- The stabilizer of a dart fixes its source. -/
theorem stabilizer_dart_le_stabilizer_src (e : T.E) :
    stabilizer G e ≤ stabilizer G (T.src e) := fun g hg => by
  rw [mem_stabilizer_iff] at hg ⊢
  rw [← src_smul, hg]

/-- The stabilizer of a dart fixes its target. -/
theorem stabilizer_dart_le_stabilizer_tgt (e : T.E) :
    stabilizer G e ≤ stabilizer G (T.tgt e) := fun g hg => by
  rw [mem_stabilizer_iff] at hg ⊢
  rw [← tgt_smul, hg]

/-- Dart stabilizers are elliptic. -/
theorem isEllipticSubgroup_stabilizer_dart (e : T.E) : T.IsEllipticSubgroup (stabilizer G e) :=
  ⟨T.src e, T.stabilizer_dart_le_stabilizer_src e⟩

variable {T}

theorem isElliptic_iff {g : G} : T.IsElliptic g ↔ ∃ v : T.V, g • v = v := Iff.rfl

theorem isHyperbolic_iff {g : G} : T.IsHyperbolic g ↔ ∀ v : T.V, g • v ≠ v := not_exists

theorem not_isHyperbolic_iff {g : G} : ¬T.IsHyperbolic g ↔ T.IsElliptic g := not_not

theorem isEllipticSubgroup_iff {H : Subgroup G} :
    T.IsEllipticSubgroup H ↔ ∃ v : T.V, H ≤ stabilizer G v := Iff.rfl

/-- A subgroup is elliptic exactly when some vertex is fixed by each of its elements. -/
theorem isEllipticSubgroup_iff_forall {H : Subgroup G} :
    T.IsEllipticSubgroup H ↔ ∃ v : T.V, ∀ h ∈ H, h • v = v := by
  simp only [isEllipticSubgroup_iff, IsMemLE.le_iff_mem_imp_mem, mem_stabilizer_iff]

/-- An elliptic subgroup fixes a vertex of every nonempty convex set of vertices which it
preserves: the vertex of the set nearest to a fixed vertex. -/
theorem IsEllipticSubgroup.exists_fixed_mem_of_isConvex {H : Subgroup G}
    (hH : T.IsEllipticSubgroup H) {C : Set T.V} (hC : T.IsConvex C) (hne : C.Nonempty)
    (hinv : ∀ h ∈ H, ∀ x ∈ C, h • x ∈ C) : ∃ x ∈ C, ∀ h ∈ H, h • x = x := by
  -- Let `a` be a vertex of `C` nearest to a vertex `v` fixed by `H`, and `h ∈ H`. Then `a` lies
  -- between `v` and `h • a`, which is as near to `v` as `a`; so `h • a = a`.
  obtain ⟨v, hv⟩ := isEllipticSubgroup_iff_forall.mp hH
  obtain ⟨a, ha, hmin⟩ := exists_forall_dist_le hne v
  refine ⟨a, ha, fun h hh => ?_⟩
  have hb := (hC.isBetween_of_forall_dist_le ha (fun b hb _ => hmin b hb) (hinv h hh a ha)
    (T.nonempty_path _ _) (T.nonempty_path _ _)).dist_add_dist
  have hdist := T.dist_smul h v a
  rw [hv h hh] at hdist
  exact ((dist_eq_zero_iff (T.nonempty_path _ _)).mp (by lia)).symm

/-- A `G`-set whose point stabilizers are elliptic in `T` has an equivariant map to the vertices
of `T`. -/
theorem nonempty_mulActionHom_of_isEllipticSubgroup_stabilizer {X : Type*} [MulAction G X]
    (hX : ∀ x : X, T.IsEllipticSubgroup (stabilizer G x)) : Nonempty (X →[G] T.V) :=
  MulAction.nonempty_mulActionHom_iff.mpr fun x => isEllipticSubgroup_iff.mp (hX x)

@[simp] theorem isElliptic_inv_iff {g : G} : T.IsElliptic g⁻¹ ↔ T.IsElliptic g :=
  exists_congr fun v => by rw [inv_smul_eq_iff, eq_comm]

/-- Conjugate elements are elliptic together. -/
@[simp] theorem isElliptic_conj_iff {g h : G} : T.IsElliptic (h * g * h⁻¹) ↔ T.IsElliptic g := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨h⁻¹ • v, ?_⟩
    calc g • h⁻¹ • v = h⁻¹ • (h * g * h⁻¹) • v := by simp only [mul_smul, inv_smul_smul]
      _ = h⁻¹ • v := by rw [hv]
  · rintro ⟨v, hv⟩
    exact ⟨h • v, by rw [mul_smul, mul_smul, inv_smul_smul, hv]⟩

@[simp] theorem isHyperbolic_inv_iff {g : G} : T.IsHyperbolic g⁻¹ ↔ T.IsHyperbolic g :=
  not_congr isElliptic_inv_iff

@[simp] theorem isHyperbolic_conj_iff {g h : G} :
    T.IsHyperbolic (h * g * h⁻¹) ↔ T.IsHyperbolic g :=
  not_congr isElliptic_conj_iff

/-- A hyperbolic element is not the identity. -/
theorem IsHyperbolic.ne_one {g : G} (hg : T.IsHyperbolic g) : g ≠ 1 := by
  rintro rfl
  exact hg (isElliptic_one T)

/-- The cyclic subgroup of an element is elliptic exactly when the element is. -/
@[simp] theorem isEllipticSubgroup_zpowers_iff {g : G} :
    T.IsEllipticSubgroup (Subgroup.zpowers g) ↔ T.IsElliptic g := by
  simp only [isEllipticSubgroup_iff, Subgroup.zpowers_le, mem_stabilizer_iff, isElliptic_iff]

/-- The integer powers of an elliptic element are elliptic. -/
theorem IsElliptic.zpow {g : G} (hg : T.IsElliptic g) (n : ℤ) : T.IsElliptic (g ^ n) := by
  obtain ⟨v, hv⟩ := isEllipticSubgroup_zpowers_iff.mpr hg
  exact ⟨v, hv (Subgroup.zpow_mem_zpowers g n)⟩

/-- The natural powers of an elliptic element are elliptic. -/
theorem IsElliptic.pow {g : G} (hg : T.IsElliptic g) (n : ℕ) : T.IsElliptic (g ^ n) := by
  simpa only [zpow_natCast] using hg.zpow n

/-- Elements of an elliptic subgroup are elliptic. -/
theorem IsEllipticSubgroup.isElliptic {H : Subgroup G} (hH : T.IsEllipticSubgroup H) {g : G}
    (hg : g ∈ H) : T.IsElliptic g := by
  obtain ⟨v, hv⟩ := hH
  exact ⟨v, hv hg⟩

/-- Subgroups of elliptic subgroups are elliptic. -/
theorem IsEllipticSubgroup.mono {H K : Subgroup G} (hH : T.IsEllipticSubgroup H) (hKH : K ≤ H) :
    T.IsEllipticSubgroup K := by
  obtain ⟨v, hv⟩ := hH
  exact ⟨v, hKH.trans hv⟩

/-- A dart and its reverse have the same stabilizer. -/
@[simp] theorem stabilizer_rev (e : T.E) : stabilizer G (T.rev e) = stabilizer G e := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← rev_smul, T.rev_injective.eq_iff]

/-- The elements fixing two distinct vertices `v` and `w` fix the first dart of the reduced path
from `v` to `w`, which starts at `v`. -/
theorem exists_src_eq_and_stabilizer_inf_le {v w : T.V} (h : v ≠ w) :
    ∃ e : T.E, T.src e = v ∧ stabilizer G v ⊓ stabilizer G w ≤ stabilizer G e := by
  obtain ⟨p, hp, -⟩ := T.isTree.existsUnique_isReduced v w
  obtain ⟨e, he⟩ : ∃ e, e ∈ (Path.darts T.toSerreGraph p).head? := by
    cases hd : Path.darts T.toSerreGraph p with
    | nil => exact absurd (p.eq_of_darts_eq_nil _ hd) h
    | cons e _ => exact ⟨e, rfl⟩
  refine ⟨e, Path.src_eq_of_mem_head?_darts _ p he, fun g hg => ?_⟩
  rw [Subgroup.mem_inf, mem_stabilizer_iff, mem_stabilizer_iff, smul_vertex_def,
    smul_vertex_def] at hg
  rw [mem_stabilizer_iff, smul_dart_def]
  exact Aut.smul_eq_of_mem_darts T.isTree.isAcyclic _ hg.1 hg.2 hp (List.mem_of_mem_head? he)

/-- If an equivariant map separates the two ends of a dart, the stabilizer of the dart fixes a
dart of the target. -/
theorem exists_stabilizer_le_of_apply_ne {T' : GTree.{u', v'} G} (f : T.V →[G] T'.V) {e : T.E}
    (he : f (T.src e) ≠ f (T.tgt e)) : ∃ e' : T'.E, stabilizer G e ≤ stabilizer G e' := by
  -- The stabilizer of `e` fixes both ends of `e`, hence their images under `f`.
  have hf (x : T.V) : stabilizer G x ≤ stabilizer G (f x) := fun g hg => by
    rw [mem_stabilizer_iff, ← map_smul, mem_stabilizer_iff.mp hg]
  obtain ⟨e', -, he'⟩ := exists_src_eq_and_stabilizer_inf_le he
  exact ⟨e', (le_inf ((T.stabilizer_dart_le_stabilizer_src e).trans (hf _))
    ((T.stabilizer_dart_le_stabilizer_tgt e).trans (hf _))).trans he'⟩

/-- If the vertex stabilizers of a `G`-tree are trivial, only the trivial subgroup is elliptic. -/
theorem isEllipticSubgroup_iff_eq_bot (h : ∀ v : T.V, stabilizer G v = ⊥) {H : Subgroup G} :
    T.IsEllipticSubgroup H ↔ H = ⊥ := by
  simp only [isEllipticSubgroup_iff, h, le_bot_iff, exists_const]

/-- Conjugates of an elliptic subgroup are elliptic. -/
theorem IsEllipticSubgroup.map_conj {H : Subgroup G} (hH : T.IsEllipticSubgroup H) (g : G) :
    T.IsEllipticSubgroup (H.map (MulAut.conj g : G →* G)) := by
  obtain ⟨v, hv⟩ := hH
  refine ⟨g • v, ?_⟩
  rw [stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe]
  exact Subgroup.map_mono hv

/-- A subgroup is elliptic exactly when its conjugates are. -/
@[simp] theorem isEllipticSubgroup_map_conj_iff {H : Subgroup G} {g : G} :
    T.IsEllipticSubgroup (H.map (MulAut.conj g : G →* G)) ↔ T.IsEllipticSubgroup H := by
  refine ⟨fun h => (h.map_conj g⁻¹).mono fun x hx => ?_, fun h => h.map_conj g⟩
  refine Subgroup.mem_map.mpr ⟨MulAut.conj g x, Subgroup.mem_map_of_mem _ hx, ?_⟩
  simp [mul_assoc]

/-- In a `G`-tree with at most one vertex, `G` fixes the vertex. -/
@[simp] theorem stabilizer_eq_top_of_subsingleton [Subsingleton T.V] (v : T.V) :
    stabilizer G v = ⊤ :=
  eq_top_iff.mpr fun _ _ => mem_stabilizer_iff.mpr (Subsingleton.elim _ _)

variable (T)

/-- Every subgroup is elliptic in a `G`-tree with at most one vertex. -/
theorem isEllipticSubgroup_of_subsingleton [Subsingleton T.V] (H : Subgroup G) :
    T.IsEllipticSubgroup H :=
  ⟨Classical.arbitrary T.V, le_top.trans_eq (stabilizer_eq_top_of_subsingleton _).symm⟩

end Elliptic

/-! ### Translates of sets -/

section Pointwise

open scoped Pointwise

variable (T : GTree.{u, v} G)

theorem smul_set_vertex_def (g : G) (S : Set T.V) : g • S = T.action g • S :=
  Set.ext fun v => by simp only [Set.mem_smul_set, smul_vertex_def]

theorem smul_set_dart_def (g : G) (S : Set T.E) : g • S = T.action g • S :=
  Set.ext fun v => by simp only [Set.mem_smul_set, smul_dart_def]

/-- The darts induced by the translate of a set of vertices are the translates of the darts
induced by the set. -/
theorem smul_set_inducedDarts (g : G) (C : Set T.V) :
    g • T.inducedDarts C = T.inducedDarts (g • C) := by
  rw [smul_set_vertex_def, smul_set_dart_def, Aut.smul_set_inducedDarts]

/-- The action commutes with convex hulls. -/
theorem convexHull_smul_set (g : G) (S : Set T.V) :
    T.convexHull (g • S) = g • T.convexHull S := by
  rw [smul_set_vertex_def, smul_set_vertex_def, Aut.convexHull_smul_set]

/-- The translate of the segment from `a` to `b` is the segment from `g • a` to `g • b`. -/
theorem smul_set_convexHull_pair (g : G) (a b : T.V) :
    g • T.convexHull {a, b} = T.convexHull {g • a, g • b} := by
  rw [← convexHull_smul_set, Set.smul_set_insert, Set.smul_set_singleton]

/-- The segment from `x` to `(g * h) • x` is contained in the union of the segment from `x` to
`g • x` and the translate by `g` of the segment from `x` to `h • x`. -/
theorem convexHull_pair_mul_smul_subset (g h : G) (x : T.V) :
    T.convexHull {x, (g * h) • x} ⊆ T.convexHull {x, g • x} ∪ g • T.convexHull {x, h • x} := by
  rw [smul_set_convexHull_pair, ← mul_smul]
  exact T.isTree.convexHull_pair_subset_union _ _ _

/-- The segment from `x` to `g⁻¹ • x` is the translate by `g⁻¹` of the segment from `x` to
`g • x`. -/
theorem convexHull_pair_inv_smul (g : G) (x : T.V) :
    T.convexHull {x, g⁻¹ • x} = g⁻¹ • T.convexHull {x, g • x} := by
  rw [smul_set_convexHull_pair, inv_smul_smul, Set.pair_comm]

variable {T}

/-- The translate of a set of vertices is convex exactly when the set is. -/
@[simp] theorem isConvex_smul_set_iff {g : G} {S : Set T.V} :
    T.IsConvex (g • S) ↔ T.IsConvex S := by
  rw [smul_set_vertex_def, Aut.isConvex_smul_set_iff]

/-- An element that maps a set of vertices into itself maps the darts induced by the set to darts
induced by the set. -/
theorem smul_mem_inducedDarts {g : G} {C : Set T.V} (hinv : ∀ v ∈ C, g • v ∈ C) {e : T.E}
    (he : e ∈ T.inducedDarts C) : g • e ∈ T.inducedDarts C := by
  simp only [mem_inducedDarts_iff, src_smul, tgt_smul] at he ⊢
  exact ⟨hinv _ he.1, hinv _ he.2⟩

end Pointwise

/-! ### Fixed vertices -/

section FixedVertices

variable (T : GTree.{u, v} G)

/-- The vertices fixed by an element form a convex set. -/
theorem isConvex_fixedBy (g : G) : T.IsConvex (fixedBy T.V g) :=
  Aut.isConvex_fixedBy (IsTree.isAcyclic _ T.isTree) (T.action g)

/-- The vertices fixed by a subgroup form a convex set. -/
theorem isConvex_fixedPoints (H : Subgroup G) : T.IsConvex (fixedPoints H T.V) := by
  rw [fixed_eq_iInter_fixedBy]
  exact isConvex_iInter fun h => T.isConvex_fixedBy h

variable {T}

/-- A subgroup is elliptic exactly when it fixes some vertex. -/
theorem isEllipticSubgroup_iff_nonempty_fixedPoints {H : Subgroup G} :
    T.IsEllipticSubgroup H ↔ (fixedPoints H T.V).Nonempty := by
  simp only [isEllipticSubgroup_iff_forall, Set.Nonempty, mem_fixedPoints, Subtype.forall,
    Subgroup.mk_smul]

end FixedVertices

/-! ### Translation length -/

section TranslationLength

variable (T : GTree.{u, v} G)

/-- The translation length `ℓ(g) = min_v d(v, g v)` of an element. -/
noncomputable def translationLength (g : G) : ℕ :=
  ⨅ v : T.V, T.dist v (g • v)

variable {T}

theorem translationLength_le (g : G) (v : T.V) : T.translationLength g ≤ T.dist v (g • v) :=
  ciInf_le (OrderBot.bddBelow _) v

/-- Some vertex is moved exactly by the translation length. -/
theorem exists_dist_eq_translationLength (g : G) :
    ∃ v : T.V, T.dist v (g • v) = T.translationLength g :=
  Nat.sInf_mem (Set.range_nonempty fun v : T.V => T.dist v (g • v))

/-- An element has translation length zero exactly when it is elliptic. -/
theorem translationLength_eq_zero_iff {g : G} : T.translationLength g = 0 ↔ T.IsElliptic g := by
  refine ⟨fun h => ?_, fun ⟨v, hv⟩ => Nat.le_zero.mp ?_⟩
  · obtain ⟨v, hv⟩ := exists_dist_eq_translationLength (T := T) g
    exact ⟨v, ((dist_eq_zero_iff (T.nonempty_path _ _)).mp (hv.trans h)).symm⟩
  · simpa only [hv, dist_self] using translationLength_le g v

/-- An element has positive translation length exactly when it is hyperbolic. -/
theorem translationLength_pos_iff {g : G} : 0 < T.translationLength g ↔ T.IsHyperbolic g := by
  rw [Nat.pos_iff_ne_zero, Ne, translationLength_eq_zero_iff, IsHyperbolic]

/-- An element and its inverse have the same translation length. -/
@[simp] theorem translationLength_inv (g : G) :
    T.translationLength g⁻¹ = T.translationLength g := by
  unfold translationLength
  congr 1
  ext v
  rw [← T.dist_smul g, smul_inv_smul, dist_comm]

/-- Translation length is invariant under conjugation. -/
@[simp] theorem translationLength_conj (g h : G) :
    T.translationLength (h * g * h⁻¹) = T.translationLength g := by
  unfold translationLength
  exact ((MulAction.surjective h).iInf_congr (h • ·) fun v => by
    simp only [mul_smul, inv_smul_smul, dist_smul]).symm

/-- An equivariant map of vertices that does not increase distances does not increase translation
lengths. -/
theorem translationLength_le_of_dist_le {T' : GTree.{u', v'} G} (f : T.V →[G] T'.V)
    (hf : ∀ x y : T.V, T'.dist (f x) (f y) ≤ T.dist x y) (g : G) :
    T'.translationLength g ≤ T.translationLength g := by
  obtain ⟨v, hv⟩ := exists_dist_eq_translationLength (T := T) g
  calc T'.translationLength g ≤ T'.dist (f v) (g • f v) := translationLength_le g (f v)
    _ = T'.dist (f v) (f (g • v)) := by rw [map_smul]
    _ ≤ T.translationLength g := (hf v (g • v)).trans hv.le

/-- Translation lengths are invariant under equivariant isomorphisms of trees. -/
theorem translationLength_eq_of_iso {T' : GTree.{u', v'} G} (φ : T.toSerreGraph.Iso T'.toSerreGraph)
    (hφ : ∀ (g : G) (x : T.V), φ.equivV (g • x) = g • φ.equivV x) (g : G) :
    T'.translationLength g = T.translationLength g := by
  refine le_antisymm (translationLength_le_of_dist_le ⟨φ.equivV, hφ⟩
    (fun x y => φ.toHom.dist_le (T.nonempty_path x y)) g)
    (translationLength_le_of_dist_le ⟨φ.equivV.symm, fun h y => ?_⟩
      (fun x y => φ.symm.toHom.dist_le (T'.nonempty_path x y)) g)
  -- The inverse bijection is equivariant too.
  simp [Equiv.symm_apply_eq, hφ]

variable (T)

@[simp] theorem translationLength_one : T.translationLength 1 = 0 :=
  translationLength_eq_zero_iff.mpr (isElliptic_one T)

variable {T}

/-- If a reduced path from `x` to `g • x` is followed by its translate under `g` without
backtracking, then `d(x, gⁿ x) = n d(x, g x)` for every `n`: the translates of the path by
`1, g, …, gⁿ⁻¹` form a reduced path from `x` to `gⁿ • x`. -/
theorem dist_pow_smul_eq_mul {g : G} {x : T.V} {p : T.Path x (g • x)}
    (hp : Path.IsReduced T.toSerreGraph p)
    (hg : ∀ e ∈ (Path.darts T.toSerreGraph p).getLast?,
      ∀ f ∈ (Path.darts T.toSerreGraph p).head?, g • f ≠ T.rev e) (n : ℕ) :
    T.dist x (g ^ n • x) = n * T.dist x (g • x) := by
  have hacyc := IsTree.isAcyclic _ T.isTree
  -- Build the reduced path by induction, keeping track of its length and of the condition that
  -- lets the next translate of `p` follow it without backtracking.
  have key : ∀ n : ℕ, ∃ q : T.Path x (g ^ n • x), Path.IsReduced T.toSerreGraph q ∧
      q.length = n * p.length ∧ ∀ e ∈ (Path.darts T.toSerreGraph q).getLast?,
        ∀ f ∈ (Path.darts T.toSerreGraph p).head?, g ^ n • f ≠ T.rev e := by
    intro n
    induction n with
    | zero =>
      refine ⟨(Quiver.Path.nil : T.Path x x).cast rfl (by rw [pow_zero, one_smul]), ?_, ?_, ?_⟩
      · rw [Path.isReduced_cast]
        exact Path.isReduced_nil _ x
      · simp
      · simp
    | succ n ih =>
      obtain ⟨q, hq, hqlen, hqlast⟩ := ih
      let r' : T.Path (g ^ n • x) (g ^ (n + 1) • x) :=
        (smulPath (g ^ n) p).cast rfl (by rw [pow_succ, mul_smul])
      have hr'darts : Path.darts T.toSerreGraph r' =
          (Path.darts T.toSerreGraph p).map (g ^ n • ·) := by
        rw [Path.darts_cast, darts_smulPath]
      refine ⟨q.comp r', ?_, ?_, ?_⟩
      · refine (Path.isReduced_comp_iff _ q r').mpr ⟨hq,
          by rwa [Path.isReduced_cast, isReduced_smulPath], fun e he f hf => ?_⟩
        rw [hr'darts, List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hf
        obtain ⟨f, hf, rfl⟩ := hf
        exact hqlast e he f hf
      · simp [r', hqlen, add_one_mul]
      · intro e he f hf
        cases hl : (Path.darts T.toSerreGraph p).getLast? with
        | none => simp [List.getLast?_eq_none_iff.mp hl] at hf
        | some e' =>
          simp only [Path.darts_comp, hr'darts, List.getLast?_append, List.getLast?_map, hl,
            Option.map_some, Option.some_or, Option.mem_some_iff] at he
          subst he
          rw [rev_smul, pow_succ, mul_smul, Ne, smul_left_cancel_iff]
          exact hg e' hl f hf
  obtain ⟨q, hq, hqlen, -⟩ := key n
  rw [hacyc.dist_eq_length hq, hacyc.dist_eq_length hp, hqlen]

/-- If a reduced path from `x` to `g • x` is followed by its translate under `g` without
backtracking, then `x` is moved by the translation length of `g`. -/
theorem dist_smul_eq_translationLength_of_isReduced {g : G} {x : T.V} {p : T.Path x (g • x)}
    (hp : Path.IsReduced T.toSerreGraph p)
    (hg : ∀ e ∈ (Path.darts T.toSerreGraph p).getLast?,
      ∀ f ∈ (Path.darts T.toSerreGraph p).head?, g • f ≠ T.rev e) :
    T.dist x (g • x) = T.translationLength g := by
  obtain ⟨v, hv⟩ := exists_dist_eq_translationLength (T := T) g
  refine le_antisymm ?_ (translationLength_le g x)
  -- Compare the displacements of `x` and `v` under a large power of `g`: the first grows like
  -- `n d(x, g x)`, the second at most like `n ℓ(g)`, and they differ by at most `2 d(x, v)`.
  set n := 2 * T.dist x v + 1
  have h₁ := dist_pow_smul_eq_mul hp hg n
  have h₂ := T.dist_pow_smul_le g v n
  have h₃ := T.dist_smul_le_dist_smul_add_two_mul_dist (g ^ n) v x
  rw [hv] at h₂
  have h : n * T.dist x (g • x) < n * (T.translationLength g + 1) := by
    rw [mul_add, mul_one]
    omega
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left h)

/-- Conversely, at a vertex `x` moved by the translation length, the reduced path from `x` to
`g • x` is followed by its translate under `g` without backtracking. -/
theorem smul_ne_rev_of_dist_smul_eq_translationLength {g : G} {x : T.V}
    (hx : T.dist x (g • x) = T.translationLength g) {p : T.Path x (g • x)}
    (hp : Path.IsReduced T.toSerreGraph p) :
    ∀ e ∈ (Path.darts T.toSerreGraph p).getLast?,
      ∀ f ∈ (Path.darts T.toSerreGraph p).head?, g • f ≠ T.rev e := by
  intro e he f hf hfe
  have hlen : p.length = T.translationLength g := by
    rw [← hx, (IsTree.isAcyclic _ T.isTree).dist_eq_length hp]
  rcases Nat.lt_or_ge p.length 2 with h | h
  · -- A path with one dart: `g` would invert it.
    obtain ⟨a, ha⟩ : ∃ a, Path.darts T.toSerreGraph p = [a] := by
      rw [← List.length_eq_one_iff, Path.length_darts]
      have : p.length ≠ 0 := fun h0 => by
        rw [← Path.length_darts, List.length_eq_zero_iff] at h0
        simp [h0] at he
      omega
    simp only [ha, List.getLast?_singleton, List.head?_cons, Option.mem_def,
      Option.some.injEq] at he hf
    subst he hf
    exact T.smul_ne_rev g _ hfe
  · -- Otherwise `g` moves the second vertex of the path by two less than the translation length.
    have h₁ := Path.dist_tgt_src_add_two_le p hf he h
    have h₂ := translationLength_le g (T.tgt f)
    rw [← tgt_smul, hfe, tgt_rev] at h₂
    omega

/-- **A criterion for hyperbolicity.** If `g` moves `x` and a reduced path from `x` to `g • x` is
followed by its translate under `g` without backtracking, then `g` is hyperbolic. -/
theorem isHyperbolic_of_isReduced {g : G} {x : T.V} (hx : g • x ≠ x) {p : T.Path x (g • x)}
    (hp : Path.IsReduced T.toSerreGraph p)
    (hg : ∀ e ∈ (Path.darts T.toSerreGraph p).getLast?,
      ∀ f ∈ (Path.darts T.toSerreGraph p).head?, g • f ≠ T.rev e) :
    T.IsHyperbolic g := by
  rw [← translationLength_pos_iff, ← dist_smul_eq_translationLength_of_isReduced hp hg]
  exact Nat.pos_of_ne_zero fun h => hx ((dist_eq_zero_iff (T.nonempty_path _ _)).mp h).symm

/-- An element of finite order is elliptic: it fixes a vertex. -/
theorem isElliptic_of_isOfFinOrder {g : G} (hg : IsOfFinOrder g) : T.IsElliptic g := by
  -- At a vertex `x` moved by `ℓ(g)`, the power `gⁿ = 1` moves `x` by `n ℓ(g)`.
  obtain ⟨n, hn, hgn⟩ := hg.exists_pow_eq_one
  obtain ⟨x, hx⟩ := exists_dist_eq_translationLength (T := T) g
  obtain ⟨p, hp, -⟩ := T.isTree.existsUnique_isReduced x (g • x)
  have h := dist_pow_smul_eq_mul hp (smul_ne_rev_of_dist_smul_eq_translationLength hx hp) n
  rw [hgn, one_smul, dist_self, hx, eq_comm, mul_eq_zero] at h
  exact translationLength_eq_zero_iff.mp (h.resolve_left hn.ne')

end TranslationLength

/-! ### Minimal and relative trees -/

section Minimal

variable (T : GTree.{u, v} G)

/-- A `G`-tree is minimal when it has no proper invariant subtree: every nonempty convex set of
vertices invariant under `G` contains every vertex. -/
def IsMinimal : Prop :=
  ∀ S : Set T.V, S.Nonempty → T.IsConvex S → (∀ g : G, ∀ v ∈ S, g • v ∈ S) → S = Set.univ

variable {T}

theorem isMinimal_iff : T.IsMinimal ↔
    ∀ S : Set T.V, S.Nonempty → T.IsConvex S → (∀ g : G, ∀ v ∈ S, g • v ∈ S) →
      S = Set.univ := Iff.rfl

/-- A `G`-tree with at most one vertex is minimal. -/
theorem isMinimal_of_subsingleton [Subsingleton T.V] : T.IsMinimal :=
  fun _ hS _ _ => hS.eq_univ

/-- A minimal `G`-tree on which `G` fixes a vertex is a single vertex. -/
theorem IsMinimal.subsingleton (hT : T.IsMinimal) (h : T.IsEllipticSubgroup ⊤) :
    Subsingleton T.V := by
  obtain ⟨v, hv⟩ := isEllipticSubgroup_iff_forall.mp h
  have hS := hT {v} (Set.singleton_nonempty v)
    ((IsTree.isAcyclic _ T.isTree).isConvex_singleton v) fun g w hw => by
      rw [Set.mem_singleton_iff] at hw ⊢
      rw [hw, hv g (Subgroup.mem_top g)]
  exact Set.subsingleton_univ_iff.mp (hS ▸ Set.subsingleton_singleton)

end Minimal

section Relative

variable (T : GTree.{u, v} G)

/-- A `G`-tree is relative to families `𝒜` and `ℋ` of subgroups when the stabilizer of every
dart lies in `𝒜` and every subgroup in `ℋ` is elliptic. -/
def IsRelative (𝒜 ℋ : Set (Subgroup G)) : Prop :=
  (∀ e : T.E, stabilizer G e ∈ 𝒜) ∧ ∀ H ∈ ℋ, T.IsEllipticSubgroup H

/-- A `G`-tree with at most one vertex has no darts. -/
theorem isEmpty_dart_of_subsingleton [Subsingleton T.V] : IsEmpty T.E :=
  (IsTree.isAcyclic _ T.isTree).isEmpty_dart_of_subsingleton

/-- A `G`-tree without darts has at most one vertex. -/
theorem subsingleton_of_isEmpty_dart [IsEmpty T.E] : Subsingleton T.V :=
  ⟨fun a b => (T.nonempty_path a b).elim (eq_of_path_of_forall_src_eq_tgt _ isEmptyElim)⟩

/-- A `G`-tree with at most one vertex is relative to all families of subgroups. -/
theorem isRelative_of_subsingleton [Subsingleton T.V] (𝒜 ℋ : Set (Subgroup G)) :
    T.IsRelative 𝒜 ℋ :=
  ⟨fun e => (T.isEmpty_dart_of_subsingleton.false e).elim,
    fun H _ => T.isEllipticSubgroup_of_subsingleton H⟩

variable {T}

theorem isRelative_iff {𝒜 ℋ : Set (Subgroup G)} : T.IsRelative 𝒜 ℋ ↔
    (∀ e : T.E, stabilizer G e ∈ 𝒜) ∧ ∀ H ∈ ℋ, T.IsEllipticSubgroup H := Iff.rfl

theorem IsRelative.stabilizer_mem {𝒜 ℋ : Set (Subgroup G)} (h : T.IsRelative 𝒜 ℋ) (e : T.E) :
    stabilizer G e ∈ 𝒜 :=
  h.1 e

theorem IsRelative.isEllipticSubgroup {𝒜 ℋ : Set (Subgroup G)} (h : T.IsRelative 𝒜 ℋ)
    {H : Subgroup G} (hH : H ∈ ℋ) : T.IsEllipticSubgroup H :=
  h.2 H hH

/-- Relativity is monotone: larger edge families and smaller elliptic families. -/
theorem IsRelative.mono {𝒜 𝒜' ℋ ℋ' : Set (Subgroup G)} (h : T.IsRelative 𝒜 ℋ) (h𝒜 : 𝒜 ⊆ 𝒜')
    (hℋ : ℋ' ⊆ ℋ) : T.IsRelative 𝒜' ℋ' :=
  ⟨fun e => h𝒜 (h.1 e), fun H hH => h.2 H (hℋ hH)⟩

/-- A `G`-tree with trivial vertex stabilizers is relative to any family of subgroups containing
the trivial subgroup and any family of trivial subgroups. -/
theorem isRelative_of_forall_stabilizer_eq_bot {𝒜 ℋ : Set (Subgroup G)} (h𝒜 : ⊥ ∈ 𝒜)
    (hℋ : ℋ ⊆ {⊥}) (h : ∀ v : T.V, stabilizer G v = ⊥) : T.IsRelative 𝒜 ℋ :=
  ⟨fun e => (isEllipticSubgroup_iff_eq_bot h).mp (T.isEllipticSubgroup_stabilizer_dart e) ▸ h𝒜,
    fun _ hH => (isEllipticSubgroup_iff_eq_bot h).mpr (hℋ hH)⟩

end Relative

/-! ### Incident subgroups -/

section IncidentSubgroups

variable (T : GTree.{u, v} G)

/-- The incident subgroups at a vertex `v`, relative to a family `ℋ` of subgroups: the
stabilizers of the darts starting at `v` and the intersections of the stabilizer `Q` of `v` with
the conjugates of the members of `ℋ`, as subgroups of `Q`. Guirardel and Levitt's family
`Inc^ℋ_v` uses, instead of these intersections, the conjugates of members of `ℋ` that fix `v`
and no other vertex. -/
def incidentSubgroups (ℋ : Set (Subgroup G)) (v : T.V) : Set (Subgroup (stabilizer G v)) :=
  {K | ∃ e : T.E, T.src e = v ∧ K = (stabilizer G e).subgroupOf (stabilizer G v)} ∪
    {K | ∃ H ∈ ℋ, ∃ g : G,
      K = (H.map (MulAut.conj g).toMonoidHom).subgroupOf (stabilizer G v)}

variable {T}

theorem mem_incidentSubgroups_iff {ℋ : Set (Subgroup G)} {v : T.V}
    {K : Subgroup (stabilizer G v)} :
    K ∈ T.incidentSubgroups ℋ v ↔
      (∃ e : T.E, T.src e = v ∧ K = (stabilizer G e).subgroupOf (stabilizer G v)) ∨
        ∃ H ∈ ℋ, ∃ g : G,
          K = (H.map (MulAut.conj g).toMonoidHom).subgroupOf (stabilizer G v) := Iff.rfl

variable (T)

/-- A `G`-tree with at most one vertex has no darts, so its incident subgroups are the
intersections of the vertex stabilizer with the conjugates of the members of `ℋ`. -/
theorem incidentSubgroups_of_subsingleton [Subsingleton T.V] (ℋ : Set (Subgroup G)) (x : T.V) :
    T.incidentSubgroups ℋ x = {K | ∃ H ∈ ℋ, ∃ g : G,
      K = (H.map (MulAut.conj g).toMonoidHom).subgroupOf (stabilizer G x)} :=
  Set.union_eq_right.mpr fun _ ⟨e, _⟩ => (T.isEmpty_dart_of_subsingleton.false e).elim

/-- The stabilizer of a dart starting at `v` is an incident subgroup at `v`. -/
theorem stabilizer_subgroupOf_mem_incidentSubgroups (ℋ : Set (Subgroup G)) {v : T.V} {e : T.E}
    (he : T.src e = v) : (stabilizer G e).subgroupOf (stabilizer G v) ∈ T.incidentSubgroups ℋ v :=
  mem_incidentSubgroups_iff.mpr (.inl ⟨e, he, rfl⟩)

/-- The intersection of the stabilizer of `v` with a conjugate of a member of `ℋ` is an incident
subgroup at `v`. -/
theorem map_subgroupOf_mem_incidentSubgroups {ℋ : Set (Subgroup G)} {H : Subgroup G} (hH : H ∈ ℋ)
    (g : G) (v : T.V) :
    (H.map (MulAut.conj g).toMonoidHom).subgroupOf (stabilizer G v) ∈ T.incidentSubgroups ℋ v :=
  mem_incidentSubgroups_iff.mpr (.inr ⟨H, hH, g, rfl⟩)

/-- The intersection of the stabilizer of `v` with a member of `ℋ` is an incident subgroup at
`v`. -/
theorem subgroupOf_mem_incidentSubgroups {ℋ : Set (Subgroup G)} {H : Subgroup G} (hH : H ∈ ℋ)
    (v : T.V) : H.subgroupOf (stabilizer G v) ∈ T.incidentSubgroups ℋ v := by
  simpa [MulAut.one_def] using T.map_subgroupOf_mem_incidentSubgroups hH 1 v

/-- The incident subgroups grow with the family `ℋ`. -/
theorem incidentSubgroups_mono {ℋ ℋ' : Set (Subgroup G)} (h : ℋ ⊆ ℋ') (v : T.V) :
    T.incidentSubgroups ℋ v ⊆ T.incidentSubgroups ℋ' v :=
  Set.union_subset_union_right _ fun _ ⟨H, hH, g, hK⟩ => ⟨H, h hH, g, hK⟩

/-- Relative to the empty family, the incident subgroups are the stabilizers of the darts. -/
theorem incidentSubgroups_empty (v : T.V) :
    T.incidentSubgroups ∅ v =
      {K | ∃ e : T.E, T.src e = v ∧ K = (stabilizer G e).subgroupOf (stabilizer G v)} := by
  simp [incidentSubgroups]

/-- The incident subgroups at `g • v` are the images of those at `v` under the isomorphism of
stabilizers given by conjugation by `g`. -/
theorem incidentSubgroups_smul (ℋ : Set (Subgroup G)) (g : G) (v : T.V) :
    T.incidentSubgroups ℋ (g • v) = Subgroup.map
      (stabilizerEquivStabilizer (rfl : g • v = g • v)).toMonoidHom '' T.incidentSubgroups ℋ v := by
  -- Conjugation by `g` carries `B ∩ Stab(v)` to `gBg⁻¹ ∩ Stab(g • v)`.
  have key (B : Subgroup G) : (B.subgroupOf (stabilizer G v)).map
      (stabilizerEquivStabilizer (rfl : g • v = g • v)).toMonoidHom =
        (B.map (MulAut.conj g).toMonoidHom).subgroupOf (stabilizer G (g • v)) := by
    ext x
    rw [Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
      stabilizerEquivStabilizer_symm_apply, Subgroup.mem_map_equiv]
    simp
  ext K
  simp only [Set.mem_image, mem_incidentSubgroups_iff]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨H, hH, h, rfl⟩)
    · refine ⟨_, .inl ⟨g⁻¹ • e, by rw [src_smul, he, inv_smul_smul], rfl⟩, ?_⟩
      rw [key, ← stabilizer_smul_eq_stabilizer_map_conj, smul_inv_smul]
    · refine ⟨_, .inr ⟨H, hH, g⁻¹ * h, rfl⟩, ?_⟩
      rw [key, Subgroup.map_conj_map_conj, mul_inv_cancel_left]
  · rintro ⟨_, ⟨e, rfl, rfl⟩ | ⟨H, hH, h, rfl⟩, rfl⟩
    · exact .inl ⟨g • e, T.src_smul g e, by rw [key, ← stabilizer_smul_eq_stabilizer_map_conj]⟩
    · exact .inr ⟨H, hH, g * h, by rw [key, Subgroup.map_conj_map_conj]⟩

end IncidentSubgroups

/-! ### Domination and deformation spaces -/

section Dominates

variable (T : GTree.{u, v} G)

/-- A `G`-tree `T` dominates `T'` when there is a `G`-equivariant map from the vertices of `T`
to the vertices of `T'`. -/
def Dominates (T' : GTree.{u', v'} G) : Prop :=
  Nonempty (T.V →[G] T'.V)

/-- Every `G`-tree dominates itself. -/
theorem Dominates.refl : T.Dominates T :=
  ⟨MulActionHom.id G⟩

variable {T} {T' : GTree.{u', v'} G} {T'' : GTree.{u'', v''} G}

theorem dominates_iff_nonempty : T.Dominates T' ↔ Nonempty (T.V →[G] T'.V) := Iff.rfl

/-- Domination is transitive. -/
theorem Dominates.trans (h : T.Dominates T') (h' : T'.Dominates T'') : T.Dominates T'' :=
  ⟨h'.some.comp h.some⟩

/-- A subgroup elliptic in a tree is elliptic in every tree it dominates. -/
theorem Dominates.isEllipticSubgroup (h : T.Dominates T') {H : Subgroup G}
    (hH : T.IsEllipticSubgroup H) : T'.IsEllipticSubgroup H := by
  obtain ⟨f⟩ := h
  obtain ⟨v, hv⟩ := isEllipticSubgroup_iff_forall.mp hH
  exact isEllipticSubgroup_iff_forall.mpr ⟨f v, fun g hg => by rw [← map_smul f, hv g hg]⟩

/-- An element elliptic in a tree is elliptic in every tree it dominates. -/
theorem Dominates.isElliptic (h : T.Dominates T') {g : G} (hg : T.IsElliptic g) :
    T'.IsElliptic g :=
  isEllipticSubgroup_zpowers_iff.mp (h.isEllipticSubgroup (isEllipticSubgroup_zpowers_iff.mpr hg))

/-- `T` dominates `T'` exactly when every vertex stabilizer of `T` is elliptic in `T'`. -/
theorem dominates_iff : T.Dominates T' ↔ ∀ v : T.V, T'.IsEllipticSubgroup (stabilizer G v) :=
  MulAction.nonempty_mulActionHom_iff

/-- `T` dominates `T'` exactly when every subgroup elliptic in `T` is elliptic in `T'`. -/
theorem dominates_iff_forall_isEllipticSubgroup :
    T.Dominates T' ↔ ∀ H : Subgroup G, T.IsEllipticSubgroup H → T'.IsEllipticSubgroup H :=
  ⟨fun h _ hH => h.isEllipticSubgroup hH,
    fun h => dominates_iff.mpr fun v => h _ (T.isEllipticSubgroup_stabilizer v)⟩

/-- A `G`-tree with at most one vertex dominates exactly the `G`-trees in which `G` is
elliptic. -/
theorem dominates_iff_of_subsingleton [Subsingleton T.V] :
    T.Dominates T' ↔ T'.IsEllipticSubgroup ⊤ := by
  rw [dominates_iff]
  exact ⟨fun h => stabilizer_eq_top_of_subsingleton (Classical.arbitrary T.V) ▸ h _,
    fun h _ => h.mono le_top⟩

variable (T)

/-- Every `G`-tree dominates a `G`-tree with at most one vertex. -/
theorem dominates_of_subsingleton [Subsingleton T'.V] : T.Dominates T' :=
  dominates_iff.mpr fun _ => T'.isEllipticSubgroup_of_subsingleton _

end Dominates

section IsEllipticWith

variable (T : GTree.{u, v} G) (T' : GTree.{u', v'} G)

/-- A `G`-tree `T` is *elliptic with respect to* a `G`-tree `T'` when the stabilizer of every dart
of `T` fixes a vertex of `T'`. -/
def IsEllipticWith : Prop :=
  ∀ e : T.E, T'.IsEllipticSubgroup (stabilizer G e)

/-- A `G`-tree with at most one vertex is elliptic with respect to every `G`-tree. -/
theorem isEllipticWith_of_subsingleton [Subsingleton T.V] : T.IsEllipticWith T' :=
  fun e => (T.isEmpty_dart_of_subsingleton.false e).elim

variable {T T'} {T'' : GTree.{u'', v''} G}

theorem isEllipticWith_iff :
    T.IsEllipticWith T' ↔ ∀ e : T.E, T'.IsEllipticSubgroup (stabilizer G e) := Iff.rfl

/-- If `T` is elliptic with respect to `T'`, it is elliptic with respect to every tree which `T'`
dominates. -/
theorem IsEllipticWith.trans_dominates (h : T.IsEllipticWith T') (h' : T'.Dominates T'') :
    T.IsEllipticWith T'' :=
  fun e => h'.isEllipticSubgroup (h e)

/-- A `G`-tree is elliptic with respect to every `G`-tree it dominates. -/
theorem Dominates.isEllipticWith (h : T.Dominates T') : T.IsEllipticWith T' :=
  fun e => h.isEllipticSubgroup (T.isEllipticSubgroup_stabilizer_dart e)

end IsEllipticWith

section SameDeformationSpace

variable (T : GTree.{u, v} G) (T' : GTree.{u', v'} G)

/-- Two `G`-trees lie in the same deformation space when each dominates the other. -/
def SameDeformationSpace : Prop :=
  T.Dominates T' ∧ T'.Dominates T

theorem SameDeformationSpace.refl : T.SameDeformationSpace T :=
  ⟨.refl T, .refl T⟩

variable {T T'} {T'' : GTree.{u'', v''} G}

theorem sameDeformationSpace_iff :
    T.SameDeformationSpace T' ↔ T.Dominates T' ∧ T'.Dominates T := Iff.rfl

theorem SameDeformationSpace.symm (h : T.SameDeformationSpace T') : T'.SameDeformationSpace T :=
  ⟨h.2, h.1⟩

theorem SameDeformationSpace.trans (h : T.SameDeformationSpace T')
    (h' : T'.SameDeformationSpace T'') : T.SameDeformationSpace T'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- Trees in the same deformation space have the same elliptic subgroups. -/
theorem SameDeformationSpace.isEllipticSubgroup_iff (h : T.SameDeformationSpace T')
    {H : Subgroup G} : T.IsEllipticSubgroup H ↔ T'.IsEllipticSubgroup H :=
  ⟨h.1.isEllipticSubgroup, h.2.isEllipticSubgroup⟩

/-- Two `G`-trees lie in the same deformation space exactly when they have the same elliptic
subgroups. -/
theorem sameDeformationSpace_iff_forall_isEllipticSubgroup :
    T.SameDeformationSpace T' ↔
      ∀ H : Subgroup G, T.IsEllipticSubgroup H ↔ T'.IsEllipticSubgroup H := by
  simp only [sameDeformationSpace_iff, dominates_iff_forall_isEllipticSubgroup, iff_def,
    forall_and]

end SameDeformationSpace

end

/-! ### The one-vertex tree -/

/-- The one-vertex `G`-tree, with the trivial action. -/
def point (G : Type w) [Group G] : GTree.{u, v} G where
  toSerreGraph := SerreGraph.noEdge PUnit
  isTree := single_vertex_isTree
  action := 1
  action_smul_ne_rev _ e := isEmptyElim e

instance {G : Type w} [Group G] : Subsingleton (point.{u, v} G).V :=
  inferInstanceAs (Subsingleton PUnit)

section Point

variable (G : Type w) [Group G]

theorem point_isMinimal : (point.{u, v} G).IsMinimal :=
  isMinimal_of_subsingleton

/-- The one-vertex tree is relative to all families of subgroups. -/
theorem point_isRelative (𝒜 ℋ : Set (Subgroup G)) : (point.{u, v} G).IsRelative 𝒜 ℋ :=
  isRelative_of_subsingleton _ 𝒜 ℋ

variable {G}

/-- Every subgroup is elliptic in the one-vertex tree. -/
@[simp] theorem point_isEllipticSubgroup (H : Subgroup G) :
    (point.{u, v} G).IsEllipticSubgroup H :=
  isEllipticSubgroup_of_subsingleton _ H

/-- Every element is elliptic in the one-vertex tree. -/
@[simp] theorem point_isElliptic (g : G) : (point.{u, v} G).IsElliptic g :=
  isEllipticSubgroup_zpowers_iff.mp (point_isEllipticSubgroup _)

/-- Every `G`-tree dominates the one-vertex tree. -/
theorem dominates_point (T : GTree.{u, v} G) : T.Dominates (point.{u', v'} G) :=
  T.dominates_of_subsingleton

/-- The one-vertex tree dominates exactly the `G`-trees in which `G` is elliptic. -/
theorem point_dominates_iff {T : GTree.{u, v} G} :
    (point.{u', v'} G).Dominates T ↔ T.IsEllipticSubgroup ⊤ :=
  dominates_iff_of_subsingleton

end Point

end GTree

end TauCeti
