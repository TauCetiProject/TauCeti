/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GTree.Basic
public import TauCeti.Combinatorics.Graph.Serre.Induce

/-!
# Restricting a tree with a group action

A `G`-tree restricts along a homomorphism `H →* G` to an `H`-tree on the same tree
(`GTree.comap`), and to a nonempty convex `G`-invariant set of vertices, with the darts joining
them (`GTree.subtree`, on the subgraph induced on the set, which is a tree by
`SerreGraph.IsTree.induce`). Together they give the action of a subgroup on an invariant subtree,
the setting of induced splittings.

Stabilizers for the restriction along `f : H →* G` are preimages under `f`, an element of `H`
is elliptic exactly when its image is, and its translation length is that of its image. Restricting
along a surjective homomorphism, for instance precomposing the action with an automorphism of `G`,
keeps the quotient graph and keeps a minimal tree minimal; restricting a minimal tree to a subgroup
need not give a minimal tree. Stabilizers and distances in an invariant subtree are those of the
tree.

For a subgroup `H` and a nonempty convex `H`-invariant set `C` of vertices, `GTree.restrict` is
the action of `H` on the subtree spanned by `C`: an element of `H` moves a vertex or a dart of the
subtree as it does in `T`, so the stabilizer in `H` of a vertex or a dart is its stabilizer in `G`
intersected with `H`, and distances in the subtree are those of `T`. By the structure theorem for
groups acting on trees, the quotient graph of this action carries the splitting of `H` induced by
`C`.

## Main declarations

* `TauCeti.GTree.comap`: the restriction of a `G`-tree along a homomorphism `H →* G`.
* `TauCeti.GTree.comapQuotientIso`: along a surjective homomorphism, the restriction has the same
  quotient graph.
* `TauCeti.GTree.subtree`: the restriction of a `G`-tree to a nonempty convex invariant set of
  vertices.
* `TauCeti.GTree.restrict`: the action of a subgroup on an invariant subtree.
* `TauCeti.GTree.stabilizer_restrict_vertex`, `TauCeti.GTree.map_stabilizer_restrict_vertex`
  (and the `_dart` versions): its stabilizers are the intersections of the subgroup with the
  stabilizers in `G`.
* `TauCeti.GTree.dist_restrict`: its distances are those of the tree.

## References

* I. Kapovich, R. Weidmann, A. Myasnikov, *Foldings, graphs of groups and the membership problem*,
  Internat. J. Algebra Comput. 15 (2005), §2, Definition 2.8.
* J.-P. Serre, *Trees*, Chapter I, §5.5.
-/

public section

universe u v w w'

namespace TauCeti

open _root_.MulAction
open scoped Pointwise

namespace GTree

variable {G : Type w} [Group G] {H : Type w'} [Group H] (T : GTree.{u, v} G)

/-- The restriction of a `G`-tree along a homomorphism `H →* G`: the same tree, on which `H`
acts through `G`. -/
@[expose] def comap (f : H →* G) : GTree.{u, v} H where
  toSerreGraph := T.toSerreGraph
  isTree := T.isTree
  action := T.action.comp f
  action_smul_ne_rev h e := T.action_smul_ne_rev (f h) e

@[simp] theorem comap_toSerreGraph (f : H →* G) : (T.comap f).toSerreGraph = T.toSerreGraph :=
  (rfl)

/-! A vertex or dart of `T.comap f` is one of `T`: `comap` keeps the graph of `T`
(`comap_toSerreGraph`), so `(T.comap f).V` and `(T.comap f).E` are `T.V` and `T.E` by definition.
In the statements below, `show` gives a vertex or dart of `T.comap f` the type `T.V` or `T.E`, on
which `G` acts. -/

/-- An element of `H` acts on the restricted tree through its image in `G`. -/
@[simp] theorem comap_smul_vertex (f : H →* G) (h : H) (v : (T.comap f).V) :
    h • v = f h • (show T.V from v) := (rfl)

/-- An element of `H` acts on the darts of the restricted tree through its image in `G`. -/
@[simp] theorem comap_smul_dart (f : H →* G) (h : H) (e : (T.comap f).E) :
    h • e = f h • (show T.E from e) := (rfl)

/-- The stabilizer of a vertex for the restricted action is the preimage of its stabilizer. -/
@[simp] theorem stabilizer_comap_vertex (f : H →* G) (v : (T.comap f).V) :
    stabilizer H v = (stabilizer G (show T.V from v)).comap f := by
  ext h
  rw [Subgroup.mem_comap, mem_stabilizer_iff, mem_stabilizer_iff, comap_smul_vertex]
  -- Both sides say `f h • v = v`, with `v` read in `(T.comap f).V` and in `T.V`.
  exact Iff.rfl

/-- The stabilizer of a dart for the restricted action is the preimage of its stabilizer. -/
@[simp] theorem stabilizer_comap_dart (f : H →* G) (e : (T.comap f).E) :
    stabilizer H e = (stabilizer G (show T.E from e)).comap f := by
  ext h
  rw [Subgroup.mem_comap, mem_stabilizer_iff, mem_stabilizer_iff, comap_smul_dart]
  -- Both sides say `f h • e = e`, with `e` read in `(T.comap f).E` and in `T.E`.
  exact Iff.rfl

/-- An element acts elliptically on the restricted tree exactly when its image does on `T`. -/
@[simp] theorem isElliptic_comap_iff (f : H →* G) (h : H) :
    (T.comap f).IsElliptic h ↔ T.IsElliptic (f h) := by
  simp only [isElliptic_iff, comap_smul_vertex]
  -- Both sides say that `f h` fixes a vertex, ranging over `(T.comap f).V` and over `T.V`.
  exact Iff.rfl

/-- The translation length of an element on the restricted tree is that of its image on `T`. -/
@[simp] theorem translationLength_comap (f : H →* G) (h : H) :
    (T.comap f).translationLength h = T.translationLength (f h) := by
  -- The restricted tree has the vertices and distances of `T`, and `h` moves them as `f h` does.
  obtain ⟨v, hv⟩ := exists_dist_eq_translationLength (T := T.comap f) h
  obtain ⟨w, hw⟩ := exists_dist_eq_translationLength (T := T) (f h)
  exact le_antisymm ((translationLength_le (T := T.comap f) h w).trans_eq hw)
    ((translationLength_le (T := T) (f h) v).trans_eq hv)

variable {T} in
/-- The restriction of a minimal tree along a surjective homomorphism is minimal. -/
theorem IsMinimal.comap (hT : T.IsMinimal) {f : H →* G} (hf : Function.Surjective f) :
    (T.comap f).IsMinimal :=
  isMinimal_iff.mpr fun S hne hS hinv => isMinimal_iff.mp hT S hne hS fun g v hv => by
    obtain ⟨h, rfl⟩ := hf g
    exact hinv h v hv

/-- Restricting a tree along a surjective homomorphism does not change its quotient graph: the
orbits of `H` are those of `G`. -/
noncomputable def comapQuotientIso (f : H →* G) (hf : Function.Surjective f) :
    (T.comap f).quotient.Iso T.quotient :=
  (SerreGraph.quotientLift (T.comap f).smul_ne_rev T.quotientMap
      fun h ↦ SerreGraph.quotientMap_comp_toHom (f h)).toIso
    ⟨fun y₁ y₂ hy ↦ by
      obtain ⟨y₁, rfl⟩ := (T.comap f).quotientMap_mapV_surjective y₁
      obtain ⟨y₂, rfl⟩ := (T.comap f).quotientMap_mapV_surjective y₂
      obtain ⟨g, hg⟩ := quotientMap_mapV_eq_iff.1
        ((SerreGraph.quotientLift_mapV_quotientMap (Γ := T.toSerreGraph) (a := y₁) ..).symm.trans
          (hy.trans (SerreGraph.quotientLift_mapV_quotientMap (a := y₂) ..)))
      obtain ⟨h, rfl⟩ := hf g
      exact quotientMap_mapV_eq_iff.2 ⟨h, hg⟩,
     fun y ↦ by
      obtain ⟨y, rfl⟩ := T.quotientMap_mapV_surjective y
      exact ⟨(T.comap f).quotientMap.mapV y, SerreGraph.quotientLift_mapV_quotientMap ..⟩⟩
    ⟨fun y₁ y₂ hy ↦ by
      obtain ⟨y₁, rfl⟩ := (T.comap f).quotientMap_mapE_surjective y₁
      obtain ⟨y₂, rfl⟩ := (T.comap f).quotientMap_mapE_surjective y₂
      obtain ⟨g, hg⟩ := quotientMap_mapE_eq_iff.1
        ((SerreGraph.quotientLift_mapE_quotientMap (Γ := T.toSerreGraph) (e := y₁) ..).symm.trans
          (hy.trans (SerreGraph.quotientLift_mapE_quotientMap (e := y₂) ..)))
      obtain ⟨h, rfl⟩ := hf g
      exact quotientMap_mapE_eq_iff.2 ⟨h, hg⟩,
     fun y ↦ by
      obtain ⟨y, rfl⟩ := T.quotientMap_mapE_surjective y
      exact ⟨(T.comap f).quotientMap.mapE y, SerreGraph.quotientLift_mapE_quotientMap ..⟩⟩

/-- `comapQuotientIso` sends the orbit of a vertex under `H` to its orbit under `G`. -/
@[simp] theorem comapQuotientIso_equivV_quotientMap (f : H →* G) (hf : Function.Surjective f)
    (v : T.V) :
    (T.comapQuotientIso f hf).equivV ((T.comap f).quotientMap.mapV v) = T.quotientMap.mapV v :=
  (SerreGraph.Hom.toIso_equivV_apply ..).trans
    (SerreGraph.quotientLift_mapV_quotientMap (Γ := T.toSerreGraph) ..)

/-- `comapQuotientIso` sends the orbit of a dart under `H` to its orbit under `G`. -/
@[simp] theorem comapQuotientIso_equivE_quotientMap (f : H →* G) (hf : Function.Surjective f)
    (e : T.E) :
    (T.comapQuotientIso f hf).equivE ((T.comap f).quotientMap.mapE e) = T.quotientMap.mapE e :=
  (SerreGraph.Hom.toIso_equivE_apply ..).trans
    (SerreGraph.quotientLift_mapE_quotientMap (Γ := T.toSerreGraph) ..)

variable (C : Set T.V)

/-- The automorphism of the subgraph induced on an invariant set of vertices given by an element
of the group. -/
def induceAut (hinv : ∀ g : G, ∀ v ∈ C, g • v ∈ C) (g : G) :
    (T.toSerreGraph.induce C).Aut where
  equivV :=
    { toFun v := ⟨g • v.val, hinv g v.val v.property⟩
      invFun v := ⟨g⁻¹ • v.val, hinv g⁻¹ v.val v.property⟩
      left_inv v := Subtype.ext (inv_smul_smul g v.val)
      right_inv v := Subtype.ext (smul_inv_smul g v.val) }
  equivE :=
    { toFun e := ⟨g • e.val, smul_mem_inducedDarts (hinv g) e.property⟩
      invFun e := ⟨g⁻¹ • e.val, smul_mem_inducedDarts (hinv g⁻¹) e.property⟩
      left_inv e := Subtype.ext (inv_smul_smul g e.val)
      right_inv e := Subtype.ext (smul_inv_smul g e.val) }
  map_src e := Subtype.ext (T.src_smul g e.val)
  map_rev e := Subtype.ext (T.rev_smul g e.val).symm

variable {C} in
/-- The automorphism given by `g` moves a vertex `v` of the induced subgraph to `g • v`. -/
@[simp] theorem induceAut_equivV_apply_val (hinv : ∀ g : G, ∀ v ∈ C, g • v ∈ C) (g : G)
    (v : (T.toSerreGraph.induce C).V) :
    ((T.induceAut C hinv g).equivV v).val = g • (Subtype.val v : T.V) := (rfl)

variable {C} in
/-- The automorphism given by `g` moves a dart `e` of the induced subgraph to `g • e`. -/
@[simp] theorem induceAut_equivE_apply_val (hinv : ∀ g : G, ∀ v ∈ C, g • v ∈ C) (g : G)
    (e : (T.toSerreGraph.induce C).E) :
    ((T.induceAut C hinv g).equivE e).val = g • (Subtype.val e : T.E) := (rfl)

/-- The restriction of a `G`-tree to a nonempty convex invariant set of vertices: the subtree
induced on the set, with the restricted action. -/
@[expose] def subtree (hC : T.IsConvex C) (hne : C.Nonempty) (hinv : ∀ g : G, ∀ v ∈ C, g • v ∈ C) :
    GTree.{u, v} G where
  toSerreGraph := T.toSerreGraph.induce C
  isTree := T.isTree.induce hC hne
  action :=
    { toFun := T.induceAut C hinv
      map_one' := SerreGraph.Iso.ext (fun _ => Subtype.ext (by simp))
        fun _ => Subtype.ext (by simp)
      map_mul' g h := SerreGraph.Iso.ext (fun _ => Subtype.ext (by simp [mul_smul]))
        fun _ => Subtype.ext (by simp [mul_smul]) }
  action_smul_ne_rev g e h := T.smul_ne_rev g e.val (by simpa using congrArg Subtype.val h)

variable {C} (hC : T.IsConvex C) (hne : C.Nonempty) (hinv : ∀ g : G, ∀ v ∈ C, g • v ∈ C)

/-- The underlying graph of an invariant subtree is the subgraph induced on its vertices. -/
@[simp] theorem subtree_toSerreGraph :
    (T.subtree C hC hne hinv).toSerreGraph = T.toSerreGraph.induce C := (rfl)

@[simp] theorem subtree_smul_vertex_val (g : G) (v : (T.subtree C hC hne hinv).V) :
    Subtype.val (g • v) = g • (Subtype.val v : T.V) :=
  T.induceAut_equivV_apply_val hinv g v

@[simp] theorem subtree_smul_dart_val (g : G) (e : (T.subtree C hC hne hinv).E) :
    Subtype.val (g • e) = g • (Subtype.val e : T.E) :=
  T.induceAut_equivE_apply_val hinv g e

/-- The stabilizer of a vertex of an invariant subtree is its stabilizer in the tree. -/
@[simp] theorem stabilizer_subtree_vertex (v : (T.subtree C hC hne hinv).V) :
    stabilizer G v = stabilizer G (Subtype.val v : T.V) := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← subtree_smul_vertex_val]
  exact Subtype.val_injective.eq_iff.symm

/-- The stabilizer of a dart of an invariant subtree is its stabilizer in the tree. -/
@[simp] theorem stabilizer_subtree_dart (e : (T.subtree C hC hne hinv).E) :
    stabilizer G e = stabilizer G (Subtype.val e : T.E) := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← subtree_smul_dart_val]
  exact Subtype.val_injective.eq_iff.symm

/-- The distance in an invariant subtree is the distance in the tree. -/
@[simp] theorem dist_subtree (a b : (T.subtree C hC hne hinv).V) :
    (T.subtree C hC hne hinv).dist a b = T.dist (Subtype.val a) (Subtype.val b) :=
  hC.dist_induce a b

end GTree

/-! ### Restriction to a subgroup and an invariant subtree -/

namespace GTree

variable {G : Type w} [Group G] (T : GTree.{u, v} G) (H : Subgroup G)

/-- The action of a subgroup `H` on the subtree spanned by a nonempty convex `H`-invariant set of
vertices. -/
@[expose] def restrict (C : Set T.V) (hC : T.IsConvex C) (hne : C.Nonempty)
    (hinv : ∀ h ∈ H, ∀ v ∈ C, h • v ∈ C) : GTree.{u, v} H :=
  (T.comap H.subtype).subtree C hC hne fun h v hv => hinv h h.property v hv

variable {T H} {C : Set T.V} (hC : T.IsConvex C) (hne : C.Nonempty)
  (hinv : ∀ h ∈ H, ∀ v ∈ C, h • v ∈ C)

/-- The underlying graph of the action of a subgroup on an invariant subtree is the subgraph
induced on its vertices. -/
@[simp] theorem restrict_toSerreGraph :
    (T.restrict H C hC hne hinv).toSerreGraph = T.toSerreGraph.induce C := (rfl)

/-- A vertex of an invariant subtree is a vertex of the invariant set. -/
theorem restrict_vertex_val_mem (v : (T.restrict H C hC hne hinv).V) :
    (Subtype.val v : T.V) ∈ C :=
  v.property

/-- A dart of an invariant subtree is a dart induced by the invariant set. -/
theorem restrict_dart_val_mem (e : (T.restrict H C hC hne hinv).E) :
    (Subtype.val e : T.E) ∈ T.inducedDarts C :=
  e.property

/-- An element of `H` moves a vertex of an invariant subtree as it moves it in the tree. -/
@[simp] theorem restrict_smul_vertex_val (h : H) (v : (T.restrict H C hC hne hinv).V) :
    Subtype.val (h • v) = (h : G) • (Subtype.val v : T.V) :=
  (T.comap H.subtype).subtree_smul_vertex_val hC hne _ h v

/-- An element of `H` moves a dart of an invariant subtree as it moves it in the tree. -/
@[simp] theorem restrict_smul_dart_val (h : H) (e : (T.restrict H C hC hne hinv).E) :
    Subtype.val (h • e) = (h : G) • (Subtype.val e : T.E) :=
  (T.comap H.subtype).subtree_smul_dart_val hC hne _ h e

/-- The stabilizer in `H` of a vertex of an invariant subtree is the preimage of its stabilizer
in `G`. -/
@[simp] theorem stabilizer_restrict_vertex (v : (T.restrict H C hC hne hinv).V) :
    stabilizer H v = (stabilizer G (Subtype.val v : T.V)).comap H.subtype :=
  ((T.comap H.subtype).stabilizer_subtree_vertex hC hne _ v).trans (stabilizer_comap_vertex _ _ _)

/-- The stabilizer in `H` of a dart of an invariant subtree is the preimage of its stabilizer
in `G`. -/
@[simp] theorem stabilizer_restrict_dart (e : (T.restrict H C hC hne hinv).E) :
    stabilizer H e = (stabilizer G (Subtype.val e : T.E)).comap H.subtype :=
  ((T.comap H.subtype).stabilizer_subtree_dart hC hne _ e).trans (stabilizer_comap_dart _ _ _)

/-- The stabilizer in `H` of a vertex of an invariant subtree is the intersection of `H` with its
stabilizer in `G`. -/
theorem map_stabilizer_restrict_vertex (v : (T.restrict H C hC hne hinv).V) :
    (stabilizer H v).map H.subtype = H ⊓ stabilizer G (Subtype.val v : T.V) := by
  rw [stabilizer_restrict_vertex, Subgroup.map_comap_eq, Subgroup.range_subtype]

/-- The stabilizer in `H` of a dart of an invariant subtree is the intersection of `H` with its
stabilizer in `G`. -/
theorem map_stabilizer_restrict_dart (e : (T.restrict H C hC hne hinv).E) :
    (stabilizer H e).map H.subtype = H ⊓ stabilizer G (Subtype.val e : T.E) := by
  rw [stabilizer_restrict_dart, Subgroup.map_comap_eq, Subgroup.range_subtype]

/-- The distance in an invariant subtree on which a subgroup acts is the distance in the tree. -/
@[simp] theorem dist_restrict (a b : (T.restrict H C hC hne hinv).V) :
    (T.restrict H C hC hne hinv).dist a b = T.dist (Subtype.val a) (Subtype.val b) :=
  (T.comap H.subtype).dist_subtree hC hne _ a b

end GTree

end TauCeti
