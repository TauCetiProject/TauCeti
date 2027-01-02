/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Topology.Order
public import TauCeti.Combinatorics.CombinatorialMap.Rooted.Basic

/-!
# Finite rooted maps

A *finite rooted map* is a finite connected map with a distinguished dart, the root, up to the
bijections of the darts that preserve the root. With `n + 1` edges, its darts can be numbered by
`Fin (2 * (n + 1))` with the root at `0`, so these maps are the rooted classes
`TauCeti.RootedClassOf n` of connected maps on this type. The *vertex map*, with one vertex and no
edge, has no dart and is added separately: a term of `TauCeti.RootedMap` is the vertex map
`RootedMap.vertexMap` or the finite rooted map `RootedMap.ofClass c` of a class
`c : RootedClassOf n`.

There are countably many finite rooted maps. The type carries the discrete topology and the
σ-algebra of all sets. The finite rooted maps are the values of the balls of a locally finite
rooted map in the local topology.

A class `c` has a chosen representative `c.rep`, a connected map on `Fin (2 * (n + 1))`. The maps of
the class are the images of `c.rep` under the relabellings that fix the root `0`.

## Main definitions

* `TauCeti.rootDart`: the root `0` of a map on `Fin (2 * (n + 1))`.
* `TauCeti.RootedClassOf`: the rooted connected maps with `n + 1` edges, with the representative
  `TauCeti.RootedClassOf.rep`.
* `TauCeti.RootedMap`: the finite rooted maps, with the vertex map.
* `TauCeti.RootedMap.equivOption`: the finite rooted maps are the vertex map and the pairs of a
  number `n` and a class in `RootedClassOf n`.
* `TauCeti.RootedMap.IsPlanar`, `TauCeti.RootedMap.vertexCount`: planarity and the number of
  vertices, computed on any representative. The vertex map is planar with one vertex.
* `TauCeti.RootedMap.edgeCount`, `TauCeti.RootedMap.rootFaceDegree`: the number of edges and the
  degree of the root face. Both are `0` for the vertex map.

## Main statements

* `TauCeti.RootedClassOf.eq_iff_exists_transport_rep_eq`: two classes are equal iff a relabelling
  fixing the root carries the representative of one to that of the other.
* `TauCeti.RootedClassOf.exists_transport_rep_mk`: a connected map is the image of the
  representative of its class under a relabelling fixing the root.

## References

* N. Curien, *Peeling random planar maps*, École d'Été de Probabilités de Saint-Flour XLIX (2019),
  Lecture Notes in Math. 2335, Springer, 2023, §2.1.2, pp. 31–33 (finite rooted maps and the vertex
  map in the local topology).
-/

open Equiv

public section

namespace TauCeti

/-- The root `0` of a map with `n + 1` edges on the darts `Fin (2 * (n + 1))`. -/
abbrev rootDart (n : ℕ) : Fin (2 * (n + 1)) := 0

/-- The *rooted connected maps with `n + 1` edges*: the rooted classes of connected maps on
`Fin (2 * (n + 1))`, rooted at `0`. -/
abbrev RootedClassOf (n : ℕ) : Type :=
  CombinatorialMap.RootedClass (fun M : CombinatorialMap (Fin (2 * (n + 1))) ↦ M.IsConnected)
    (rootDart n)

namespace RootedClassOf

variable {n : ℕ}

/-- The chosen representative of a rooted class. -/
noncomputable def rep (c : RootedClassOf n) : CombinatorialMap (Fin (2 * (n + 1))) := c.out.val

/-- The representative of a rooted class is the map chosen by
`TauCeti.CombinatorialMap.RootedClass.out`. -/
theorem rep_def (c : RootedClassOf n) : c.rep = c.out.val := (rfl)

/-- The representative of a rooted class is connected. -/
theorem isConnected_rep (c : RootedClassOf n) : c.rep.IsConnected := c.out.property

/-- The class of the representative of `c` is `c`. -/
@[simp]
theorem mk_rep (c : RootedClassOf n) :
    CombinatorialMap.RootedClass.mk (rootDart n) ⟨c.rep, c.isConnected_rep⟩ = c :=
  c.mk_out

/-- Two rooted classes are equal iff a relabelling that fixes the root carries the representative
of the first to that of the second. -/
theorem eq_iff_exists_transport_rep_eq {c c' : RootedClassOf n} :
    c = c' ↔ ∃ τ : Perm (Fin (2 * (n + 1))), τ (rootDart n) = rootDart n ∧
      c.rep.transport τ = c'.rep := by
  simpa [rep] using CombinatorialMap.RootedClass.eq_iff_exists_smul_out_eq (c := c) (c' := c')

/-- A connected map is the image of the representative of its rooted class under a relabelling that
fixes the root. -/
theorem exists_transport_rep_mk
    (M : {M : CombinatorialMap (Fin (2 * (n + 1))) // M.IsConnected}) :
    ∃ τ : Perm (Fin (2 * (n + 1))), τ (rootDart n) = rootDart n ∧
      (rep (CombinatorialMap.RootedClass.mk (rootDart n) M)).transport τ = M.val := by
  simpa [rep] using CombinatorialMap.RootedClass.exists_smul_out_mk (r := rootDart n) M

end RootedClassOf

/-- The *finite rooted maps*, up to the bijections of the darts that preserve the root: the vertex
map and, for each `n`, the rooted connected maps with `n + 1` edges. -/
inductive RootedMap : Type
  /-- The *vertex map*, with one vertex and no edge. It has no dart, hence no root dart. -/
  | vertexMap : RootedMap
  /-- The finite rooted map given by a rooted class of connected maps with `n + 1` edges. -/
  | ofClass {n : ℕ} (c : RootedClassOf n) : RootedMap

namespace RootedMap

/-- A finite rooted map is the vertex map or, for a unique `n`, a rooted connected map with `n + 1`
edges. The vertex map corresponds to `none`. -/
def equivOption : RootedMap ≃ Option (Σ n : ℕ, RootedClassOf n) where
  toFun
    | vertexMap => none
    | ofClass c => some ⟨_, c⟩
  invFun
    | none => vertexMap
    | some x => ofClass x.2
  left_inv b := by cases b <;> rfl
  right_inv x := by cases x <;> rfl

/-- The vertex map corresponds to `none`. -/
@[simp]
theorem equivOption_vertexMap : equivOption vertexMap = none := (rfl)

/-- The finite rooted map of a class corresponds to this class. -/
@[simp]
theorem equivOption_ofClass {n : ℕ} (c : RootedClassOf n) :
    equivOption (ofClass c) = some ⟨n, c⟩ := (rfl)

/-- The option `none` corresponds to the vertex map. -/
@[simp]
theorem equivOption_symm_none : equivOption.symm none = vertexMap := (rfl)

/-- A class corresponds to its finite rooted map. -/
@[simp]
theorem equivOption_symm_some (x : Σ n : ℕ, RootedClassOf n) :
    equivOption.symm (some x) = ofClass x.2 := (rfl)

/-- There are countably many finite rooted maps. -/
instance : Countable RootedMap := equivOption.countable_iff.2 inferInstance

/-- The set of finite rooted maps has the discrete topology. -/
instance : TopologicalSpace RootedMap := ⊥

instance : DiscreteTopology RootedMap := ⟨rfl⟩

/-- Every set of finite rooted maps is measurable. -/
instance : MeasurableSpace RootedMap := ⊤

instance : DiscreteMeasurableSpace RootedMap :=
  inferInstanceAs (@DiscreteMeasurableSpace RootedMap ⊤)

/-! ### Planarity and the number of vertices -/

variable {n : ℕ} {c : RootedClassOf n}
  {M : {M : CombinatorialMap (Fin (2 * (n + 1))) // M.IsConnected}}

/-- A finite rooted map is *planar* if it is the vertex map or its representative is planar. -/
def IsPlanar : RootedMap → Prop
  | vertexMap => True
  | ofClass c => c.rep.IsPlanar

/-- The vertex map is planar. -/
@[simp]
theorem isPlanar_vertexMap : vertexMap.IsPlanar := trivial

/-- A rooted class is planar iff its chosen representative is planar. -/
@[simp]
theorem isPlanar_ofClass_iff : (ofClass c).IsPlanar ↔ c.rep.IsPlanar := Iff.rfl

/-- A connected map represents a planar rooted map iff it is planar. -/
@[simp↓]
theorem isPlanar_ofClass_mk_iff :
    (ofClass (CombinatorialMap.RootedClass.mk (rootDart n) M)).IsPlanar ↔ M.val.IsPlanar := by
  obtain ⟨τ, -, hM⟩ := RootedClassOf.exists_transport_rep_mk M
  rw [isPlanar_ofClass_iff, ← hM, CombinatorialMap.isPlanar_transport_iff]

/-- The number of vertices of a finite rooted map, counting the isolated vertex of the
vertex map. -/
noncomputable def vertexCount : RootedMap → ℕ
  | vertexMap => 1
  | ofClass c => c.rep.vertexCount

/-- The vertex map has one vertex. -/
@[simp]
theorem vertexCount_vertexMap : vertexMap.vertexCount = 1 := (rfl)

/-- The vertex count of a rooted class is the vertex count of its chosen representative. -/
@[simp]
theorem vertexCount_ofClass (c : RootedClassOf n) :
    (ofClass c).vertexCount = c.rep.vertexCount := (rfl)

/-- The vertex count of a rooted map can be computed on any representative. -/
@[simp↓]
theorem vertexCount_ofClass_mk :
    (ofClass (CombinatorialMap.RootedClass.mk (rootDart n) M)).vertexCount = M.val.vertexCount := by
  obtain ⟨τ, -, hM⟩ := RootedClassOf.exists_transport_rep_mk M
  rw [vertexCount_ofClass, ← hM, CombinatorialMap.vertexCount_transport]

/-- Every finite rooted map has a vertex. -/
theorem vertexCount_pos (b : RootedMap) : 0 < b.vertexCount := by
  cases b with
  | vertexMap => simp
  | ofClass c =>
    rw [vertexCount_ofClass, CombinatorialMap.vertexCount_def]
    exact c.rep.σ.orbitCount_pos

/-! ### The number of edges and the degree of the root face -/

/-- The number of edges of a finite rooted map. The vertex map has none. -/
def edgeCount : RootedMap → ℕ
  | vertexMap => 0
  | ofClass (n := n) _ => n + 1

/-- The vertex map has no edge. -/
@[simp]
theorem edgeCount_vertexMap : vertexMap.edgeCount = 0 := (rfl)

/-- A rooted class of maps on `Fin (2 * (n + 1))` has `n + 1` edges. -/
@[simp]
theorem edgeCount_ofClass (c : RootedClassOf n) : (ofClass c).edgeCount = n + 1 := (rfl)

/-- The vertex map is the only finite rooted map without edges. -/
@[simp]
theorem edgeCount_eq_zero_iff {b : RootedMap} : b.edgeCount = 0 ↔ b = vertexMap := by
  cases b <;> simp

/-- The degree of the root face of a finite rooted map. The vertex map has no dart, and its only
face has degree `0`. -/
noncomputable def rootFaceDegree : RootedMap → ℕ
  | vertexMap => 0
  | ofClass c => CombinatorialMap.RootedClass.rootFaceDegree c

/-- The face of the vertex map has degree `0`. -/
@[simp]
theorem rootFaceDegree_vertexMap : vertexMap.rootFaceDegree = 0 := (rfl)

/-- The degree of the root face of a rooted class. -/
@[simp]
theorem rootFaceDegree_ofClass (c : RootedClassOf n) :
    (ofClass c).rootFaceDegree = CombinatorialMap.RootedClass.rootFaceDegree c := (rfl)

end RootedMap

end TauCeti
