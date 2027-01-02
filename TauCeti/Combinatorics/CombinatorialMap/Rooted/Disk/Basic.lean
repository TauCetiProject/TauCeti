/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Rooted.Finite
public import TauCeti.Combinatorics.CombinatorialMap.SimpleBoundary

/-!
# Rooted triangulations of a polygon

`TauCeti.diskSet n p` consists of the finite rooted planar maps with a simple root face of
degree `p`, triangular remaining faces and `n` vertices off the root face. The vertex map has no
root dart and is excluded. Each disk has `2 * p + 3 * n - 3` edges by Euler's formula, so the set
is finite and its cardinality is `TauCeti.triangulationCount n p`, the count on that fixed dart
type up to relabellings fixing the root. When `2 * p + 3 * n < 4`, the set is empty.

## Main definitions

* `TauCeti.diskSet`, `TauCeti.triangulationCount`: the set of these maps and their number.

## Main statements

* `TauCeti.mem_diskSet_iff`: the members of `diskSet n p` are the classes of the planar
  triangulations of the `p`-gon on the dart type with `2 * p + 3 * n - 3` edges.
* `TauCeti.isPlanar_of_mem_diskSet`, `TauCeti.vertexCount_of_mem_diskSet`: the members of
  `diskSet n p` are planar with `n + p` vertices.
* `TauCeti.ncard_diskSet`: `diskSet n p` is finite with `triangulationCount n p` elements.

## References

* M. Krikun, *Explicit enumeration of triangulations with multiple boundaries*, Electron. J.
  Combin. 14 (2007), R61, §1 (rooted triangulations with simple boundary and the single-edge disk).
-/

open Set

public section

namespace TauCeti

open CombinatorialMap

/-- The finite rooted planar maps with a simple root face of degree `p`, triangular other faces
and `n` inner vertices. The vertex map is excluded. -/
def diskSet (n p : ℕ) : Set RootedMap :=
  {b | match b with
    | .vertexMap => False
    | .ofClass c => c.rep.IsPlanar ∧ c.rep.IsSimpleBoundaryTriangulation (rootDart _) p ∧
        c.rep.vertexCount = n + p}

/-- The vertex map has no root face and belongs to no disk set. -/
@[simp]
theorem vertexMap_notMem_diskSet (n p : ℕ) : RootedMap.vertexMap ∉ diskSet n p :=
  id

/-- Membership in the disk set can be read on a class's chosen representative. -/
@[simp]
theorem ofClass_mem_diskSet_iff {n p k : ℕ} (c : RootedClassOf k) :
    RootedMap.ofClass c ∈ diskSet n p ↔
      c.rep.IsPlanar ∧ c.rep.IsSimpleBoundaryTriangulation (rootDart k) p ∧
        c.rep.vertexCount = n + p :=
  Iff.rfl

/-- Membership in the disk set can be read on any representative. -/
@[simp↓]
theorem ofClass_mk_mem_diskSet_iff {n p k : ℕ}
    (M : {M : CombinatorialMap (Fin (2 * (k + 1))) // M.IsConnected}) :
    RootedMap.ofClass (RootedClass.mk (rootDart k) M) ∈ diskSet n p ↔
      M.val.IsPlanar ∧ M.val.IsSimpleBoundaryTriangulation (rootDart k) p ∧
        M.val.vertexCount = n + p := by
  obtain ⟨τ, hτ, hM⟩ := RootedClassOf.exists_transport_rep_mk M
  have hr : τ.symm (rootDart k) = rootDart k := τ.symm_apply_eq.2 hτ.symm
  rw [ofClass_mem_diskSet_iff, ← hM]
  simp only [isPlanar_transport_iff, isSimpleBoundaryTriangulation_transport_iff,
    vertexCount_transport, hr]

/-- The members of the disk sets are planar. -/
theorem isPlanar_of_mem_diskSet {n p : ℕ} {b : RootedMap} (hb : b ∈ diskSet n p) :
    b.IsPlanar := by
  cases b with
  | vertexMap => exact RootedMap.isPlanar_vertexMap
  | ofClass c => exact RootedMap.isPlanar_ofClass_iff.2 ((ofClass_mem_diskSet_iff c).1 hb).1

/-- The members of `diskSet n p` have `n + p` vertices: `n` inner ones and `p` on the root face. -/
theorem vertexCount_of_mem_diskSet {n p : ℕ} {b : RootedMap} (hb : b ∈ diskSet n p) :
    b.vertexCount = n + p := by
  cases b with
  | vertexMap => exact (vertexMap_notMem_diskSet n p hb).elim
  | ofClass c => rw [RootedMap.vertexCount_ofClass, ((ofClass_mem_diskSet_iff c).1 hb).2.2]

/-- The number of rooted planar triangulations of the `p`-gon with `n` inner vertices, using
`2 * p + 3 * n - 3` edges and fixing dart `0` as the root. It is zero when
`2 * p + 3 * n < 4`. -/
noncomputable def triangulationCount (n p : ℕ) : ℕ :=
  if h : 4 ≤ 2 * p + 3 * n then
    let r : Fin (2 * (2 * p + 3 * n - 3)) := ⟨0, by omega⟩
    Nat.card (RootedClass (fun M ↦ M.IsPlanar ∧ M.IsSimpleBoundaryTriangulation r p) r)
  else 0

/-- The count is the cardinality of the rooted classes on `Fin N`, where `N` is the number of darts
of these triangulations, for any root `r`. The equation for `N` is a hypothesis, so that `N` can be
a numeral or `2 * (k + 1)`. The existence of `r` makes `N` positive. -/
theorem triangulationCount_eq_natCard {n p N : ℕ} {r : Fin N} (hN : N = 2 * (2 * p + 3 * n - 3)) :
    triangulationCount n p = Nat.card (RootedClass (fun M ↦ M.IsPlanar ∧
      M.IsSimpleBoundaryTriangulation r p) r) := by
  subst hN
  have h : 4 ≤ 2 * p + 3 * n := by have := r.pos; omega
  let r₀ : Fin (2 * (2 * p + 3 * n - 3)) := ⟨0, r.pos⟩
  let e : Equiv.Perm (Fin (2 * (2 * p + 3 * n - 3))) := Equiv.swap r₀ r
  have he : e r₀ = r := Equiv.swap_apply_left r₀ r
  -- Exchanging the darts `r₀` and `r` carries the triangulations rooted at `r₀` to those at `r`.
  have hP (M : CombinatorialMap (Fin (2 * (2 * p + 3 * n - 3)))) :
      M.IsPlanar ∧ M.IsSimpleBoundaryTriangulation r₀ p ↔
        (M.transport e).IsPlanar ∧ (M.transport e).IsSimpleBoundaryTriangulation r p := by
    rw [isPlanar_transport_iff, isSimpleBoundaryTriangulation_transport_iff,
      e.symm_apply_eq.2 he.symm]
  have hCard := Nat.card_congr (RootedClass.transportEquiv
    (P' := fun M ↦ M.IsPlanar ∧ M.IsSimpleBoundaryTriangulation r p) e hP r₀)
  rw [he] at hCard
  rw [← hCard, triangulationCount, dite_eq_left h]

/-- The triangulation count is zero when the required edge count is below one. -/
theorem triangulationCount_eq_zero_of_lt {n p : ℕ} (h : 2 * p + 3 * n < 4) :
    triangulationCount n p = 0 := by
  simp [triangulationCount, h.not_ge]

/-- Membership in the disk set of the class of a map with `k + 1` edges, with the condition on
the number of vertices replaced by the condition `k + 1 = 2 * p + 3 * n - 3` on the number of
edges. -/
theorem ofClass_mk_mem_diskSet_iff_add_four_eq {n p k : ℕ}
    (M : {M : CombinatorialMap (Fin (2 * (k + 1))) // M.IsConnected}) :
    RootedMap.ofClass (RootedClass.mk (rootDart k) M) ∈ diskSet n p ↔
      M.val.IsPlanar ∧ M.val.IsSimpleBoundaryTriangulation (rootDart k) p ∧
        k + 4 = 2 * p + 3 * n := by
  rw [ofClass_mk_mem_diskSet_iff]
  refine and_congr_right fun hP ↦ and_congr_right fun hT ↦ ?_
  have hE := M.val.edgeCount_add_faceDegree_add_three hP.eulerChar_eq_two hT.faceDegree_eq_three
  rw [edgeCount_fin, hT.faceDegree_root] at hE
  omega

/-- A rooted class of maps with `k + 1` edges in `diskSet n p` has `2 * p + 3 * n - 3` edges. -/
theorem add_four_eq_of_ofClass_mem_diskSet {n p k : ℕ} {c : RootedClassOf k}
    (hc : RootedMap.ofClass c ∈ diskSet n p) : k + 4 = 2 * p + 3 * n := by
  rw [← c.mk_rep, ofClass_mk_mem_diskSet_iff_add_four_eq] at hc
  exact hc.2.2

/-- The members of the disk set are the classes of the planar triangulations of the `p`-gon with
simple boundary that have `k + 1 = 2 * p + 3 * n - 3` edges. -/
theorem mem_diskSet_iff {n p : ℕ} {b : RootedMap} :
    b ∈ diskSet n p ↔ ∃ k, k + 4 = 2 * p + 3 * n ∧
      ∃ M : {M : CombinatorialMap (Fin (2 * (k + 1))) // M.IsConnected},
        M.val.IsPlanar ∧ M.val.IsSimpleBoundaryTriangulation (rootDart k) p ∧
          RootedMap.ofClass (RootedClass.mk (rootDart k) M) = b := by
  refine ⟨fun hb ↦ ?_, ?_⟩
  · cases b with
    | vertexMap => simp at hb
    | @ofClass k c =>
      have hc := (ofClass_mem_diskSet_iff c).1 hb
      exact ⟨k, add_four_eq_of_ofClass_mem_diskSet hb, ⟨c.rep, c.isConnected_rep⟩, hc.1, hc.2.1,
        congrArg _ c.mk_rep⟩
  · rintro ⟨k, hk, M, hP, hT, rfl⟩
    exact (ofClass_mk_mem_diskSet_iff_add_four_eq M).2 ⟨hP, hT, hk⟩

/-- If the required edge count is below one, the disk set is empty. -/
theorem diskSet_eq_empty_of_lt {n p : ℕ} (h : 2 * p + 3 * n < 4) :
    diskSet n p = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun b hb ↦ ?_
  obtain ⟨k, hk, -⟩ := mem_diskSet_iff.1 hb
  omega

/-- There are no rooted polygon triangulations of perimeter zero. -/
@[simp]
theorem diskSet_zero_right (n : ℕ) : diskSet n 0 = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun b hb ↦ ?_
  obtain ⟨k, -, M, -, hT, -⟩ := mem_diskSet_iff.1 hb
  exact not_isSimpleBoundaryTriangulation_zero hT

/-- Every disk set is finite and its cardinality is the number of rooted triangulations with
the specified inner vertex count and perimeter. -/
theorem ncard_diskSet (n p : ℕ) :
    (diskSet n p).Finite ∧ (diskSet n p).ncard = triangulationCount n p := by
  by_cases h : 4 ≤ 2 * p + 3 * n
  · let k := 2 * p + 3 * n - 4
    let S : Set (RootedClassOf k) := {c | RootedMap.ofClass c ∈ diskSet n p}
    have hImage : diskSet n p = RootedMap.ofClass '' S := by
      refine Subset.antisymm ?_ ?_
      · intro b hb
        cases b with
        | vertexMap => simp at hb
        | @ofClass j c =>
          have hIndex := add_four_eq_of_ofClass_mem_diskSet hb
          have hj : j = k := by dsimp [k]; omega
          subst j
          exact ⟨c, hb, rfl⟩
      · rintro b ⟨c, hc, he⟩
        exact he ▸ hc
    have hLift (M : {M : CombinatorialMap (Fin (2 * (k + 1))) // M.IsConnected}) :
        M.val.IsPlanar ∧ M.val.IsSimpleBoundaryTriangulation (rootDart k) p ↔
          RootedClass.mk (rootDart k) M ∈ S := by
      rw [Set.mem_ofPred, ofClass_mk_mem_diskSet_iff_add_four_eq]
      have hk : k + 4 = 2 * p + 3 * n := by dsimp [k]; omega
      simp only [hk, and_true]
    let e := RootedClass.equivSubtype
      (Q := fun M ↦ M.IsPlanar ∧ M.IsSimpleBoundaryTriangulation (rootDart k) p)
      (fun {_} hM ↦ hM.1.isConnected) hLift
    have hCard := Nat.card_congr e.symm
    rw [hImage]
    refine ⟨(Set.toFinite S).image _, ?_⟩
    rw [ncard_image_of_injective S (fun _ _ hEq ↦ by cases hEq; rfl)]
    rw [triangulationCount_eq_natCard (r := rootDart k) (by dsimp [k]; omega),
      ← Nat.card_coe_set_eq S]
    exact hCard
  · have hlt : 2 * p + 3 * n < 4 := Nat.lt_of_not_ge h
    rw [diskSet_eq_empty_of_lt hlt, triangulationCount_eq_zero_of_lt hlt]
    simp

/-- The rooted triangulation count vanishes at perimeter zero. -/
@[simp]
theorem triangulationCount_zero_right (n : ℕ) : triangulationCount n 0 = 0 := by
  rw [← (ncard_diskSet n 0).2, diskSet_zero_right, ncard_empty]

end TauCeti
