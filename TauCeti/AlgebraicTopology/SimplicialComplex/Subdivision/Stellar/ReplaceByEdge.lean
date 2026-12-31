/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.AlgebraicTopology.SimplicialComplex.Graph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Replacing a vertex of a simplicial complex by an edge

Starring an edge `{a, b}` of a complex at a new vertex `v` replaces the edge by the path from `a`
through `v` to `b`. This file defines the inverse operation for an arbitrary precomplex: delete `v`
and insert the edge `{a, b}`. If the only faces through `v` are `{v}`, `{v, a}` and `{v, b}`, and
`{a, b}` is not a face, then the original complex is the stellar subdivision of the new one.

## Main definitions

* `PreAbstractSimplicialComplex.replaceByEdge`: delete a vertex `v` and insert an edge `{a, b}`.

## Main results

* `PreAbstractSimplicialComplex.stellarSubdivision_replaceByEdge`: starring the inserted edge at `v`
  recovers the original complex.
* `PreAbstractSimplicialComplex.reachable_replaceByEdge`: if `a` and `b` are the only neighbours of
  `v`, then vertices other than `v` that were joined by a walk along edges remain so.
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {v a b : ι}

/-- The complex obtained from `K` by deleting the vertex `v` and inserting the edge `{a, b}` with
its endpoints. -/
def replaceByEdge (K : PreAbstractSimplicialComplex ι) (v a b : ι) :
    PreAbstractSimplicialComplex ι :=
  deletion K {v} ⊔ simplex {a, b}

/-- The faces of `replaceByEdge K v a b` are the faces of `K` that avoid `v`, and the nonempty
subsets of `{a, b}`. -/
@[simp]
theorem mem_replaceByEdge {σ : Finset ι} :
    σ ∈ replaceByEdge K v a b ↔ σ ∈ K ∧ v ∉ σ ∨ σ.Nonempty ∧ σ ⊆ {a, b} := by
  rw [replaceByEdge, mem_sup, mem_deletion, singleton_subset_iff, mem_simplex]

/-- The replaced vertex does not belong to `replaceByEdge K v a b`. -/
theorem singleton_notMem_replaceByEdge (ha : a ≠ v) (hb : b ≠ v) :
    ({v} : Finset ι) ∉ replaceByEdge K v a b := by
  simp [mem_replaceByEdge, ha.symm, hb.symm]

/-- Replacing a vertex by an edge preserves finiteness. -/
theorem finite_faces_replaceByEdge (hK : K.faces.Finite) :
    (replaceByEdge K v a b).faces.Finite := by
  refine (hK.union (finite_faces_simplex {a, b})).subset fun σ hσ => ?_
  exact (mem_replaceByEdge.mp hσ).imp And.left mem_simplex.mpr

/-- **Undoing a subdivision of an edge.** If the only faces of `K` through `v` are `{v}`, `{v, a}`
and `{v, b}`, and `{a, b}` is not a face, then `K` is recovered from `replaceByEdge K v a b` by
starring the edge `{a, b}` at `v`. -/
theorem stellarSubdivision_replaceByEdge
    (hv : ∀ σ : Finset ι, v ∈ σ → (σ ∈ K ↔ σ = {v} ∨ σ = {v, a} ∨ σ = {v, b}))
    (hKab : ({a, b} : Finset ι) ∉ K) :
    stellarSubdivision (replaceByEdge K v a b) {a, b} v = K := by
  have haK : ({a} : Finset ι) ∈ K :=
    singleton_mem_of_mem ((hv {v, a} (by simp)).mpr (by simp)) (by simp)
  have hbK : ({b} : Finset ι) ∈ K :=
    singleton_mem_of_mem ((hv {v, b} (by simp)).mpr (by simp)) (by simp)
  -- The three vertices are different, because `{a, b}` is not a face.
  have hab : a ≠ b := by
    rintro rfl
    exact hKab (by simpa using haK)
  have hav : a ≠ v := by
    rintro rfl
    exact hKab ((hv _ (by simp)).mpr (by simp))
  have hbv : b ≠ v := by
    rintro rfl
    exact hKab ((hv _ (by simp)).mpr (by simp [pair_comm]))
  refine SetLike.ext fun σ => ?_
  by_cases hvσ : v ∈ σ
  · obtain ⟨ρ, hvρ, rfl⟩ : ∃ ρ, v ∉ ρ ∧ insert v ρ = σ :=
      ⟨σ.erase v, notMem_erase v σ, insert_erase hvσ⟩
    rw [insert_mem_stellarSubdivision_iff hvρ, hv _ hvσ, mem_replaceByEdge]
    have hins {τ : Finset ι} (hτ : v ∉ τ) : insert v ρ = insert v τ ↔ ρ = τ :=
      ⟨fun h => by rw [← erase_insert hvρ, h, erase_insert hτ], fun h => h ▸ rfl⟩
    rw [← insert_empty_eq v, hins (notMem_empty v), hins (by simpa using hav.symm),
      hins (by simpa using hbv.symm)]
    constructor
    · rintro ⟨hsub, ⟨hK, -⟩ | ⟨-, hρ⟩⟩
      · exact absurd ((K.isRelLowerSet_faces hK).2 subset_union_right (insert_nonempty a {b})) hKab
      · have := subset_union_left.trans hρ
        grind
    · rintro (rfl | rfl | rfl) <;> grind
  · rw [mem_stellarSubdivision_iff_of_notMem hvσ, mem_replaceByEdge]
    constructor
    · rintro ⟨⟨hσ, -⟩ | ⟨hne, hσ⟩, hsub⟩
      · exact hσ
      · have : σ = {a} ∨ σ = {b} := by
          obtain ⟨x, hx⟩ := hne
          grind
        rcases this with rfl | rfl <;> assumption
    · exact fun hσ => ⟨.inl ⟨hσ, hvσ⟩, fun hsub =>
        hKab ((K.isRelLowerSet_faces hσ).2 hsub (insert_nonempty a {b}))⟩

/-- If the only neighbours of `v` in `K` are `a` and `b`, then any two vertices other than `v` that
are joined by a walk in the edge graph of `K` are still joined in that of
`replaceByEdge K v a b`. -/
theorem reachable_replaceByEdge
    (hv : ∀ w, K.edgeGraph.Adj v w → w = a ∨ w = b) {x y : ι} (hx : x ≠ v) (hy : y ≠ v)
    (h : K.edgeGraph.Reachable x y) : (replaceByEdge K v a b).edgeGraph.Reachable x y := by
  have hE : (replaceByEdge K v a b).edgeGraph.Reachable a b := by
    rcases eq_or_ne a b with rfl | hab
    · exact .rfl
    exact SimpleGraph.Adj.reachable ((edgeGraph_adj _ a b).mpr
      ⟨hab, mem_replaceByEdge.mpr (.inr ⟨insert_nonempty a {b}, Subset.rfl⟩)⟩)
  -- Moving `v` to `a` sends each edge of `K` to two joined vertices.
  have hstep : ∀ u w, K.edgeGraph.Adj u w → (replaceByEdge K v a b).edgeGraph.Reachable
      (if u = v then a else u) (if w = v then a else w) := by
    intro u w huw
    split_ifs with hu hw hw
    · exact .rfl
    · rcases hv w (hu ▸ huw) with rfl | rfl
      exacts [.rfl, hE]
    · rcases hv u (hw ▸ huw.symm) with rfl | rfl
      exacts [.rfl, hE.symm]
    · obtain ⟨hne, huw⟩ := (edgeGraph_adj K u w).mp huw
      exact SimpleGraph.Adj.reachable ((edgeGraph_adj _ u w).mpr
        ⟨hne, mem_replaceByEdge.mpr (.inl ⟨huw, by simp [Ne.symm hu, Ne.symm hw]⟩)⟩)
  -- So the component of the image of a vertex is constant along the edges of `K`.
  have hcomp := h.apply_eq_apply
    (f := fun u => (replaceByEdge K v a b).edgeGraph.connectedComponentMk (if u = v then a else u))
    fun u w huw => SimpleGraph.ConnectedComponent.sound (hstep u w huw)
  simpa [hx, hy] using hcomp

end PreAbstractSimplicialComplex
