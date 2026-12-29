/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The rigidity matrix of a framework

A bar-joint framework in `ℝᵈ` is a simple graph `G` on a type `V` with a placement
`p : V → ℝᵈ` of its vertices; its edges are bars of fixed length. The rigidity matrix `R(G, p)`
has a row for each edge and `d` columns for each vertex. The row of the edge `uv` has the
coordinates of `p u - p v` in the columns of `u`, those of `p v - p u` in the columns of `v`, and
zeros elsewhere. It is half of the derivative at `p` of the map sending a placement to its squared
edge lengths, so its kernel consists of the infinitesimal motions of the framework which keep the
lengths of the bars to first order: the velocities `q` with `⟪p u - p v, q u - q v⟫ = 0` for every
edge `uv`.

## Main definitions

* `SimpleGraph.rigidityMatrix G p`: the rigidity matrix of the placement `p` of `G`.

## Main results

* `SimpleGraph.rigidityMatrix_apply_mk`: the row of `uv` is `(e_u - e_v) ⊗ (p u - p v)`.
* `SimpleGraph.rigidityMatrix_mulVec_apply_mk` and `SimpleGraph.rigidityMatrix_mulVec_eq_zero_iff`:
  the kernel of the rigidity matrix is the space of infinitesimal motions.
* `SimpleGraph.Hom.linearIndepOn_rigidityMatrix_image_iff`: along an injective homomorphism of
  graphs, linear independence of rows only depends on the edges and on the placement of their ends.

## References

* D. Garamvölgyi, T. Jordán, Cs. Király, S. Villányi, *Highly connected orientations from
  edge-disjoint rigid subgraphs*, Forum of Mathematics, Pi 13 (2025), §2.1.
-/

public section

open Matrix Set
open scoped InnerProductSpace

namespace SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) {H : SimpleGraph W}
  {d : ℕ}

/-- The rigidity matrix `R(G, p)` of a placement `p : V → ℝᵈ` of a simple graph `G`: its entry at
an edge `e` and a column `(w, k)` is the `k`-th coordinate of `p w - p w'` if `w` is an end of `e`
with other end `w'`, and `0` otherwise. -/
noncomputable def rigidityMatrix (p : V → EuclideanSpace ℝ (Fin d)) :
    Matrix G.edgeSet (V × Fin d) ℝ :=
  Matrix.of fun e wk ↦
    if h : wk.1 ∈ (e : Sym2 V) then p wk.1 wk.2 - p (Sym2.Mem.other h) wk.2 else 0

variable {G} {p : V → EuclideanSpace ℝ (Fin d)} {u v : V}

/-- The entry of the rigidity matrix in the column of an end `w` of an edge. -/
theorem rigidityMatrix_apply_of_mem {e : G.edgeSet} {w : V} (h : w ∈ (e : Sym2 V)) (k : Fin d) :
    G.rigidityMatrix p e (w, k) = p w k - p (Sym2.Mem.other h) k :=
  dite_eq_left h

/-- The rigidity matrix has zero entries in the columns of the vertices off an edge. -/
theorem rigidityMatrix_apply_of_notMem {e : G.edgeSet} {w : V} (h : w ∉ (e : Sym2 V))
    (k : Fin d) : G.rigidityMatrix p e (w, k) = 0 :=
  dite_eq_right h

/-- The row of the edge `uv` of the rigidity matrix is `(e_u - e_v) ⊗ (p u - p v)`. -/
@[simp]
theorem rigidityMatrix_apply_mk (h : s(u, v) ∈ G.edgeSet) (w : V) (k : Fin d) :
    G.rigidityMatrix p ⟨s(u, v), h⟩ (w, k) =
      (Pi.single u 1 - Pi.single v 1 : V → ℝ) w * (p u k - p v k) := by
  by_cases hw : w ∈ s(u, v)
  · rw [rigidityMatrix_apply_of_mem hw]
    have ho := Sym2.other_spec hw
    obtain rfl | rfl := Sym2.mem_iff.1 hw
    · rw [Sym2.congr_right.1 ho]
      simp [G.ne_of_adj h]
    · rw [Sym2.eq_swap, Sym2.congr_left] at ho
      rw [ho]
      simp [(G.ne_of_adj h).symm]
  · rw [rigidityMatrix_apply_of_notMem hw]
    rw [Sym2.mem_iff, not_or] at hw
    simp [hw.1, hw.2]

/-- The rigidity matrix sends a velocity `q` to the first-order change of half of the squared edge
lengths: its value at the edge `uv` is `⟪p u - p v, q u - q v⟫`. -/
theorem rigidityMatrix_mulVec_apply_mk [Fintype V] (h : s(u, v) ∈ G.edgeSet)
    (q : V → EuclideanSpace ℝ (Fin d)) :
    (G.rigidityMatrix p *ᵥ fun wk ↦ q wk.1 wk.2) ⟨s(u, v), h⟩ = ⟪p u - p v, q u - q v⟫_ℝ := by
  simp only [mulVec, dotProduct, rigidityMatrix_apply_mk, Fintype.sum_prod_type_right,
    PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.sub_apply, Pi.single_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- The kernel of the rigidity matrix is the space of infinitesimal motions of the framework, the
velocities `q` with `⟪p u - p v, q u - q v⟫ = 0` for every edge `uv`. -/
theorem rigidityMatrix_mulVec_eq_zero_iff [Fintype V] {q : V → EuclideanSpace ℝ (Fin d)} :
    (G.rigidityMatrix p *ᵥ fun wk ↦ q wk.1 wk.2) = 0 ↔
      ∀ u v, G.Adj u v → ⟪p u - p v, q u - q v⟫_ℝ = 0 := by
  refine ⟨fun hq u v h ↦ ?_, fun hq ↦ ?_⟩
  · rw [← rigidityMatrix_mulVec_apply_mk h, hq, Pi.zero_apply]
  · ext ⟨e, he⟩
    induction e with
    | _ u v => rw [rigidityMatrix_mulVec_apply_mk he, hq u v he, Pi.zero_apply]

/-! ### Injective homomorphisms of graphs -/

/-- Along an injective homomorphism `f` of graphs, the row of the edge `f e` at a placement `q` has,
in the columns of the image of `f`, the entries of the row of `e` at the placement `q ∘ f`. -/
theorem Hom.rigidityMatrix_mapEdgeSet_apply (f : G →g H) (hf : Function.Injective f)
    (q : W → EuclideanSpace ℝ (Fin d)) (e : G.edgeSet) (w : V) (k : Fin d) :
    H.rigidityMatrix q (f.mapEdgeSet e) (f w, k) = G.rigidityMatrix (q ∘ f) e (w, k) := by
  obtain ⟨e, he⟩ := e
  induction e with
  | _ u v =>
    refine (rigidityMatrix_apply_mk (f.map_adj he) _ _).trans ?_
    simp [rigidityMatrix_apply_mk he, Pi.single_apply, hf.eq_iff]

/-- Along an injective homomorphism `f` of graphs, a set of rows of the rigidity matrix of the
source at `q ∘ f` is linearly independent exactly when its image is at `q`. -/
theorem Hom.linearIndepOn_rigidityMatrix_image_iff (f : G →g H) (hf : Function.Injective f)
    (q : W → EuclideanSpace ℝ (Fin d)) {F : Set G.edgeSet} :
    LinearIndepOn ℝ (H.rigidityMatrix q).row (f.mapEdgeSet '' F) ↔
      LinearIndepOn ℝ (G.rigidityMatrix (q ∘ f)).row F := by
  have hinj : Function.Injective f.mapEdgeSet := Hom.mapEdgeSet.injective f hf
  have hg : Function.Injective (Prod.map f id : V × Fin d → W × Fin d) :=
    hf.prodMap Function.injective_id
  -- Restricting to the columns of the image of `f` sends the rows of `H` to the rows of `G`.
  have hres : LinearMap.funLeft ℝ ℝ (Prod.map f id) ∘ (H.rigidityMatrix q).row ∘ f.mapEdgeSet =
      (G.rigidityMatrix (q ∘ f)).row := by
    ext e ⟨w, k⟩
    exact f.rigidityMatrix_mapEdgeSet_apply hf q e w k
  -- The other columns are zero, so extending by zero sends them back.
  have hext : Function.ExtendByZero.linearMap ℝ ℝ (Prod.map f id) ∘ (G.rigidityMatrix (q ∘ f)).row =
      (H.rigidityMatrix q).row ∘ f.mapEdgeSet := by
    ext e ⟨w, k⟩
    rw [Function.comp_apply, Function.ExtendByZero.linearMap_apply]
    by_cases hw : ∃ a, f a = w
    · obtain ⟨a, rfl⟩ := hw
      exact (hg.extend_apply _ _ (a, k)).trans (f.rigidityMatrix_mapEdgeSet_apply hf q e a k).symm
    · rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hw ⟨a.1, congrArg Prod.fst ha⟩]
      have hmem : w ∉ (f.mapEdgeSet e : Sym2 W) := fun hmem ↦
        hw ((Sym2.mem_map.1 hmem).imp fun _ ↦ And.right)
      exact (rigidityMatrix_apply_of_notMem hmem k).symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact .of_comp (Function.ExtendByZero.linearMap ℝ ℝ (Prod.map f id))
      (hext ▸ h.comp_of_image hinj.injOn)
  · exact .image_of_comp _ _ (.of_comp (LinearMap.funLeft ℝ ℝ (Prod.map f id)) (hres ▸ h))

end SimpleGraph
