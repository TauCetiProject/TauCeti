/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Signed
public import TauCeti.Combinatorics.SimpleGraph.Covering
public import TauCeti.Combinatorics.SimpleGraph.TensorProduct

import TauCeti.LinearAlgebra.Matrix.Charpoly.Block

/-!
# 2-lifts of graphs and their spectra

A signing `s : G.edgeSet → ℤˣ` of a simple graph `G` determines its *2-lift* `G.twoLift s`, a
graph on `V × Bool` with two vertices `(v, false)` and `(v, true)` over every vertex `v` of `G`.
An edge `uv` with `s(uv) = 1` lifts to the two edges `(u, b) ~ (v, b)`, and an edge with
`s(uv) = -1` to the two edges `(u, b) ~ (v, !b)`. The all-`1` signing gives two disjoint copies of
`G`, and the all-`-1` signing its bipartite double cover `G × K₂`.

The projection `(v, b) ↦ v` is a covering, so a 2-lift of a `d`-regular graph is `d`-regular, and
colourings of `G` pull back to the lift along it (`SimpleGraph.Colorable.of_hom`). The adjacency
spectrum of the lift is that of `G` together with that of the signed adjacency matrix of `s`
(Bilu–Linial): ordering the vertices as the two sheets, the adjacency matrix of the lift is the
block matrix `[[A₁, A₂], [A₂, A₁]]`, where `A₁` and `A₂` are the adjacency matrices of the edges
signed `1` and `-1`, so that `A₁ + A₂ = A` and `A₁ - A₂ = A_s`. This is how Marcus, Spielman and
Srivastava build bipartite Ramanujan graphs of every degree: a signing whose signed adjacency
matrix has small eigenvalues gives a lift whose new eigenvalues are small.

## Main definitions

* `SimpleGraph.twoLift G s`: the 2-lift of `G` along the signing `s`.
* `SimpleGraph.Hom.twoLiftProj s`: the projection `G.twoLift s →g G`.

## Main results

* `SimpleGraph.twoLift_adj`: the adjacency relation of the lift.
* `SimpleGraph.twoLift_one`, `SimpleGraph.twoLift_neg_one`: the all-`1` signing gives `G □ ⊥`,
  two disjoint copies of `G`, and the all-`-1` signing gives the bipartite double cover
  `G.tensorProd ⊤`.
* `SimpleGraph.Hom.isCovering_twoLiftProj`: the projection is a covering.
* `SimpleGraph.degree_twoLift`, `SimpleGraph.IsRegularOfDegree.twoLift`: the lift has the
  degrees of `G`.
* `SimpleGraph.IsBipartite.twoLift`: a 2-lift of a bipartite graph is bipartite.
* `SimpleGraph.charpoly_adjMatrix_twoLift`: **Bilu–Linial.** The characteristic polynomial of the
  adjacency matrix of the lift is that of `G` times that of the signed adjacency matrix.

## References

* Y. Bilu, N. Linial, *Lifts, discrepancy and nearly optimal spectral gap*, Combinatorica 26
  (2006), 495–519, §2 and Lemma 3.1.
* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), §3.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The **2-lift** of `G` along a signing `s : G.edgeSet → ℤˣ`: the graph on `V × Bool` in which
`(u, b)` and `(v, c)` are adjacent when `u` and `v` are adjacent in `G` and `b = c` exactly when
the edge `uv` has sign `1`. An edge signed `1` lifts to `(u, b) ~ (v, b)` and an edge signed `-1`
to `(u, b) ~ (v, !b)`. -/
def twoLift (s : G.edgeSet → ℤˣ) : SimpleGraph (V × Bool) where
  Adj x y := ∃ h : G.Adj x.1 y.1, (x.2 = y.2 ↔ s ⟨s(x.1, y.1), G.mem_edgeSet.2 h⟩ = 1)
  symm.symm _ _ := fun ⟨h, hs⟩ ↦ ⟨h.symm, by simpa only [eq_comm, Sym2.eq_swap] using hs⟩
  loopless.irrefl _ := fun ⟨h, _⟩ ↦ G.loopless.irrefl _ h

variable {G} {s : G.edgeSet → ℤˣ}

/-- Two vertices of the 2-lift are adjacent when their images are adjacent in `G` and they lie
in the same sheet exactly when the edge between the images has sign `1`. -/
@[simp]
theorem twoLift_adj {x y : V × Bool} :
    (G.twoLift s).Adj x y ↔
      ∃ h : G.Adj x.1 y.1, (x.2 = y.2 ↔ s ⟨s(x.1, y.1), G.mem_edgeSet.2 h⟩ = 1) :=
  Iff.rfl

/-- Adjacent vertices of a 2-lift lie over adjacent vertices of `G`. -/
theorem Adj.of_twoLift {x y : V × Bool} (h : (G.twoLift s).Adj x y) : G.Adj x.1 y.1 :=
  (twoLift_adj.1 h).1

variable (s)

instance [DecidableRel G.Adj] : DecidableRel (G.twoLift s).Adj :=
  fun _ _ ↦ decidable_of_iff' _ twoLift_adj

/-- The 2-lift along the all-`1` signing is two disjoint copies of `G`. -/
@[simp]
theorem twoLift_one : G.twoLift 1 = G □ (⊥ : SimpleGraph Bool) := by
  ext x y
  simp [and_comm]

/-- The 2-lift along the all-`-1` signing is the bipartite double cover `G × K₂` of `G`. -/
@[simp]
theorem twoLift_neg_one : G.twoLift (-1) = G.tensorProd (⊤ : SimpleGraph Bool) := by
  ext x y
  simp [Units.ext_iff, exists_prop]

/-- The projection `(v, b) ↦ v` from a 2-lift of `G` to `G`. -/
def Hom.twoLiftProj : G.twoLift s →g G where
  toFun := Prod.fst
  map_rel' h := h.of_twoLift

@[simp]
theorem Hom.twoLiftProj_apply (x : V × Bool) : Hom.twoLiftProj s x = x.1 := (rfl)

/-- The projection from a 2-lift is a covering: the neighbours of `(u, b)` lie over the
neighbours of `u`, one over each. -/
theorem Hom.isCovering_twoLiftProj : (Hom.twoLiftProj s).IsCovering := by
  refine Hom.isCovering_iff.2
    ⟨fun v ↦ ⟨(v, false), rfl⟩, fun ⟨u, b⟩ ↦ ⟨fun y hy ↦ ?_, fun y hy z hz hyz ↦ ?_, ?_⟩⟩
  · exact (mem_neighborSet _ _ _).2 ((mem_neighborSet _ _ _).1 hy).of_twoLift
  · obtain ⟨y, c⟩ := y
    obtain ⟨z, d⟩ := z
    simp only [twoLiftProj_apply] at hyz
    subst hyz
    obtain ⟨h, hc⟩ := twoLift_adj.1 ((mem_neighborSet _ _ _).1 hy)
    obtain ⟨_, hd⟩ := twoLift_adj.1 ((mem_neighborSet _ _ _).1 hz)
    have : b = c ↔ b = d := hc.trans hd.symm
    cases b <;> cases c <;> cases d <;> simp_all
  · intro v hv
    have huv : G.Adj u v := (mem_neighborSet _ _ _).1 hv
    by_cases hs : s ⟨s(u, v), G.mem_edgeSet.2 huv⟩ = 1
    · exact ⟨(v, b), (mem_neighborSet _ _ _).2 (by simp [huv, hs]), rfl⟩
    · exact ⟨(v, !b), (mem_neighborSet _ _ _).2 (by simp [huv, hs]), rfl⟩

/-- A vertex of a 2-lift has the degree of the vertex below it. -/
theorem degree_twoLift [Fintype V] [DecidableRel G.Adj] (x : V × Bool) :
    (G.twoLift s).degree x = G.degree x.1 :=
  (Hom.isCovering_twoLiftProj s).degree_eq x

/-- A 2-lift of a `d`-regular graph is `d`-regular. -/
theorem IsRegularOfDegree.twoLift [Fintype V] [DecidableRel G.Adj] {d : ℕ}
    (h : G.IsRegularOfDegree d) : (G.twoLift s).IsRegularOfDegree d :=
  (Hom.isCovering_twoLiftProj s).isRegularOfDegree h

/-- A 2-lift of a bipartite graph is bipartite: a 2-colouring pulls back along the projection. -/
theorem IsBipartite.twoLift (h : G.IsBipartite) : (G.twoLift s).IsBipartite :=
  Colorable.of_hom (Hom.twoLiftProj s) h

/-- **Bilu–Linial.** The characteristic polynomial of the adjacency matrix of a 2-lift is the
characteristic polynomial of the adjacency matrix of `G` times that of the signed adjacency matrix
of the signing, over every commutative ring: the adjacency spectrum of the lift is that of `G`
together with that of the signed adjacency matrix. -/
theorem charpoly_adjMatrix_twoLift [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (R : Type*)
    [CommRing R] :
    ((G.twoLift s).adjMatrix R).charpoly =
      (G.adjMatrix R).charpoly * ((G.signedAdjMatrix s).map (Int.castRingHom R)).charpoly := by
  -- Ordered as the two sheets, the adjacency matrix is `[[A₁, A₂], [A₂, A₁]]`, where `A₁` and
  -- `A₂` record the edges within a sheet and between the sheets.
  let e : V × Bool ≃ V ⊕ V := (Equiv.prodComm V Bool).trans (Equiv.boolProdEquivSum V)
  let A₁ : Matrix V V R := of fun u v ↦ (G.twoLift s).adjMatrix R (u, false) (v, false)
  let A₂ : Matrix V V R := of fun u v ↦ (G.twoLift s).adjMatrix R (u, false) (v, true)
  have hM : reindex e e ((G.twoLift s).adjMatrix R) = fromBlocks A₁ A₂ A₂ A₁ := by
    ext (u | u) (v | v) <;> simp [e, A₁, A₂, adjMatrix_apply]
  -- `A₁ + A₂` is the adjacency matrix and `A₁ - A₂` the signed adjacency matrix: on an edge,
  -- `A₁` and `A₂` have the entries `1, 0` or `0, 1` as its sign is `1` or `-1`.
  have hA : ∀ u v, (A₁ + A₂) u v = G.adjMatrix R u v ∧
      (A₁ - A₂) u v = (G.signedAdjMatrix s).map (Int.castRingHom R) u v := by
    intro u v
    by_cases h : G.Adj u v
    · obtain hs | hs := Int.units_eq_one_or (s ⟨s(u, v), G.mem_edgeSet.2 h⟩) <;>
        simp [A₁, A₂, adjMatrix_apply, h, hs]
    · simp [A₁, A₂, adjMatrix_apply, h]
  rw [← charpoly_reindex e, hM, charpoly_fromBlocks_eq_charpoly_add_mul_charpoly_sub]
  congr 2 <;> ext u v
  exacts [(hA u v).1, (hA u v).2]

end SimpleGraph
