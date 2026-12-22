/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.LowDimTopology.Plumbing.IntersectionForm
import TauCeti.Combinatorics.SimpleGraph.Dart.Matrix

/-!
# Neumann's plumbing graphs and their intersection matrices

Neumann's plumbing calculus describes an oriented graph manifold by a decorated graph. A
*plumbing graph* in Neumann's sense (`TauCeti.NeumannPlumbingGraph`) is a finite Serre graph,
loops and multiple edges allowed, with

* a genus `g_v ∈ ℤ` at each vertex, where `g ≥ 0` stands for the closed orientable surface of
  genus `g` and `g < 0` for the closed nonorientable surface with `-g` cross-caps;
* an Euler number `e_v ∈ ℤ` at each vertex;
* a sign `ε_e ∈ {±1}` on each edge, shared by a dart and its reverse;
* a number `b_v ≥ 0` of boundary arrows at each vertex.

The vertex `v` stands for a circle bundle with orientable total space over the surface of genus
`g_v`, of relative Euler number `e_v`, with one boundary torus for each arrow and for each dart
leaving `v`. Each edge plumbs the two bundles at its ends, and its sign says how the fibre and
section of one end are glued to the section and fibre of the other.

The **intersection matrix** (`TauCeti.NeumannPlumbingGraph.intersectionMatrix`) has entries
`A_vw = δ_vw e_v + Σ ε_e`, the sum running over the darts `e` from `v` to `w`. A loop at `v`
consists of two darts from `v` to `v` of the same sign, so it contributes twice its sign to
`A_vv` (`TauCeti.NeumannPlumbingGraph.intersectionMatrix_apply_self`). The matrix is symmetric
(`TauCeti.NeumannPlumbingGraph.intersectionMatrix_isSymm`).

Tau Ceti's plumbing graphs `TauCeti.PlumbingGraph` (a simple graph with an integer weight on each
vertex, the setting of lattice homology) give Neumann graphs without loops or multiple edges, of
genus zero, with every sign `+` and no arrows (`TauCeti.NeumannPlumbingGraph.ofPlumbingGraph`):
the construction is injective (`TauCeti.NeumannPlumbingGraph.ofPlumbingGraph_injective`) and
preserves the intersection matrix
(`TauCeti.NeumannPlumbingGraph.intersectionMatrix_ofPlumbingGraph`).

## Main definitions

* `TauCeti.NeumannPlumbingGraph`: a plumbing graph in Neumann's sense.
* `TauCeti.NeumannPlumbingGraph.intersectionMatrix`: its intersection matrix.
* `TauCeti.NeumannPlumbingGraph.ofPlumbingGraph`: the Neumann graph of a Tau Ceti plumbing graph.

## Main results

* `TauCeti.NeumannPlumbingGraph.intersectionMatrix_apply_self`: for any orientation `O` of the
  graph, `A_vv = e_v + 2 Σ ε_e`, the sum running over the darts of `O` that are loops at `v`.
* `TauCeti.NeumannPlumbingGraph.intersectionMatrix_isSymm`: the intersection matrix is symmetric.
* `TauCeti.NeumannPlumbingGraph.intersectionMatrix_ofPlumbingGraph`: the intersection matrix of
  the Neumann graph of a plumbing graph is its intersection matrix.

## References

* W. D. Neumann, *A calculus for plumbing applied to the topology of complex surface
  singularities and degenerating complex curves*, Trans. Amer. Math. Soc. 268 (1981), 299–344,
  §1 (plumbing graphs and the plumbed manifold).
* A. Némethi, Á. Szilárd, *Milnor fiber boundary of a non-isolated surface singularity*, Lecture
  Notes in Math. 2037, Springer, 2012, §4.1 (plumbing graphs and their intersection matrix).
-/

public section

universe u v

namespace TauCeti

open Finset

/-- A **plumbing graph** in Neumann's sense: a finite Serre graph, with loops and multiple edges
allowed, carrying a genus `g_v ∈ ℤ` and an Euler number `e_v ∈ ℤ` at each vertex, a sign
`ε_e ∈ {±1}` on each dart, shared by the dart and its reverse, and a number of boundary arrows at
each vertex. A genus `g ≥ 0` stands for the closed orientable surface of genus `g`, a genus
`g < 0` for the closed nonorientable surface with `-g` cross-caps. -/
structure NeumannPlumbingGraph where
  /-- The underlying Serre graph. -/
  graph : SerreGraph.{u, v}
  /-- The vertices are finite. -/
  [fintypeV : Fintype graph.V]
  /-- The darts are finite. -/
  [fintypeE : Fintype graph.E]
  /-- Equality of vertices is decidable, so the intersection matrix has a diagonal. -/
  [decEqV : DecidableEq graph.V]
  /-- Neumann's genus of the base surface at each vertex. -/
  genus : graph.V → ℤ
  /-- The Euler number of each vertex. -/
  euler : graph.V → ℤ
  /-- The sign of each dart. -/
  sign : graph.E → ℤˣ
  /-- A dart and its reverse carry the same sign: the sign belongs to the geometric edge. -/
  sign_rev : ∀ e, sign (graph.rev e) = sign e
  /-- The number of boundary arrows at each vertex. -/
  arrows : graph.V → ℕ

attribute [instance] NeumannPlumbingGraph.fintypeV NeumannPlumbingGraph.fintypeE
  NeumannPlumbingGraph.decEqV

attribute [simp] NeumannPlumbingGraph.sign_rev

namespace NeumannPlumbingGraph

variable (Γ : NeumannPlumbingGraph.{u, v})

/-- The **intersection matrix** of a Neumann plumbing graph: the entry at `(v, w)` is the Euler
number `e_v` when `v = w`, plus the sum of the signs of the darts from `v` to `w`. A loop at `v`
has two darts from `v` to `v`, so it contributes twice its sign to the diagonal entry
(`TauCeti.NeumannPlumbingGraph.intersectionMatrix_apply_self`). -/
def intersectionMatrix : Matrix Γ.graph.V Γ.graph.V ℤ :=
  Matrix.of fun v w ↦ (if v = w then Γ.euler v else 0) +
    ∑ e with Γ.graph.src e = v ∧ Γ.graph.tgt e = w, (Γ.sign e : ℤ)

/-- An entry of the intersection matrix: the Euler number on the diagonal, plus the signs of the
darts between the two vertices. -/
theorem intersectionMatrix_apply (v w : Γ.graph.V) :
    Γ.intersectionMatrix v w = (if v = w then Γ.euler v else 0) +
      ∑ e with Γ.graph.src e = v ∧ Γ.graph.tgt e = w, (Γ.sign e : ℤ) :=
  (rfl)

/-- Off the diagonal, the intersection matrix counts the darts from `v` to `w` with their
signs. -/
theorem intersectionMatrix_apply_of_ne {v w : Γ.graph.V} (h : v ≠ w) :
    Γ.intersectionMatrix v w = ∑ e with Γ.graph.src e = v ∧ Γ.graph.tgt e = w, (Γ.sign e : ℤ) := by
  rw [intersectionMatrix_apply, ite_eq_right h, zero_add]

/-- The intersection matrix is symmetric. -/
theorem intersectionMatrix_isSymm : Γ.intersectionMatrix.IsSymm := by
  ext v w
  rw [Matrix.transpose_apply, intersectionMatrix_apply, intersectionMatrix_apply]
  congr 1
  · by_cases h : v = w
    · subst h
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  -- Reversal exchanges the darts from `w` to `v` with those from `v` to `w`, keeping signs.
  · exact sum_equiv Γ.graph.rev_involutive.toPerm (by simp [and_comm]) (by simp)

/-- The diagonal entry of the intersection matrix at `v` is `e_v + 2 Σ ε_e`, the sum running over
the loops at `v`, each represented by its dart in a chosen orientation `O` of the graph. -/
theorem intersectionMatrix_apply_self {O : Finset Γ.graph.E}
    (hO : Γ.graph.IsOrientation (O : Set Γ.graph.E)) (v : Γ.graph.V) :
    Γ.intersectionMatrix v v = Γ.euler v +
      2 * ∑ e ∈ O with Γ.graph.src e = v ∧ Γ.graph.tgt e = v, (Γ.sign e : ℤ) := by
  classical
  rw [intersectionMatrix_apply, ite_eq_left rfl, ← sum_filter_add_sum_filter_not _ (· ∈ O),
    two_mul]
  congr 1
  have hin : ∑ e ∈ ({e | Γ.graph.src e = v ∧ Γ.graph.tgt e = v} : Finset Γ.graph.E) with e ∈ O,
      (Γ.sign e : ℤ) = ∑ e ∈ O with Γ.graph.src e = v ∧ Γ.graph.tgt e = v, (Γ.sign e : ℤ) := by
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and]
    tauto
  rw [hin]
  congr 1
  -- Reversal maps the loops at `v` outside `O` bijectively onto the loops at `v` in `O`.
  refine sum_equiv Γ.graph.rev_involutive.toPerm (fun e ↦ ?_) (fun e _ ↦ by simp)
  have he := SerreGraph.IsOrientation.mem_rev_iff _ hO e
  simp only [mem_coe] at he
  simp only [mem_filter, mem_univ, true_and, Function.Involutive.coe_toPerm, SerreGraph.src_rev,
    SerreGraph.tgt_rev, he]
  tauto

section OfPlumbingGraph

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The Neumann plumbing graph of a Tau Ceti plumbing graph `P`: the Serre graph of the simple
graph of `P`, of genus zero and Euler number the weight of `P` at every vertex, with every sign
`+` and no boundary arrows. The body is exposed so that a vertex of `P` is a vertex of its Neumann
graph. -/
@[expose] def ofPlumbingGraph (P : PlumbingGraph V) : NeumannPlumbingGraph.{u, u} where
  graph := P.toSimpleGraph.toSerreGraph
  fintypeV := inferInstanceAs (Fintype V)
  fintypeE := inferInstanceAs (Fintype P.toSimpleGraph.Dart)
  decEqV := inferInstanceAs (DecidableEq V)
  genus _ := 0
  euler := P.weight
  sign _ := 1
  sign_rev _ := rfl
  arrows _ := 0

variable (P : PlumbingGraph V)

/-- The Serre graph of the Neumann graph of `P` is the Serre graph of the simple graph of `P`. -/
theorem ofPlumbingGraph_graph :
    (ofPlumbingGraph P).graph = P.toSimpleGraph.toSerreGraph := (rfl)

@[simp] theorem ofPlumbingGraph_genus (v : (ofPlumbingGraph P).graph.V) :
    (ofPlumbingGraph P).genus v = 0 := (rfl)

@[simp] theorem ofPlumbingGraph_euler (v : (ofPlumbingGraph P).graph.V) :
    (ofPlumbingGraph P).euler v = P.weight v := (rfl)

@[simp] theorem ofPlumbingGraph_sign (e : (ofPlumbingGraph P).graph.E) :
    (ofPlumbingGraph P).sign e = 1 := (rfl)

@[simp] theorem ofPlumbingGraph_arrows (v : (ofPlumbingGraph P).graph.V) :
    (ofPlumbingGraph P).arrows v = 0 := (rfl)

/-- A dart of the Neumann graph of `P` is a dart of `P`, starting at its first vertex. -/
@[simp] theorem ofPlumbingGraph_src (e : (ofPlumbingGraph P).graph.E) :
    (ofPlumbingGraph P).graph.src e = (e : P.toSimpleGraph.Dart).fst := (rfl)

/-- A dart of the Neumann graph of `P` is a dart of `P`, ending at its second vertex. -/
@[simp] theorem ofPlumbingGraph_tgt (e : (ofPlumbingGraph P).graph.E) :
    (ofPlumbingGraph P).graph.tgt e = (e : P.toSimpleGraph.Dart).snd :=
  SimpleGraph.toSerreGraph_tgt P.toSimpleGraph e

/-- A dart of the Neumann graph of `P` is a dart of `P`, reversed as a dart of `P`. -/
@[simp] theorem ofPlumbingGraph_rev (e : (ofPlumbingGraph P).graph.E) :
    ((ofPlumbingGraph P).graph.rev e : P.toSimpleGraph.Dart) = (e : P.toSimpleGraph.Dart).symm :=
  (rfl)

/-- The intersection matrix of the Neumann graph of a plumbing graph is the intersection matrix
`TauCeti.PlumbingGraph.intersectionMatrix` of the plumbing graph: a simple graph has no loops and
exactly one dart from `v` to `w` when `v` and `w` are adjacent. -/
@[simp] theorem intersectionMatrix_ofPlumbingGraph :
    (ofPlumbingGraph P).intersectionMatrix = P.intersectionMatrix := by
  refine Matrix.ext fun (v w : V) ↦ (intersectionMatrix_apply (ofPlumbingGraph P) v w).trans ?_
  rw [PlumbingGraph.intersectionMatrix_apply]
  congr 1
  -- The darts of the Neumann graph of `P` are the darts of `P`, each of sign `+1`; the filter
  -- predicate carries its decidability instance, so `simp` cannot rewrite inside it.
  change ∑ e : P.toSimpleGraph.Dart with e.fst = v ∧ e.snd = w, ((1 : ℤˣ) : ℤ) = _
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, SimpleGraph.dartFstMatrix_apply,
    SimpleGraph.dartSndMatrix_apply, ite_zero_mul_ite_zero, mul_one, sum_boole,
    SimpleGraph.adjMatrix_apply, Units.val_one, sum_const, nsmul_eq_mul] using
    congrFun₂ (P.toSimpleGraph.dartFstMatrix_mul_transpose_dartSndMatrix ℤ) v w

/-- The Neumann graph of a plumbing graph determines the plumbing graph. -/
theorem ofPlumbingGraph_injective :
    Function.Injective (ofPlumbingGraph : PlumbingGraph V → NeumannPlumbingGraph.{u, u}) := by
  intro P Q hPQ
  have hA : P.intersectionMatrix = Q.intersectionMatrix := by
    rw [← intersectionMatrix_ofPlumbingGraph, ← intersectionMatrix_ofPlumbingGraph]
    exact eq_of_heq (congr_arg_heq intersectionMatrix hPQ)
  obtain ⟨G, _, a⟩ := P
  obtain ⟨H, _, b⟩ := Q
  have hGH : G = H := by
    ext v w
    by_cases hvw : v = w
    · subst hvw
      simp
    · have h := congrFun₂ hA v w
      rw [PlumbingGraph.intersectionMatrix_apply_of_ne _ hvw,
        PlumbingGraph.intersectionMatrix_apply_of_ne _ hvw] at h
      by_cases hG : G.Adj v w <;> by_cases hH : H.Adj v w <;> simp_all
  subst hGH
  have hab : a = b := funext fun v ↦ by simpa using congrFun₂ hA v v
  subst hab
  congr
  exact Subsingleton.elim _ _

end OfPlumbingGraph

end NeumannPlumbingGraph

end TauCeti
