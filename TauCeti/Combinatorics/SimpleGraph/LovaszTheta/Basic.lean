/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.PosSemidef.Compact
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# The Lovász theta function

For a finite simple graph `G` on a vertex type `V`, the *Lovász theta function* `ϑ(G)` is the
largest value of the sum `∑ i, ∑ j, B i j` of the entries of a real positive-semidefinite matrix
`B` of trace `1` that vanishes on the edges of `G`. This is the semidefinite form of `ϑ`; it is
the real number squeezed between the independence number of `G` and the least number of cliques
covering the vertices of `G` (the sandwich theorem), and it is the starting point for the
orthonormal-representation and eigenvalue descriptions of `ϑ`.

We define `SimpleGraph.lovaszTheta` as the supremum of the admissible entry sums and prove that on
a nonempty vertex type the supremum is attained: the admissible matrices form a nonempty compact
set, since a positive-semidefinite matrix of trace `1` has all entries in `[-1, 1]`. On the empty
vertex type no matrix has trace `1` and `ϑ = 0`.

We use the convention in which nonadjacent vertices are unconstrained, so that the edgeless graph
on `n` vertices has `ϑ = n` and the complete graph has `ϑ = 1`; with this convention, adding edges
can only decrease `ϑ`.

## Main definitions

* `SimpleGraph.lovaszTheta G`: the Lovász theta function of a finite simple graph.

## Main results

* `SimpleGraph.isGreatest_lovaszTheta`: on a nonempty vertex type, `ϑ(G)` is the greatest
  admissible entry sum.
* `SimpleGraph.sum_le_lovaszTheta`: every admissible entry sum is at most `ϑ(G)`.
* `SimpleGraph.sum_sum_le_lovaszTheta_mul_trace`: the homogeneous form, in which the trace of a
  positive-semidefinite matrix vanishing on the edges is not normalized to `1`.
* `SimpleGraph.lovaszTheta_antitone`: `ϑ` is antitone in the graph.
* `SimpleGraph.Iso.lovaszTheta_eq`: `ϑ` is invariant under graph isomorphism.
* `SimpleGraph.lovaszTheta_bot`, `SimpleGraph.lovaszTheta_top`: the edgeless graph on `n`
  vertices has `ϑ = n`, and the complete graph on a nonempty vertex type has `ϑ = 1`.
* `SimpleGraph.one_le_lovaszTheta`, `SimpleGraph.lovaszTheta_le_card`: `1 ≤ ϑ(G) ≤ n` on a
  nonempty vertex type.

## References

* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979).
* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, §7, definition (7.1)
  and the matrix form stated after it, p. 10.
-/

public section

open Matrix

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The **Lovász theta function** `ϑ(G)` of a finite simple graph `G`, in its semidefinite form:
the supremum of the entry sum `∑ i, ∑ j, B i j` over real positive-semidefinite matrices `B` of
trace `1` with `B i j = 0` whenever `i` and `j` are adjacent. On the empty vertex type no such
matrix exists and the value is `0`. -/
noncomputable def lovaszTheta (G : SimpleGraph V) : ℝ :=
  sSup {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
    (∀ i j, G.Adj i j → B i j = 0) ∧ ∑ i, ∑ j, B i j = s}

omit [Fintype V] in
/-- Vanishing on the edges of a fixed graph is a closed condition. -/
theorem isClosed_setOf_forall_adj_eq_zero (G : SimpleGraph V) :
    IsClosed {B : Matrix V V ℝ | ∀ i j, G.Adj i j → B i j = 0} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_id.matrix_elem i j) continuous_const

/-- A diagonal matrix unit gives a common witness for both theta programs. -/
theorem exists_posSemidef_trace_eq_one_of_nonempty [Nonempty V] (G : SimpleGraph V) :
    ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ i j, G.Adj i j → B i j = 0) ∧ ∀ i j, 0 ≤ B i j := by
  classical
  obtain ⟨i⟩ := ‹Nonempty V›
  have h0 : (0 : V → ℝ) ≤ Pi.single i 1 := Pi.single_nonneg.2 zero_le_one
  refine ⟨diagonal (Pi.single i 1), PosSemidef.diagonal h0, by simp [trace_diagonal],
    fun j k hjk ↦ diagonal_apply_ne _ hjk.ne, fun j k ↦ ?_⟩
  rw [diagonal_apply]
  split_ifs
  exacts [h0 j, le_rfl]

/-- Relabelling preserves feasibility for the Lovász program and the entry sum if every
edge in the target pulls back to an edge in the source. -/
theorem posSemidef_trace_eq_one_submatrix_of_equiv (e : V ≃ W)
    {G : SimpleGraph V} {G' : SimpleGraph W} (h : ∀ i j, G'.Adj (e i) (e j) → G.Adj i j)
    {B : Matrix V V ℝ} (hB : B.PosSemidef) (htr : B.trace = 1)
    (hG : ∀ i j, G.Adj i j → B i j = 0) :
    (B.submatrix e.symm e.symm).PosSemidef ∧ (B.submatrix e.symm e.symm).trace = 1 ∧
      (∀ i j, G'.Adj i j → B.submatrix e.symm e.symm i j = 0) ∧
      ∑ i, ∑ j, B.submatrix e.symm e.symm i j = ∑ i, ∑ j, B i j := by
  refine ⟨hB.submatrix e.symm, (trace_reindex_self e B).trans htr,
    fun i j hij ↦ hG _ _ (h _ _ (by simpa using hij)), ?_⟩
  simp only [submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun i ↦ Fintype.sum_equiv e.symm _ _ fun j ↦ rfl

/-- **The Lovász theta function is attained.** On a nonempty vertex type, `lovaszTheta G` is the
greatest entry sum `∑ i, ∑ j, B i j` of a real positive-semidefinite matrix `B` of trace `1` with
`B i j = 0` whenever `i` and `j` are adjacent. -/
theorem isGreatest_lovaszTheta [Nonempty V] (G : SimpleGraph V) :
    IsGreatest {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ i j, G.Adj i j → B i j = 0) ∧ ∑ i, ∑ j, B i j = s} G.lovaszTheta := by
  obtain ⟨B, hp, ht, he, -⟩ := G.exists_posSemidef_trace_eq_one_of_nonempty
  exact isGreatest_sum_sum_of_isClosed G.isClosed_setOf_forall_adj_eq_zero ⟨B, hp, ht, he⟩

/-- Every real positive-semidefinite matrix of trace `1` that vanishes on the edges of `G` has
entry sum at most `lovaszTheta G`. -/
theorem sum_le_lovaszTheta {G : SimpleGraph V} {B : Matrix V V ℝ} (hB : B.PosSemidef)
    (htr : B.trace = 1) (hG : ∀ i j, G.Adj i j → B i j = 0) :
    ∑ i, ∑ j, B i j ≤ G.lovaszTheta := by
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    simp [trace] at htr
  exact (isGreatest_lovaszTheta G).2 ⟨B, hB, htr, hG, rfl⟩

/-- **The homogeneous form of the Lovász theta function.** Every positive semidefinite real
matrix `B` that vanishes on the edges of `G` satisfies `∑ i, ∑ j, B i j ≤ ϑ(G) * trace B`. -/
theorem sum_sum_le_lovaszTheta_mul_trace {G : SimpleGraph V} {B : Matrix V V ℝ}
    (hB : B.PosSemidef) (hBG : ∀ i j, G.Adj i j → B i j = 0) :
    ∑ i, ∑ j, B i j ≤ G.lovaszTheta * B.trace := by
  rcases hB.trace_nonneg.eq_or_lt with htr | htr
  · -- A positive semidefinite matrix of trace `0` vanishes.
    simp [hB.trace_eq_zero_iff.1 htr.symm]
  · -- Otherwise `B / trace B` is admissible in the definition of `ϑ(G)`.
    have h := sum_le_lovaszTheta (G := G) (hB.smul (inv_nonneg.2 htr.le))
      (by rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']) fun i j hij ↦ by
        simp [hBG i j hij]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
    rwa [inv_mul_le_iff₀ htr, mul_comm] at h

/-- On the empty vertex type no matrix has trace `1`, so `lovaszTheta G = 0`. -/
@[simp]
theorem lovaszTheta_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.lovaszTheta = 0 := by
  have : {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ i j, G.Adj i j → B i j = 0) ∧ ∑ i, ∑ j, B i j = s} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, htr, _⟩ ↦ by simp [trace] at htr
  rw [lovaszTheta, this, Real.sSup_empty]

/-- `lovaszTheta G` is at most the number of vertices: the entry sum of a positive-semidefinite
matrix is at most its size times its trace. -/
theorem lovaszTheta_le_card (G : SimpleGraph V) : G.lovaszTheta ≤ Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  obtain ⟨B, hB, htr, -, hsum⟩ := (isGreatest_lovaszTheta G).1
  simpa [← hsum, htr] using hB.sum_sum_le_card_mul_trace

/-- If `e : V ≃ W` sends edges of `G'` back to edges of `G`, then `ϑ(G) ≤ ϑ(G')`: relabelling an
admissible matrix for `G` along `e` gives an admissible matrix for `G'` with the same entry sum. -/
private theorem lovaszTheta_le_of_equiv (e : V ≃ W) {G : SimpleGraph V} {G' : SimpleGraph W}
    (h : ∀ i j, G'.Adj (e i) (e j) → G.Adj i j) : G.lovaszTheta ≤ G'.lovaszTheta := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.symm.isEmpty
    simp
  obtain ⟨B, hB, htr, hG, hsum⟩ := (isGreatest_lovaszTheta G).1
  obtain ⟨hp, ht, he, hsum'⟩ := posSemidef_trace_eq_one_submatrix_of_equiv e h hB htr hG
  have hle := sum_le_lovaszTheta (G := G') hp ht he
  rwa [hsum', hsum] at hle

/-- **Monotonicity.** Adding edges can only decrease the Lovász theta function: if every edge of
`G` is an edge of `G'`, then `ϑ(G') ≤ ϑ(G)`. -/
theorem lovaszTheta_antitone : Antitone (lovaszTheta : SimpleGraph V → ℝ) := fun _ _ h ↦
  lovaszTheta_le_of_equiv (Equiv.refl V) fun _ _ hij ↦ h hij

/-- The Lovász theta function is invariant under graph isomorphism. -/
theorem Iso.lovaszTheta_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.lovaszTheta = G'.lovaszTheta :=
  le_antisymm (lovaszTheta_le_of_equiv e.toEquiv fun _ _ ↦ e.map_adj_iff.1)
    (lovaszTheta_le_of_equiv e.symm.toEquiv fun _ _ ↦ e.symm.map_adj_iff.1)

/-- The edgeless graph on `n` vertices has `ϑ = n`, attained by the constant matrix `J / n`. -/
@[simp]
theorem lovaszTheta_bot : (⊥ : SimpleGraph V).lovaszTheta = Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  refine (lovaszTheta_le_card _).antisymm ?_
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := sum_le_lovaszTheta (G := ⊥) (B := of fun _ _ ↦ (Fintype.card V : ℝ)⁻¹)
    (TauCeti.posSemidef_const_of_nonneg (α := V) (inv_nonneg.2 (Nat.cast_nonneg _)))
    (by simp [trace, hn]) (by simp)
  simpa [hn] using h

/-- The complete graph on a nonempty vertex type has `ϑ = 1`: an admissible matrix is diagonal,
so its entry sum is its trace. -/
@[simp]
theorem lovaszTheta_top [Nonempty V] : (⊤ : SimpleGraph V).lovaszTheta = 1 := by
  obtain ⟨B, -, htr, hG, hsum⟩ := (isGreatest_lovaszTheta (⊤ : SimpleGraph V)).1
  rw [← hsum, ← htr, trace]
  exact Finset.sum_congr rfl fun i _ ↦
    Fintype.sum_eq_single i fun j hj ↦ hG i j ((top_adj _ _).2 (Ne.symm hj))

/-- On a nonempty vertex type, `1 ≤ lovaszTheta G`. -/
theorem one_le_lovaszTheta [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.lovaszTheta :=
  lovaszTheta_top.ge.trans (lovaszTheta_antitone le_top)

/-- The Lovász theta function is nonnegative. -/
theorem lovaszTheta_nonneg (G : SimpleGraph V) : 0 ≤ G.lovaszTheta := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · exact zero_le_one.trans (one_le_lovaszTheta G)

end SimpleGraph
