/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
public import TauCeti.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Finset.CastCard
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Dart.Basic

/-!
# Penalty formulations of maximum independent set and minimum vertex cover

Let `G` be a simple graph on a finite vertex type `ι`, and read a configuration `x : ι → Bool` as
the set `{i | x i = true}` of its true vertices. For real `A` and `B` the quadratic pseudo-Boolean
function `qubo ((A / 2) • G.adjMatrix ℝ - B • 1)` takes the value

  `A * #{edges of G with both ends in x} - B * #x`

at `x` (`SimpleGraph.qubo_smul_adjMatrix_sub_smul_one`): the adjacency quadratic form counts every
edge inside `x` once in each orientation (`SimpleGraph.qubo_adjMatrix`). The first term penalizes
edges inside `x`, the second rewards large sets.

When `0 < B < A` the penalty is strong enough: deleting one end of an edge inside `x` lowers the
first term by at least `A` and raises the second by exactly `B`, so every minimizer is an
independent set, and among independent sets the value `-B * #x` is least for the largest ones.
Hence the minimizers are exactly the maximum independent sets
(`SimpleGraph.isMinOn_qubo_independentSet_iff`), and for `0 ≤ B ≤ A` the minimal value is `-B`
times the independence number (`SimpleGraph.iInf_qubo_independentSet_eq_neg_mul_indepNum`). The
strict inequality `B < A` is needed: for a single edge and `A = B`, both ends together have the
same value `A - 2B = -B` as one end alone.

The complementary problem is minimum vertex cover. The value of
`A * #{edges of G with no end in x} + B * #x` at `x` is the value of the independent-set penalty at
the complementary configuration, plus `B` times the number of vertices, and the complement of a
maximum independent set is a minimum vertex cover; so for `0 < B < A` its minimizers are exactly
the minimum vertex covers (`SimpleGraph.isMinOn_vertexCover_iff`).

## Main results

* `SimpleGraph.qubo_adjMatrix`: the adjacency quadratic form at `x` is twice the number of edges
  with both ends in `x`.
* `SimpleGraph.qubo_smul_adjMatrix_sub_smul_one`: the independent-set penalty as a count of
  edges and vertices.
* `SimpleGraph.isMinOn_qubo_independentSet_iff`: for `0 < B < A`, the minimizers of the penalty
  are exactly the maximum independent sets.
* `SimpleGraph.IsMaximumIndepSet.isMinOn_qubo`: for `0 ≤ B ≤ A`, every maximum independent set
  minimizes the penalty.
* `SimpleGraph.iInf_qubo_independentSet_eq_neg_mul_indepNum`: for `0 ≤ B ≤ A`, the minimal
  value is `-B` times the independence number.
* `SimpleGraph.isMinOn_vertexCover_iff`: for `0 < B < A`, the minimizers of the vertex-cover
  penalty are exactly the minimum vertex covers.

## References

* A. Lucas, *Ising formulations of many NP problems*, Front. Phys. **2** (2014), 5,
  arXiv:1302.5843, §4.2, equations (30)–(32), and §4.3, equations (33)–(34).
-/

public section

open Finset Matrix TauCeti

namespace SimpleGraph

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]

/-! ### The penalty as a count of edges and vertices -/

/-- The adjacency quadratic form of `G` at a configuration `x` counts each edge of `G` with both
ends in `x` twice, once in each orientation. -/
theorem qubo_adjMatrix (x : ι → Bool) :
    qubo (G.adjMatrix ℝ) x = 2 * #(G.edgeFinset ∩ ({i | x i = true} : Finset ι).sym2) := by
  have hterm (e : Sym2 ι) :
      Sym2.lift ⟨fun a b ↦ bit x a * bit x b + bit x b * bit x a, fun _ _ ↦ add_comm _ _⟩ e =
        if e ∈ ({i | x i = true} : Finset ι).sym2 then 2 else 0 := by
    induction e using Sym2.ind with | _ a b =>
    cases ha : x a <;> cases hb : x b <;> norm_num [ha, hb]
  calc qubo (G.adjMatrix ℝ) x = ∑ i, ∑ j, if G.Adj i j then bit x i * bit x j else 0 := by
        simp only [qubo_def, adjMatrix_apply, ite_mul, one_mul, zero_mul]
    _ = _ := by
      rw [G.sum_sum_ite_adj_eq_sum_edgeFinset, sum_congr rfl fun e _ ↦ hterm e, sum_ite_mem,
        sum_const, nsmul_eq_mul, mul_comm]

/-- The independent-set penalty `qubo ((A / 2) • G.adjMatrix ℝ - B • 1)` at `x` is `A` times the
number of edges with both ends in `x`, minus `B` times the number of vertices in `x`. -/
theorem qubo_smul_adjMatrix_sub_smul_one (A B : ℝ) (x : ι → Bool) :
    qubo ((A / 2) • G.adjMatrix ℝ - B • 1) x =
      A * #(G.edgeFinset ∩ ({i | x i = true} : Finset ι).sym2) - B * #{i | x i = true} := by
  rw [qubo_sub, qubo_smul, qubo_smul, qubo_adjMatrix, ← diagonal_one, qubo_diagonal]
  simp only [one_mul, bit_def, sum_boole]
  ring

/-! ### The penalty on finsets -/

/-- The independent-set penalty of a finset `S` of vertices: `A` times the number of edges inside
`S`, minus `B` times the size of `S`. -/
private def penalty (A B : ℝ) (S : Finset ι) : ℝ :=
  A * #(G.edgeFinset ∩ S.sym2) - B * #S

private theorem qubo_eq_penalty (A B : ℝ) (x : ι → Bool) :
    qubo ((A / 2) • G.adjMatrix ℝ - B • 1) x = penalty G A B {i | x i = true} :=
  G.qubo_smul_adjMatrix_sub_smul_one A B x

/-- The configuration of a finset `S` has `S` as its set of true vertices. -/
private theorem filter_decide_mem (S : Finset ι) :
    ({i | decide (i ∈ S) = true} : Finset ι) = S := by
  ext i
  simp

/-- An independent set spans no edge, so its penalty is `-B` times its size. -/
private theorem penalty_of_isIndepSet {A B : ℝ} {S : Finset ι} (hS : G.IsIndepSet (S : Set ι)) :
    penalty G A B S = -(B * #S) := by
  rw [penalty, disjoint_iff_inter_eq_empty.1 (isIndepSet_iff_disjoint_edgeFinset_sym2.1 hS),
    card_empty]
  ring

/-- Deleting one end `v` of an edge inside `S` lowers the penalty by at least `A - B`: at least
the edge `s(v, w)` leaves the count of edges inside, and the size drops by one. -/
private theorem penalty_erase_add_le {A B : ℝ} (hA : 0 ≤ A) {S : Finset ι} {v w : ι}
    (hv : v ∈ S) (hw : w ∈ S) (hvw : G.Adj v w) :
    penalty G A B (S.erase v) + (A - B) ≤ penalty G A B S := by
  have hlt : G.edgeFinset ∩ (S.erase v).sym2 ⊂ G.edgeFinset ∩ S.sym2 := by
    refine (ssubset_iff_of_subset (inter_subset_inter_left (sym2_mono (erase_subset v S)))).2
      ⟨s(v, w), mem_inter.2 ⟨mem_edgeFinset.2 hvw, mk_mem_sym2_iff.2 ⟨hv, hw⟩⟩, fun h ↦ ?_⟩
    exact (notMem_erase v S) (mk_mem_sym2_iff.1 (mem_inter.1 h).2).1
  have hcard : (#(G.edgeFinset ∩ (S.erase v).sym2) : ℝ) + 1 ≤ #(G.edgeFinset ∩ S.sym2) := by
    exact_mod_cast card_lt_card hlt
  rw [penalty, penalty, cast_card_erase_of_mem hv]
  nlinarith

/-- For `0 ≤ B ≤ A`, every finset contains an independent set of no larger penalty. -/
private theorem exists_isIndepSet_subset_penalty_le {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A)
    (S : Finset ι) : ∃ T ⊆ S, G.IsIndepSet (T : Set ι) ∧ penalty G A B T ≤ penalty G A B S := by
  induction S using Finset.strongInduction with | H S ih =>
  by_cases hS : G.IsIndepSet (S : Set ι)
  · exact ⟨S, Subset.rfl, hS, le_rfl⟩
  obtain ⟨v, hv, w, hw, -, hvw⟩ : ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ G.Adj v w := by
    simpa [isIndepSet_iff, Set.Pairwise] using hS
  obtain ⟨T, hTS, hT, hle⟩ := ih (S.erase v) (erase_ssubset hv)
  refine ⟨T, hTS.trans (erase_subset v S), hT, hle.trans ?_⟩
  linarith [G.penalty_erase_add_le (B := B) (hB.trans hBA) hv hw hvw]

/-- For `0 ≤ B ≤ A`, the penalty of every finset is at least `-B` times the independence
number. -/
private theorem neg_mul_indepNum_le_penalty {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A)
    (S : Finset ι) : -(B * G.indepNum) ≤ penalty G A B S := by
  obtain ⟨T, -, hT, hle⟩ := G.exists_isIndepSet_subset_penalty_le hB hBA S
  rw [G.penalty_of_isIndepSet hT] at hle
  have hcard : (#T : ℝ) ≤ G.indepNum := by exact_mod_cast hT.card_le_indepNum
  nlinarith

/-! ### Maximum independent sets -/

variable {G} in
/-- For `0 ≤ B ≤ A`, the configuration of a maximum independent set minimizes the independent-set
penalty `qubo ((A / 2) • G.adjMatrix ℝ - B • 1)`. -/
theorem IsMaximumIndepSet.isMinOn_qubo {A B : ℝ} {x : ι → Bool}
    (hx : G.IsMaximumIndepSet {i | x i = true}) (hB : 0 ≤ B) (hBA : B ≤ A) :
    IsMinOn (qubo ((A / 2) • G.adjMatrix ℝ - B • 1)) Set.univ x := by
  refine isMinOn_univ_iff.2 fun y ↦ ?_
  rw [G.qubo_eq_penalty, G.qubo_eq_penalty, G.penalty_of_isIndepSet hx.isIndepSet,
    maximumIndepSet_card_eq_indepNum _ hx]
  exact G.neg_mul_indepNum_le_penalty hB hBA _

/-- **Maximum independent set as a quadratic binary optimization problem.** For `0 < B < A`, a
configuration `x` minimizes `qubo ((A / 2) • G.adjMatrix ℝ - B • 1)`, which is
`A * #{edges inside x} - B * #x`, exactly when its true vertices form a maximum independent set
of `G`. -/
theorem isMinOn_qubo_independentSet_iff {A B : ℝ} (hB : 0 < B) (hBA : B < A) (x : ι → Bool) :
    IsMinOn (qubo ((A / 2) • G.adjMatrix ℝ - B • 1)) Set.univ x ↔
      G.IsMaximumIndepSet {i | x i = true} := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.isMinOn_qubo hB.le hBA.le⟩
  have hmin (S : Finset ι) : penalty G A B {i | x i = true} ≤ penalty G A B S := by
    have h := isMinOn_univ_iff.1 hx fun k ↦ decide (k ∈ S)
    rwa [qubo_eq_penalty, qubo_eq_penalty, filter_decide_mem] at h
  -- a minimizer spans no edge: deleting an end of an edge would lower the penalty
  have hindep : G.IsIndepSet ({i | x i = true} : Finset ι) := by
    by_contra hS
    obtain ⟨v, hv, w, hw, -, hvw⟩ :
        ∃ v ∈ ({i | x i = true} : Finset ι), ∃ w ∈ ({i | x i = true} : Finset ι),
          v ≠ w ∧ G.Adj v w := by
      simpa [isIndepSet_iff, Set.Pairwise] using hS
    linarith [hmin (({i | x i = true} : Finset ι).erase v),
      G.penalty_erase_add_le (B := B) (hB.trans hBA).le hv hw hvw]
  -- among independent sets, the penalty `-B * #T` is least for the largest ones
  refine ⟨hindep, fun T hT ↦ ?_⟩
  have hle := hmin T
  rw [G.penalty_of_isIndepSet hindep, G.penalty_of_isIndepSet hT] at hle
  have : (#T : ℝ) ≤ #({i | x i = true} : Finset ι) := by nlinarith
  exact_mod_cast this

/-- For `0 ≤ B ≤ A`, the minimal value of the independent-set penalty
`qubo ((A / 2) • G.adjMatrix ℝ - B • 1)` is `-B` times the independence number of `G`. -/
theorem iInf_qubo_independentSet_eq_neg_mul_indepNum {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) :
    ⨅ x, qubo ((A / 2) • G.adjMatrix ℝ - B • 1) x = -(B * G.indepNum) := by
  obtain ⟨S, hS⟩ := G.maximumIndepSet_exists
  have hx : G.IsMaximumIndepSet {i | decide (i ∈ S) = true} := by rwa [filter_decide_mem]
  have hmin := isMinOn_univ_iff.1 (hx.isMinOn_qubo hB hBA)
  rw [le_antisymm (ciInf_le (Set.finite_range _).bddBelow _) (le_ciInf hmin), qubo_eq_penalty,
    filter_decide_mem,
    G.penalty_of_isIndepSet hS.isIndepSet, maximumIndepSet_card_eq_indepNum _ hS]

/-! ### Minimum vertex covers -/

/-- The vertex-cover penalty `A * #{edges with no end in x} + B * #x` at `x` is the
independent-set penalty at the complementary configuration plus `B` times the number of
vertices. -/
private theorem vertexCoverPenalty_eq_qubo_not_add (A B : ℝ) (x : ι → Bool) :
    A * #(G.edgeFinset ∩ ({i | x i = false} : Finset ι).sym2) + B * #{i | x i = true} =
      qubo ((A / 2) • G.adjMatrix ℝ - B • 1) (fun i ↦ !x i) + B * Fintype.card ι := by
  have hcard := card_filter_add_card_filter_not (s := univ) (fun i ↦ x i = true)
  simp only [Bool.not_eq_true, card_univ] at hcard
  rw [qubo_smul_adjMatrix_sub_smul_one, ← hcard]
  simp only [Bool.not_eq_true', Nat.cast_add]
  ring

/-- **Minimum vertex cover as a quadratic binary optimization problem.** For `0 < B < A`, a
configuration `x` minimizes `A * #{edges with no end in x} + B * #x` exactly when its true
vertices form a minimum vertex cover of `G`. -/
theorem isMinOn_vertexCover_iff {A B : ℝ} (hB : 0 < B) (hBA : B < A) (x : ι → Bool) :
    IsMinOn (fun y : ι → Bool ↦
        A * #(G.edgeFinset ∩ ({i | y i = false} : Finset ι).sym2) + B * #{i | y i = true})
      Set.univ x ↔ G.IsMinimumVertexCover ({i | x i = true} : Finset ι) := by
  have hcompl : ({i | (!x i) = true} : Finset ι) = ({i | x i = true} : Finset ι)ᶜ := by
    ext i
    simp
  rw [isMinimumVertexCover_coe_iff_isMaximumIndepSet_compl, ← hcompl,
    ← G.isMinOn_qubo_independentSet_iff hB hBA, isMinOn_univ_iff, isMinOn_univ_iff]
  simp only [G.vertexCoverPenalty_eq_qubo_not_add, add_le_add_iff_right]
  exact ⟨fun h y ↦ by simpa using h fun i ↦ !y i, fun h y ↦ h _⟩

end SimpleGraph
