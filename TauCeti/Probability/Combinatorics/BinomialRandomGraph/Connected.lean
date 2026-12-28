/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentSize
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.AtMostOneNontrivialComponent
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LargeComponentCount

/-!
# The law of the size of a component of a binomial random graph

Let `n = |V|` and let `f_k(p)` be the probability that the binomial random graph on `k` vertices
with edge probability `p` is connected. The component of a vertex `v` of `G(V, p)` has exactly `k`
vertices with probability

  `P(componentSize G v = k) = C(n - 1, k - 1) (1 - p) ^ (k (n - k)) f_k(p)`:

choose the other `k - 1` vertices of the component, let them and `v` span a connected graph, and
let no edge leave. The probabilities add up to `1`, which gives Gilbert's recursion

  `f_n(p) = 1 - ∑_{k < n} C(n - 1, k - 1) (1 - p) ^ (k (n - k)) f_k(p)`

and so every `f_n` as a polynomial in `p`. With these the exact law of a component of a small graph
can be compared with the total progeny of a branching process, which only bounds it. At `p = 1 / 2`
the recursion counts the connected labelled graphs; see
`TauCeti.two_pow_choose_two_eq_sum_connectedGraphCount`.

## Main results

* `SimpleGraph.binomialRandom_real_componentSize_eq`: the law of the size of a component.
* `SimpleGraph.binomialRandom_real_card_le_componentSize`: a component contains every vertex with
  the probability that the graph is connected.
* `SimpleGraph.binomialRandom_real_setOf_connected_eq_one_sub_sum`: Gilbert's recursion.
* `SimpleGraph.binomialRandom_real_setOf_connected_fin_two`,
  `SimpleGraph.binomialRandom_real_setOf_connected_fin_three`,
  `SimpleGraph.binomialRandom_real_setOf_connected_fin_four`: the probabilities `p`,
  `p² (3 - 2 p)` and `p³ (16 - 33 p + 24 p² - 6 p³)` that the graph on two, three and four vertices
  is connected.

## References

* E. N. Gilbert, *Random graphs*, Annals of Mathematical Statistics 30 (1959), 1141–1144.
-/

public section

open Finset MeasureTheory ProbabilityTheory unitInterval

namespace SimpleGraph

variable {V : Type*} [Fintype V] (p : I)

/-- The probability that `G(V, p)` is connected depends only on the number of vertices. -/
theorem binomialRandom_real_setOf_connected_eq_fin :
    G(V, p).real {G | G.Connected} = G(Fin (Fintype.card V), p).real {G | G.Connected} := by
  rw [← binomialRandom_map_map_equiv p (Fintype.equivFin V),
    map_measureReal_apply .of_discrete .of_discrete]
  congr 1
  ext G
  exact (Iso.map (Fintype.equivFin V) G).connected_iff

/-- The graph without vertices is not connected. -/
@[simp]
theorem binomialRandom_real_setOf_connected_fin_zero : G(Fin 0, p).real {G | G.Connected} = 0 := by
  have h : {G : SimpleGraph (Fin 0) | G.Connected} = ∅ :=
    Set.eq_empty_of_forall_notMem fun G hG ↦ hG.nonempty.elim finZeroElim
  simp [h]

/-- **The law of the size of a component.** On `n` vertices, the component of a vertex of `G(V, p)`
has exactly `k` vertices with probability `C(n - 1, k - 1) (1 - p) ^ (k (n - k))` times the
probability that the binomial random graph on `k` vertices is connected. Both sides are `0` for
`k = 0` and for `k > n`. -/
theorem binomialRandom_real_componentSize_eq (v : V) (k : ℕ) :
    G(V, p).real {G | G.componentSize v = k} =
      (Fintype.card V - 1).choose (k - 1) * (1 - p : ℝ) ^ (k * (Fintype.card V - k)) *
        G(Fin k, p).real {G | G.Connected} := by
  classical
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [componentSize_pos.ne']
  -- The mean number of vertices in components of size `k`, summed over the vertices.
  have hleft : ∫ G, (#{w | G.componentSize w = k} : ℝ) ∂G(V, p) =
      Fintype.card V * G(V, p).real {G | G.componentSize v = k} :=
    integral_card_componentSize_mem p v {k}
  -- The same mean, summed over the vertex sets of the components.
  have hright : ∫ G, (#{w | G.componentSize w = k} : ℝ) ∂G(V, p) =
      (Fintype.card V).choose k * (k * ((1 - p : ℝ) ^ (k * (Fintype.card V - k)) *
        G(Fin k, p).real {G | G.Connected})) := by
    -- The probability that a given set of `k` vertices is a component.
    have hprob {A : Finset V} (hA : #A = k) :
        G(V, p).real {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)} =
          (1 - p : ℝ) ^ (k * (Fintype.card V - k)) * G(Fin k, p).real {G | G.Connected} := by
      subst hA
      rw [binomialRandom_real_setOf_exists_supp_eq, binomialRandom_real_setOf_connected_eq_fin,
        Fintype.card_coe, Nat.card_eq_fintype_card]
    calc ∫ G, (#{w | G.componentSize w = k} : ℝ) ∂G(V, p)
        = ∑ A : Finset V, (#A * if #A = k then 1 else 0 : ℝ) *
            G(V, p).real {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)} := by
          simp_rw [natCast_card_filter,
            sum_componentSize_eq_sum_mul_indicator (fun m ↦ if m = k then (1 : ℝ) else 0)]
          simpa using integral_const_add_sum_mul_indicator G(V, p) 0 univ
            (fun A : Finset V ↦ (#A * if #A = k then 1 else 0 : ℝ))
            (S := fun A ↦ {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)})
            fun _ _ ↦ .of_discrete
      _ = ∑ _A ∈ (univ : Finset V).powersetCard k, (k * ((1 - p : ℝ) ^ (k * (Fintype.card V - k)) *
            G(Fin k, p).real {G | G.Connected})) := by
          rw [← powerset_univ, powersetCard_eq_filter, sum_filter]
          refine sum_congr rfl fun A _ ↦ ?_
          split_ifs with hA
          · rw [hprob hA, hA, mul_one]
          · simp
      _ = _ := by simp [card_powersetCard]
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨v⟩).ne'
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hchoose : ((n + 1 : ℕ) : ℝ) * n.choose j = (n + 1).choose (j + 1) * (j + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  rw [hn] at hleft hright ⊢
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero : ((n + 1 : ℕ) : ℝ) ≠ 0) ?_
  rw [← hleft, hright, Nat.add_sub_cancel, Nat.add_sub_cancel, ← mul_assoc, ← hchoose]
  ring

/-- The component of a vertex contains all vertices with the probability that `G(V, p)` is
connected. -/
theorem binomialRandom_real_card_le_componentSize (v : V) :
    G(V, p).real {G | Fintype.card V ≤ G.componentSize v} = G(V, p).real {G | G.Connected} := by
  have h : {G : SimpleGraph V | Fintype.card V ≤ G.componentSize v} =
      {G | G.componentSize v = Fintype.card V} := by
    ext G
    exact ⟨(componentSize_le_card (mem_univ v) fun _ _ _ _ ↦ mem_univ _).antisymm, Eq.ge⟩
  rw [h, binomialRandom_real_componentSize_eq, binomialRandom_real_setOf_connected_eq_fin (V := V)]
  simp

/-- **Gilbert's recursion.** The probability that `G(V, p)` is connected, on `n + 1` vertices, is
`1` minus the sum over `k < n` of `C(n, k) (1 - p) ^ ((k + 1) (n - k))` times the probability that
the binomial random graph on `k + 1` vertices is connected. -/
theorem binomialRandom_real_setOf_connected_eq_one_sub_sum {n : ℕ} (hn : Fintype.card V = n + 1) :
    G(V, p).real {G | G.Connected} =
      1 - ∑ k ∈ range n, n.choose k * (1 - p : ℝ) ^ ((k + 1) * (n - k)) *
        G(Fin (k + 1), p).real {G | G.Connected} := by
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (hn ▸ n.succ_pos)
  have hsize (G : SimpleGraph V) : G.componentSize v ∈ range (n + 2) :=
    mem_range_succ_iff.2 (hn ▸ componentSize_le_card (mem_univ v) fun _ _ _ _ ↦ mem_univ _)
  have hone := sum_measureReal_preimage_singleton (μ := G(V, p)) (range (n + 2))
    (f := fun G ↦ G.componentSize v) fun _ _ ↦ .of_discrete
  have huniv : (fun G : SimpleGraph V ↦ G.componentSize v) ⁻¹' (range (n + 2) : Finset ℕ) =
      Set.univ := Set.eq_univ_of_forall hsize
  rw [huniv, probReal_univ, sum_range_succ', sum_range_succ] at hone
  simp only [Set.preimage, Set.mem_singleton_iff, binomialRandom_real_componentSize_eq, hn] at hone
  rw [binomialRandom_real_setOf_connected_eq_fin, hn]
  exact eq_sub_of_add_eq' (by simpa using hone)

/-- The graph on one vertex is connected. -/
@[simp]
theorem binomialRandom_real_setOf_connected_fin_one : G(Fin 1, p).real {G | G.Connected} = 1 := by
  simp [binomialRandom_real_setOf_connected_eq_one_sub_sum p (Fintype.card_fin 1)]

/-- The binomial random graph on two vertices is connected with probability `p`. -/
@[simp]
theorem binomialRandom_real_setOf_connected_fin_two : G(Fin 2, p).real {G | G.Connected} = p := by
  simp [binomialRandom_real_setOf_connected_eq_one_sub_sum p (Fintype.card_fin 2)]

/-- The binomial random graph on three vertices is connected with probability `p² (3 - 2 p)`. -/
@[simp]
theorem binomialRandom_real_setOf_connected_fin_three :
    G(Fin 3, p).real {G | G.Connected} = (p : ℝ) ^ 2 * (3 - 2 * p) := by
  rw [binomialRandom_real_setOf_connected_eq_one_sub_sum p (Fintype.card_fin 3)]
  simp [sum_range_succ]
  ring

/-- The binomial random graph on four vertices is connected with probability
`p³ (16 - 33 p + 24 p² - 6 p³)`. -/
@[simp]
theorem binomialRandom_real_setOf_connected_fin_four :
    G(Fin 4, p).real {G | G.Connected} =
      (p : ℝ) ^ 3 * (16 - 33 * p + 24 * (p : ℝ) ^ 2 - 6 * (p : ℝ) ^ 3) := by
  rw [binomialRandom_real_setOf_connected_eq_one_sub_sum p (Fintype.card_fin 4)]
  simp [sum_range_succ, Nat.choose]
  ring

end SimpleGraph
