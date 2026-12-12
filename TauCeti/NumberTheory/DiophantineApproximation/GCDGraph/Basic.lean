/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Weighted GCD graphs

A bipartite graph on positive integers records exact information about the prime
factors of the gcd along each edge. Only the vertex sets are required to be finite.
A subgraph may extend the recorded prime set while retaining the old valuations.

## References

* D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
  Definitions 6.1, 6.2, 6.4 and 6.6 and Lemma 6.7.
-/

@[expose] public section

open Finset
open scoped NNReal

namespace DuffinSchaeffer

/-- A weighted GCD graph. On recorded primes with different exponents the endpoint
valuations are fixed. Equal exponents allow extra divisibility at one end of an edge. -/
structure GCDGraph where
  /-- Weight of each integer, with no global summability requirement. -/
  μ : ℕ → ℝ≥0
  /-- Left vertices. -/
  V : Finset ℕ
  /-- Right vertices. -/
  W : Finset ℕ
  /-- Edges as ordered pairs. -/
  E : Finset (ℕ × ℕ)
  /-- Recorded primes, possibly infinitely many. -/
  P : Set ℕ
  /-- Lower bound on the left valuation. -/
  f : ℕ → ℕ
  /-- Lower bound on the right valuation. -/
  g : ℕ → ℕ
  posV : ∀ v ∈ V, 0 < v
  posW : ∀ w ∈ W, 0 < w
  edges : E ⊆ V ×ˢ W
  prime : ∀ p ∈ P, Nat.Prime p
  dvdV : ∀ p ∈ P, ∀ v ∈ V, p ^ f p ∣ v
  dvdW : ∀ p ∈ P, ∀ w ∈ W, p ^ g p ∣ w
  gcd_eq : ∀ p ∈ P, ∀ e ∈ E, (e.1.gcd e.2).factorization p = min (f p) (g p)
  exactV : ∀ p ∈ P, f p ≠ g p → ∀ v ∈ V, v.factorization p = f p
  exactW : ∀ p ∈ P, f p ≠ g p → ∀ w ∈ W, w.factorization p = g p

namespace GCDGraph

variable (G : GCDGraph)

/-- The weight of a finite set of vertices on either side. -/
noncomputable def vertexMeasure (s : Finset ℕ) : ℝ := ∑ v ∈ s, (G.μ v : ℝ)

/-- The product weight of the edges. -/
noncomputable def edgeMeasure (s : Finset (ℕ × ℕ)) : ℝ := ∑ e ∈ s, (G.μ e.1 : ℝ) * (G.μ e.2 : ℝ)

/-- Positive edge measure, allowing individual zero weights. -/
def IsNontrivial : Prop := 0 < G.edgeMeasure G.E

/-- Weighted edge density, zero when either shore has zero measure. -/
noncomputable def edgeDensity : ℝ :=
  G.edgeMeasure G.E / (G.vertexMeasure G.V * G.vertexMeasure G.W)

/-- Right neighbours of a left vertex. -/
def nbhdV (v : ℕ) : Finset ℕ := G.W.filter fun w ↦ (v, w) ∈ G.E

/-- Left neighbours of a right vertex. -/
def nbhdW (w : ℕ) : Finset ℕ := G.V.filter fun v ↦ (v, w) ∈ G.E

/-- Unrecorded prime factors of gcds occurring along edges. -/
noncomputable def R : Finset ℕ := by
  classical
  exact (G.E.biUnion fun e ↦ (e.1.gcd e.2).primeFactors).filter fun p ↦ p ∉ G.P

/-- Left vertices having exact valuation `k` at `p`. -/
def Vpow (p k : ℕ) : Finset ℕ := G.V.filter fun v ↦ v.factorization p = k

/-- Right vertices having exact valuation `k` at `p`. -/
def Wpow (p k : ℕ) : Finset ℕ := G.W.filter fun w ↦ w.factorization p = k

/-- Residual primes with a common valuation class carrying almost all of both shores. -/
noncomputable def RSharp : Finset ℕ := by
  classical
  exact G.R.filter fun p ↦ ∃ k : ℕ,
    1 - 10 ^ 40 / (p : ℝ) ≤ G.vertexMeasure (G.Vpow p k) / G.vertexMeasure G.V ∧
    1 - 10 ^ 40 / (p : ℝ) ≤ G.vertexMeasure (G.Wpow p k) / G.vertexMeasure G.W

/-- The remaining residual primes. -/
noncomputable def RFlat : Finset ℕ := G.R \ G.RSharp

/-- A GCD subgraph keeps the weights and can record more primes. -/
structure IsSubgraph (H G : GCDGraph) : Prop where
  weights : H.μ = G.μ
  left : H.V ⊆ G.V
  right : H.W ⊆ G.W
  edges : H.E ⊆ G.E
  primes : G.P ⊆ H.P
  f_eq : Set.EqOn H.f G.f G.P
  g_eq : Set.EqOn H.g G.g G.P

/-- Every graph is a subgraph of itself. -/
@[refl] theorem IsSubgraph.refl : G.IsSubgraph G :=
  ⟨rfl, Subset.rfl, Subset.rfl, Subset.rfl, Set.Subset.rfl, Set.eqOn_refl _ _, Set.eqOn_refl _ _⟩

variable {G} {H F : GCDGraph}

/-- Subgraph inclusions compose, including their valuation data. -/
theorem IsSubgraph.trans (h : F.IsSubgraph H) (h' : H.IsSubgraph G) : F.IsSubgraph G :=
  ⟨h.weights.trans h'.weights, h.left.trans h'.left, h.right.trans h'.right,
    h.edges.trans h'.edges, h'.primes.trans h.primes,
    fun _ hp ↦ (h.f_eq (h'.primes hp)).trans (h'.f_eq hp),
    fun _ hp ↦ (h.g_eq (h'.primes hp)).trans (h'.g_eq hp)⟩

/-- Membership in the residual set is witnessed by an actual edge. -/
theorem mem_R {p : ℕ} : p ∈ G.R ↔ p ∉ G.P ∧ ∃ e ∈ G.E, p ∈ (e.1.gcd e.2).primeFactors := by
  simp only [R, mem_filter, mem_biUnion, and_comm]

/-- Passing to a subgraph cannot create a residual prime. -/
theorem R_subset_of_isSubgraph (h : H.IsSubgraph G) : H.R ⊆ G.R := by
  intro p hp
  obtain ⟨hn, e, he, hd⟩ := mem_R.mp hp
  exact mem_R.mpr ⟨fun h' ↦ hn (h.primes h'), e, h.edges he, hd⟩

variable (G)

/-- At a recorded prime the next power cannot divide the edge gcd. -/
theorem not_dvd_gcd_succ {p : ℕ} (hp : p ∈ G.P) {e : ℕ × ℕ} (he : e ∈ G.E) :
    ¬ p ^ (min (G.f p) (G.g p) + 1) ∣ e.1.gcd e.2 := by
  obtain ⟨hv, _⟩ := mem_product.mp (G.edges he)
  rw [(G.prime p hp).pow_dvd_iff_le_factorization (Nat.gcd_pos_of_pos_left _ (G.posV _ hv)).ne',
    G.gcd_eq p hp e he]
  exact Nat.not_succ_le_self _

/-- Vertex measures are nonnegative. -/
theorem vertexMeasure_nonneg (s : Finset ℕ) : 0 ≤ G.vertexMeasure s :=
  sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _

/-- Edge measure is nonnegative. -/
theorem edgeMeasure_nonneg : 0 ≤ G.edgeMeasure G.E :=
  sum_nonneg fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

/-- The complete bipartite graph has maximal edge weight. -/
theorem edgeMeasure_le : G.edgeMeasure G.E ≤ G.vertexMeasure G.V * G.vertexMeasure G.W := by
  unfold vertexMeasure edgeMeasure
  rw [sum_mul_sum, ← sum_product']
  exact sum_le_sum_of_subset_of_nonneg G.edges fun _ _ _ ↦ by positivity

/-- Positive edge weight forces both vertex measures to be positive. -/
theorem vertexMeasure_pos_of_isNontrivial (h : G.IsNontrivial) :
    0 < G.vertexMeasure G.V ∧ 0 < G.vertexMeasure G.W := by
  have he := lt_of_lt_of_le h G.edgeMeasure_le
  exact ⟨pos_of_mul_pos_left he (G.vertexMeasure_nonneg _),
    pos_of_mul_pos_right he (G.vertexMeasure_nonneg _)⟩

/-- The density of a weighted GCD graph is at most one. -/
theorem edgeDensity_le_one : G.edgeDensity ≤ 1 := by
  by_cases h : G.IsNontrivial
  · obtain ⟨hl, hr⟩ := G.vertexMeasure_pos_of_isNontrivial h
    exact (div_le_one (mul_pos hl hr)).mpr G.edgeMeasure_le
  · have he := le_antisymm (not_lt.mp h) G.edgeMeasure_nonneg
    simp [edgeDensity, he]

end GCDGraph
end DuffinSchaeffer
