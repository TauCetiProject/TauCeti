/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.LowDimTopology.Plumbing.NegativeDefinite

/-!
# A diagonal-dominance criterion for negative-definite plumbings

Némethi's lattice homology takes as its standing hypothesis a **negative-definite** plumbing
graph: the intersection form of the plumbed four-manifold must be negative definite on the whole
lattice. Checking this directly means diagonalizing (or completing the square on) the intersection
matrix. This file supplies general, purely combinatorial sufficient conditions that avoid that
work.

The first condition is **strict diagonal dominance** of the negated intersection matrix `-A`: for
every sphere `i`, the framing is more negative than the number of neighbours,

`degree i < - weight i`.

Since the off-diagonal entries of `-A` are minus the adjacency indicators, the row sum of their
absolute values off the diagonal is exactly `degree i`, so the displayed inequality says that the
diagonal entry `- weight i` strictly dominates that row sum. The standard arithmetic-geometric
bound `2 (x i)(x j) ≤ (x i)² + (x j)²` on each edge then gives, for every lattice vector `x`,

`x · x ≤ ∑ i, (weight i + degree i) · (x i)²`,

whose right-hand side is a sum of nonpositive terms that is strictly negative once `x ≠ 0`. Hence
the intersection form is strictly negative away from the origin, which is the self-pairing form of
negative-definiteness. This gives `a2Plumbing_isNegativeDefinite` directly (each vertex of the
`A₂` plumbing has degree `1` and framing `-2`), and, more usefully, certifies
negative-definiteness of every plumbing whose framings are sufficiently negative — the generic
Seifert-fibred examples — without any per-graph square completion.

The second condition is **weak diagonal dominance on a connected graph**: if the graph is
preconnected, `weight i + degree i ≤ 0` holds at every sphere, and the inequality is strict at one
sphere, the plumbing is again negative definite. The reason is an exact splitting of the
self-pairing: it is the dominance sum `∑ i, (weight i + degree i) · (x i)²` minus the Laplacian
form of the underlying graph. Both pieces have the right sign, so a vector with nonnegative
self-pairing makes both vanish. The Laplacian form vanishes only on vectors that are constant
across the connected graph, and the vanishing summand at the strict sphere forces that constant
to be zero. This covers chains of spheres of framing at most `-2`, such as Hirzebruch–Jung
strings, where strict dominance fails at every interior sphere of framing `-2`.

## Main results

* `TauCeti.PlumbingGraph.intersectionForm_self_eq_sum_sub_lapMatrix`: the self-pairing is the
  dominance sum `∑ i, (weight i + degree i) · (x i)²` minus the Laplacian form of the graph.
* `TauCeti.PlumbingGraph.intersectionForm_self_le_weight_add_degree`: the diagonal-dominance upper
  bound `x · x ≤ ∑ i, (weight i + degree i) · (x i)²`.
* `TauCeti.PlumbingGraph.isNegativeDefinite_of_degree_lt_neg_weight`: strict diagonal dominance
  `degree i < - weight i` for all `i` implies the plumbing is negative definite.
* `TauCeti.PlumbingGraph.isNegativeDefinite_of_preconnected_of_weight_add_degree_nonpos`: on a
  preconnected graph, weak dominance `weight i + degree i ≤ 0` that is strict at one vertex
  already implies it.
* `TauCeti.a2Plumbing_isNegativeDefinite`: the `A₂` plumbing is negative definite.

## References

The diagonal-dominance sufficient condition is the elementary certificate used throughout Némethi,
[arXiv:0709.0841](https://arxiv.org/abs/0709.0841), after Ozsváth--Szabó,
[arXiv:math/0203265](https://arxiv.org/abs/math/0203265).
-/

open scoped Matrix

public section

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*} [DecidableEq V] [Fintype V] (P : PlumbingGraph V)

/-- The self-pairing of the intersection form is the dominance sum
`∑ i, (weight i + degree i) · (x i)²` minus the Laplacian form of the underlying graph. -/
theorem intersectionForm_self_eq_sum_sub_lapMatrix {R : Type*} [CommRing R] (x : V → ℤ) :
    (P.intersectionForm x x : R) =
      ∑ i, ((P.weight i + P.toSimpleGraph.degree i : ℤ) : R) * (x i : R) ^ 2 -
        Matrix.toLinearMap₂' R (P.toSimpleGraph.lapMatrix R) (fun i => (x i : R))
          fun i => (x i : R) := by
  simp only [P.intersectionForm_self, Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix,
    Matrix.sub_mulVec, dotProduct_sub, SimpleGraph.dotProduct_mulVec_degMatrix,
    SimpleGraph.dotProduct_mulVec_adjMatrix]
  push_cast [apply_ite, add_mul, Finset.sum_add_distrib, pow_two, mul_assoc]
  ring

/-- The diagonal-dominance upper bound on the intersection form: the self-pairing is at most the
sum, over spheres, of `(weight i + degree i)` times `(x i)²`. This is the quadratic-form estimate
underlying the negative-definiteness criterion. -/
theorem intersectionForm_self_le_weight_add_degree (x : V → ℤ) :
    P.intersectionForm x x ≤
      ∑ i, (P.weight i + P.toSimpleGraph.degree i) * x i ^ 2 := by
  have hsplit := P.intersectionForm_self_eq_sum_sub_lapMatrix (R := ℚ) x
  have hLap := (SimpleGraph.posSemidef_lapMatrix ℚ P.toSimpleGraph).dotProduct_mulVec_nonneg
    fun i => (x i : ℚ)
  rw [star_trivial, ← Matrix.toLinearMap₂'_apply'] at hLap
  have hle : (P.intersectionForm x x : ℚ) ≤
      ((∑ i, (P.weight i + P.toSimpleGraph.degree i) * x i ^ 2 : ℤ) : ℚ) := by
    push_cast at hsplit ⊢
    linarith
  exact_mod_cast hle

/-- **Strict diagonal dominance implies negative-definiteness.** If every sphere's framing is more
negative than its number of neighbours, `degree i < - weight i`, then the plumbing is negative
definite.

The row-sum condition makes each coefficient `weight i + degree i` strictly negative, so the
diagonal-dominance bound `intersectionForm_self_le_weight_add_degree` expresses `x · x` as at most
a sum of nonpositive terms; picking a coordinate where `x` is nonzero makes that sum strictly
negative. -/
theorem isNegativeDefinite_of_degree_lt_neg_weight
    (h : ∀ i, (P.toSimpleGraph.degree i : ℤ) < -P.weight i) : P.IsNegativeDefinite := by
  rw [P.isNegativeDefinite_iff_forall_intersectionForm_self_neg]
  intro x hx
  refine lt_of_le_of_lt (P.intersectionForm_self_le_weight_add_degree x) ?_
  -- Every coefficient is strictly negative, so every summand is nonpositive.
  have hcoeff : ∀ i, P.weight i + (P.toSimpleGraph.degree i : ℤ) < 0 := fun i => by
    have := h i; linarith
  have hnonpos : ∀ i ∈ Finset.univ,
      (P.weight i + (P.toSimpleGraph.degree i : ℤ)) * x i ^ 2 ≤ 0 := fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (hcoeff i).le (sq_nonneg _)
  -- Some coordinate is nonzero, and there its summand is strictly negative.
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hsq : (1 : ℤ) ≤ x i₀ ^ 2 := by
    have : x i₀ ^ 2 ≠ 0 := pow_ne_zero 2 hi₀
    have : (0 : ℤ) < x i₀ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm this)
    omega
  have hstrict : (P.weight i₀ + (P.toSimpleGraph.degree i₀ : ℤ)) * x i₀ ^ 2 < 0 := by
    have hc := hcoeff i₀
    nlinarith [hc, hsq]
  exact Finset.sum_neg' hnonpos ⟨i₀, Finset.mem_univ i₀, hstrict⟩

/-- **Irreducible weak diagonal dominance implies negative-definiteness.** On a preconnected
plumbing graph, if every framing satisfies `weight i + degree i ≤ 0` and at least one satisfies it
strictly, then the plumbing is negative definite. This covers chains of spheres of framing at most
`-2`, which strict dominance misses at the interior vertices. -/
theorem isNegativeDefinite_of_preconnected_of_weight_add_degree_nonpos
    (hconn : P.toSimpleGraph.Preconnected) (h : ∀ i, P.weight i + P.toSimpleGraph.degree i ≤ 0)
    {i₀ : V} (hi₀ : P.weight i₀ + P.toSimpleGraph.degree i₀ < 0) : P.IsNegativeDefinite := by
  -- The self-pairing is the dominance sum `∑ i, (weight i + degree i) · (x i)²` minus the graph
  -- Laplacian form. Both pieces are nonpositive after the sign, so a vector with nonnegative
  -- self-pairing makes them both vanish: the Laplacian form vanishes only on vectors constant
  -- along the connected graph, and the strict vertex forces that constant to be zero.
  rw [P.isNegativeDefinite_iff_forall_intersectionForm_self_neg]
  intro x hx
  set y : V → ℚ := fun i => x i with hy
  set S : ℚ := ∑ i, ((P.weight i + P.toSimpleGraph.degree i : ℤ) : ℚ) * y i ^ 2
  set Lap : ℚ := Matrix.toLinearMap₂' ℚ (P.toSimpleGraph.lapMatrix ℚ) y y with hLap
  have hsplit : (P.intersectionForm x x : ℚ) = S - Lap :=
    P.intersectionForm_self_eq_sum_sub_lapMatrix x
  have hLap_nonneg : 0 ≤ Lap := by
    simpa [hLap, Matrix.toLinearMap₂'_apply'] using
      (SimpleGraph.posSemidef_lapMatrix ℚ P.toSimpleGraph).dotProduct_mulVec_nonneg y
  have hterm : ∀ i ∈ Finset.univ,
      ((P.weight i + P.toSimpleGraph.degree i : ℤ) : ℚ) * y i ^ 2 ≤ 0 := fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h i) (sq_nonneg _)
  by_contra hneg
  have hQ : (0 : ℚ) ≤ P.intersectionForm x x := by exact_mod_cast not_lt.mp hneg
  have hS0 : S = 0 := le_antisymm (Finset.sum_nonpos hterm) (by linarith)
  have hLap0 : Lap = 0 := by linarith
  -- The Laplacian form vanishes only on vectors constant along the connected graph.
  have hconst := (SimpleGraph.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable
    ℚ P.toSimpleGraph y).mp hLap0
  -- At the strict vertex the vanishing summand forces the constant to be zero.
  have hy₀ : y i₀ = 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp hS0 i₀ (Finset.mem_univ _)
    have hc : ((P.weight i₀ + P.toSimpleGraph.degree i₀ : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast hi₀.ne
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      ((mul_eq_zero.mp h0).resolve_left hc)
  exact hx (funext fun i => by simpa [hy] using (hconst i i₀ (hconn i i₀)).trans hy₀)

end PlumbingGraph

/-- The `A₂` plumbing is negative definite: its negated intersection matrix is the `A₂` Cartan
matrix `!![2, -1; -1, 2]`. Its underlying graph is the complete graph on two vertices, so every
vertex has degree `1`, which is less than the negated framing `2`; the diagonal-dominance
criterion applies. A self-validating instance of the negative-definite hypothesis of lattice
homology. -/
theorem a2Plumbing_isNegativeDefinite : a2Plumbing.IsNegativeDefinite :=
  a2Plumbing.isNegativeDefinite_of_degree_lt_neg_weight fun i => by
    -- a vertex of a graph on two vertices has at most one neighbour
    have hdeg := a2Plumbing.toSimpleGraph.degree_lt_card_verts i
    -- every framing is `-2`, read off the diagonal of the intersection matrix
    have hweight : a2Plumbing.weight i = -2 := by
      rw [← a2Plumbing.intersectionMatrix_diag, a2Plumbing_intersectionMatrix]
      fin_cases i <;> simp
    rw [Fintype.card_fin] at hdeg
    rw [hweight]
    omega

/-- The triangle plumbing on three spheres, each with framing `-3`: its underlying graph is the
complete graph `K₃`, so every vertex has degree `2`, and `2 < 3`. A self-validating instance of
the diagonal-dominance criterion whose graph carries edges (so the adjacency bound is genuinely
used), where hand square-completion would be more laborious than for `A₂`. -/
private def triangleMinusThreePlumbing : PlumbingGraph (Fin 3) where
  toSimpleGraph := ⊤
  decidableAdj := inferInstance
  weight := fun _ => -3

private theorem triangleMinusThreePlumbing_degree (i : Fin 3) :
    triangleMinusThreePlumbing.toSimpleGraph.degree i = 2 := by
  unfold triangleMinusThreePlumbing
  rw [SimpleGraph.IsRegularOfDegree.top i]
  simp

example : triangleMinusThreePlumbing.IsNegativeDefinite := by
  refine triangleMinusThreePlumbing.isNegativeDefinite_of_degree_lt_neg_weight fun i => ?_
  have hdeg := triangleMinusThreePlumbing_degree i
  have hw : triangleMinusThreePlumbing.weight i = -3 := rfl
  rw [hdeg, hw]
  norm_num

end TauCeti
