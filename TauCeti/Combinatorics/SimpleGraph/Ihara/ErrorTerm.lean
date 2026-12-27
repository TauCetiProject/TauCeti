/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.Ihara.Regular
public import TauCeti.NumberTheory.LucasSequence.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.NumberTheory.LucasSequence.Real
import TauCeti.NumberTheory.LucasSequence.Specializations

/-!
# Closed non-backtracking walks and the Ramanujan property

Let `G` be a finite `(q + 1)`-regular graph with `n` vertices, `e` edges and adjacency eigenvalues
`λ_v`, and let `κ` and `β` be the multiplicities of the eigenvalues `q + 1` and `-(q + 1)`. For
`m ≥ 1` the number `N_m` of closed non-backtracking walks of length `m` is the trace of the `m`-th
power of the Hashimoto matrix `B`, so it is the `m`-th power sum of the eigenvalues of `B`: `1` and
`-1`, each `e - n` times, and the two roots of `X² - λ_v X + q` for every vertex `v`. With
`V_m(λ, q) = TauCeti.lucasV λ q m` the power sums of those two roots,

`N_m = (e - n) (1 + (-1) ^ m) + ∑ᵥ V_m(λ_v, q)`.

The eigenvalues `q + 1` and `-(q + 1)` contribute the roots `1, q` and `-1, -q`, which give the
main term `M_m = (e - n) (1 + (-1) ^ m) + κ (q ^ m + 1) + β ((-q) ^ m + (-1) ^ m)`, and the error
`N_m - M_m` is the sum of `V_m(λ_v, q)` over the `n - κ - β` remaining vertices.

The Ramanujan property is exactly a square-root bound on this error, the graph analogue of the
error term in the prime number theorem that the Riemann hypothesis provides. If `G` is Ramanujan,
every remaining eigenvalue has `|λ_v| ≤ 2 √q`, so `|N_m - M_m| ≤ 2 (n - κ - β) √q ^ m`. If an
eigenvalue has `|λ_v| > 2 √q`, it contributes at least `rᵏ` to `N_{2k} - M_{2k}` for some `r > q`,
while every other vertex contributes at least `-2 qᵏ`, so no bound `|N_m - M_m| ≤ c √q ^ m` holds.

## Main results

* `SimpleGraph.closedNonBacktrackingCount_eq_of_isRegularOfDegree`: the power-sum formula
  `N_m = (e - n) (1 + (-1) ^ m) + ∑ᵥ V_m(λ_v, q)` for `m ≥ 1`.
* `SimpleGraph.closedNonBacktrackingCount_sub_eq_sum_of_isRegularOfDegree`: the error `N_m - M_m`
  is the sum of `V_m(λ_v, q)` over the vertices with `|λ_v| ≠ q + 1`.
* `SimpleGraph.IsRamanujan.abs_closedNonBacktrackingCount_sub_le`: for a Ramanujan graph,
  `|N_m - M_m| ≤ 2 (n - κ - β) √q ^ m` for `m ≥ 1`.
* `SimpleGraph.isRamanujan_iff_exists_abs_closedNonBacktrackingCount_sub_le`: a `(q + 1)`-regular
  graph is Ramanujan iff `|N_m - M_m| ≤ c √q ^ m` for some constant `c` and every `m ≥ 1`.

## Implementation notes

The degree `q + 1 = 1` is allowed. Then `G` is a perfect matching, `B = 0` and `N_m = 0`, every
`λ_v` is `±1` with `κ = β = n / 2`, and both sides of every statement reduce to zero. For `q ≥ 1`
the eigenvalues of `B` are read off the factorization of its characteristic polynomial
(`SimpleGraph.charpoly_hashimotoMatrix_of_isRegularOfDegree`) after splitting each quadratic
factor over `ℂ`.

## References

* A. Terras, *A Stroll Through the Garden of Graph Zeta Functions*, draft of 29 December 2009:
  the remark after Exercise 37, p. 45, that the Riemann hypothesis gives a good bound on the error
  term in the graph prime number theorem.
-/

public section

open Finset Matrix Polynomial TauCeti

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {q : ℕ}

/-- Over `ℂ`, split each factor `X² - λ_v X + q` of the characteristic polynomial of the Hashimoto
matrix of a `(q + 1)`-regular graph, `q ≥ 1`, as `(X - r_v) (X - s_v)`: the characteristic
polynomial is `∏ (X - μ)` over the multiset `(e - n) • {1, -1} + ∑ᵥ {r_v, s_v}`. -/
private theorem charpoly_hashimotoMatrix_eq_prod_of_add_of_mul (hG : G.IsRegularOfDegree (q + 1))
    (hq : 1 ≤ q) {r s : V → ℂ}
    (hadd : ∀ v, r v + s v = (G.isHermitian_adjMatrix ℝ).eigenvalues v)
    (hmul : ∀ v, r v * s v = q) :
    (G.hashimotoMatrix ℂ).charpoly = (((#G.edgeFinset - Fintype.card V) • {1, -1} +
      univ.val.bind fun v ↦ {r v, s v}).map fun a ↦ X - C a).prod := by
  rw [← hashimotoMatrix_map (algebraMap ℝ ℂ) (map_zero _) (map_one _), charpoly_map,
    charpoly_hashimotoMatrix_of_isRegularOfDegree hG hq]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_nsmul, Multiset.prod_nsmul,
    Multiset.map_bind, Multiset.prod_bind, ← prod_eq_multiset_prod, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_add, map_X,
    map_C, Polynomial.map_one, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]
  congr 1
  · congr 1
    simp only [map_one, map_neg]
    ring
  · refine prod_congr rfl fun v _ ↦ ?_
    rw [Complex.coe_algebraMap, Complex.ofReal_natCast, ← hadd v, ← hmul v, C_add, C_mul]
    ring

/-- The power-sum formula for `q ≥ 1`, from the eigenvalues of the Hashimoto matrix over `ℂ`. -/
private theorem closedNonBacktrackingCount_eq_of_one_le (hG : G.IsRegularOfDegree (q + 1))
    (hq : 1 ≤ q) {m : ℕ} (hm : m ≠ 0) :
    (G.closedNonBacktrackingCount m : ℝ) =
      ((#G.edgeFinset : ℝ) - Fintype.card V) * (1 + (-1) ^ m) +
        ∑ v, lucasV ((G.isHermitian_adjMatrix ℝ).eigenvalues v) (q : ℝ) m := by
  set ev := (G.isHermitian_adjMatrix ℝ).eigenvalues
  -- over `ℂ`, the roots `r_v`, `s_v` of `X² - λ_v X + q` have sum `λ_v` and product `q`
  choose r hr using fun v ↦ exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -(ev v : ℂ))
    (c := (q : ℂ)) one_ne_zero (IsAlgClosed.isSquare _)
  set s : V → ℂ := fun v ↦ ev v - r v
  have hadd (v : V) : r v + s v = ev v := add_sub_cancel _ _
  have hmul (v : V) : r v * s v = q := by
    simp only [s]
    linear_combination -hr v
  -- `N_m = tr Bᵐ` is the sum of the `m`-th powers of the eigenvalues of `B`
  have hroots : (G.hashimotoMatrix ℂ ^ m).charpoly.roots =
      ((#G.edgeFinset - Fintype.card V) • {1, -1} + univ.val.bind fun v ↦ {r v, s v}).map
        (· ^ m) := by
    have h := (G.hashimotoMatrix ℂ).aroots_charpoly_pow (S := ℂ) (IsAlgClosed.splits _) m
    simp only [aroots_def, Algebra.algebraMap_self, Polynomial.map_id] at h
    rw [h, charpoly_hashimotoMatrix_eq_prod_of_add_of_mul hG hq hadd hmul,
      roots_multiset_prod_X_sub_C]
  have hk : ((#G.edgeFinset - Fintype.card V : ℕ) : ℝ) = #G.edgeFinset - Fintype.card V :=
    Nat.cast_sub (hG.card_le_card_edgeFinset (by omega))
  have hV (v : V) : r v ^ m + s v ^ m = ((lucasV (ev v) (q : ℝ) m : ℝ) : ℂ) := by
    rw [← lucasV_add_mul, hadd, hmul, ← Complex.ofReal_natCast]
    exact (map_lucasV Complex.ofRealHom _ _ m).symm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_natCast, ← trace_hashimotoMatrix_pow hm, trace_eq_sum_roots_charpoly, hroots]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_bind, Multiset.sum_bind, ← sum_eq_multiset_sum, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, hV,
    one_pow, nsmul_eq_mul, ← hk]
  push_cast
  ring

/-- The power-sum formula for perfect matchings (`q = 0`), where both sides vanish. -/
private theorem closedNonBacktrackingCount_eq_of_isRegularOfDegree_one
    (hG : G.IsRegularOfDegree 1) {m : ℕ} (hm : m ≠ 0) :
    (G.closedNonBacktrackingCount m : ℝ) =
      ((#G.edgeFinset : ℝ) - Fintype.card V) * (1 + (-1) ^ m) +
        ∑ v, lucasV ((G.isHermitian_adjMatrix ℝ).eigenvalues v) ((0 : ℕ) : ℝ) m := by
  set ev := (G.isHermitian_adjMatrix ℝ).eigenvalues with hev
  -- `B = 0`, every `λ_v` is `±1`, `∑ᵥ λ_v = tr A = 0` and `2 e = n`
  have hN : (G.closedNonBacktrackingCount m : ℝ) = 0 := by
    rw [← trace_hashimotoMatrix_pow hm,
      hashimotoMatrix_eq_zero_of_forall_degree_le_one fun v ↦ (hG v).le, zero_pow hm, trace_zero]
  have he : 2 * (#G.edgeFinset : ℝ) = Fintype.card V := by
    have h := G.sum_degrees_eq_twice_card_edges
    simp only [hG.degree_eq, sum_const, card_univ, smul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  have hsq (v : V) : ev v ^ 2 = 1 := by
    rw [← sq_abs, abs_eigenvalues_eq_one_of_isRegularOfDegree_one hG v, one_pow]
  have htr : ∑ v, ev v = 0 := by
    have h := (G.isHermitian_adjMatrix ℝ).trace_eq_sum_eigenvalues
    rw [trace_adjMatrix] at h
    simpa [hev] using h.symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp only [hN, Nat.cast_zero, Nat.succ_eq_add_one, lucasV_zero_right_succ]
  rcases Nat.even_or_odd (m + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
  · simp only [hj, ← two_mul, pow_mul, hsq, one_pow, neg_one_sq, sum_const, card_univ,
      nsmul_eq_mul, mul_one]
    linear_combination -he
  · simp only [hj, pow_succ, pow_mul, hsq, neg_one_sq, one_pow, one_mul]
    linear_combination -htr

/-- **The power-sum formula for closed non-backtracking walks.** If `G` is `(q + 1)`-regular with
`n` vertices, `e` edges and adjacency eigenvalues `λ_v`, then for `m ≥ 1` the number of closed
non-backtracking walks of length `m` is `N_m = (e - n) (1 + (-1) ^ m) + ∑ᵥ V_m(λ_v, q)`, where
`V_m(λ, q) = lucasV λ q m` is the `m`-th power sum of the roots of `X² - λ X + q`. -/
theorem closedNonBacktrackingCount_eq_of_isRegularOfDegree (hG : G.IsRegularOfDegree (q + 1))
    {m : ℕ} (hm : m ≠ 0) :
    (G.closedNonBacktrackingCount m : ℝ) =
      ((#G.edgeFinset : ℝ) - Fintype.card V) * (1 + (-1) ^ m) +
        ∑ v, lucasV ((G.isHermitian_adjMatrix ℝ).eigenvalues v) (q : ℝ) m := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact closedNonBacktrackingCount_eq_of_isRegularOfDegree_one hG hm
  · exact closedNonBacktrackingCount_eq_of_one_le hG hq hm

/-- A sum over the vertices splits according to whether `λ_v = q + 1`, `λ_v = -(q + 1)`, or
`|λ_v| ≠ q + 1`. -/
private theorem sum_eq_sum_eigenvalues_eq_add_sum_eigenvalues_eq_neg_add_sum (f : V → ℝ) :
    ∑ v, f v = ∑ v with (G.isHermitian_adjMatrix ℝ).eigenvalues v = q + 1, f v +
      ∑ v with (G.isHermitian_adjMatrix ℝ).eigenvalues v = -(q + 1), f v +
      ∑ v with |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≠ q + 1, f v := by
  have hq : (0 : ℝ) < q + 1 := by positivity
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  simp only [ne_eq, abs_eq hq.le]
  split_ifs <;> first | (exfalso; linarith) | (exfalso; tauto) | ring

/-- **The error term of the closed non-backtracking walk counts.** Let `G` be `(q + 1)`-regular
with `n` vertices, `e` edges, adjacency eigenvalues `λ_v`, and `κ`, `β` vertices with
`λ_v = q + 1`, `λ_v = -(q + 1)`. For `m ≥ 1`, the number `N_m` of closed non-backtracking walks of
length `m` differs from the main term `M_m = (e - n) (1 + (-1) ^ m) + κ (q ^ m + 1) +
β ((-q) ^ m + (-1) ^ m)` by the sum of `V_m(λ_v, q) = lucasV λ_v q m` over the vertices with
`|λ_v| ≠ q + 1`. -/
theorem closedNonBacktrackingCount_sub_eq_sum_of_isRegularOfDegree
    (hG : G.IsRegularOfDegree (q + 1)) {m : ℕ} (hm : m ≠ 0) :
    (G.closedNonBacktrackingCount m : ℝ) -
        (((#G.edgeFinset : ℝ) - Fintype.card V) * (1 + (-1) ^ m) +
          #{v | (G.isHermitian_adjMatrix ℝ).eigenvalues v = q + 1} * ((q : ℝ) ^ m + 1) +
          #{v | (G.isHermitian_adjMatrix ℝ).eigenvalues v = -(q + 1)} *
            ((-(q : ℝ)) ^ m + (-1) ^ m)) =
      ∑ v with |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≠ q + 1,
        lucasV ((G.isHermitian_adjMatrix ℝ).eigenvalues v) (q : ℝ) m := by
  set ev := (G.isHermitian_adjMatrix ℝ).eigenvalues
  -- the eigenvalues `±(q + 1)` have the roots `1, q` and `-1, -q`
  have h₁ : lucasV ((q : ℝ) + 1) q m = q ^ m + 1 := by
    simpa [add_comm] using lucasV_add_mul (q : ℝ) 1 m
  have h₂ : lucasV (-((q : ℝ) + 1)) q m = (-q) ^ m + (-1) ^ m := by
    rw [← lucasV_add_mul, neg_mul_neg, mul_one, neg_add]
  have hκ : ∑ v with ev v = q + 1, lucasV (ev v) (q : ℝ) m =
      #{v | ev v = q + 1} * ((q : ℝ) ^ m + 1) := by
    rw [sum_congr rfl fun v hv ↦ show lucasV (ev v) (q : ℝ) m = (q : ℝ) ^ m + 1 by
      rw [(mem_filter.1 hv).2, h₁], sum_const, nsmul_eq_mul]
  have hβ : ∑ v with ev v = -(q + 1), lucasV (ev v) (q : ℝ) m =
      #{v | ev v = -(q + 1)} * ((-(q : ℝ)) ^ m + (-1) ^ m) := by
    rw [sum_congr rfl fun v hv ↦ show lucasV (ev v) (q : ℝ) m = (-(q : ℝ)) ^ m + (-1) ^ m by
      rw [(mem_filter.1 hv).2, h₂], sum_const, nsmul_eq_mul]
  rw [closedNonBacktrackingCount_eq_of_isRegularOfDegree hG hm,
    sum_eq_sum_eigenvalues_eq_add_sum_eigenvalues_eq_neg_add_sum (G := G) (q := q), hκ, hβ]
  ring

/-- The number of vertices with `|λ_v| ≠ q + 1` is `n - κ - β`. -/
private theorem card_abs_eigenvalues_ne :
    (#{v | |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≠ q + 1} : ℝ) =
      Fintype.card V - #{v | (G.isHermitian_adjMatrix ℝ).eigenvalues v = q + 1} -
        #{v | (G.isHermitian_adjMatrix ℝ).eigenvalues v = -(q + 1)} := by
  have h := sum_eq_sum_eigenvalues_eq_add_sum_eigenvalues_eq_neg_add_sum (G := G) (q := q)
    fun _ ↦ (1 : ℝ)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  linarith

/-- **The Ramanujan property bounds the error term by `√q ^ m`.** If `G` is `(q + 1)`-regular and
Ramanujan, with `n` vertices and `κ`, `β` vertices with `λ_v = q + 1`, `λ_v = -(q + 1)`, then for
every `m ≥ 1` the number `N_m` of closed non-backtracking walks of length `m` satisfies
`|N_m - M_m| ≤ 2 (n - κ - β) √q ^ m`, with `M_m = (e - n) (1 + (-1) ^ m) + κ (q ^ m + 1) +
β ((-q) ^ m + (-1) ^ m)` the main term. -/
theorem IsRamanujan.abs_closedNonBacktrackingCount_sub_le (hRam : G.IsRamanujan q)
    (hG : G.IsRegularOfDegree (q + 1)) {m : ℕ} (hm : m ≠ 0) :
    |(G.closedNonBacktrackingCount m : ℝ) -
        (((#G.edgeFinset : ℝ) - Fintype.card V) * (1 + (-1) ^ m) +
          #{v | (G.isHermitian_adjMatrix ℝ).eigenvalues v = q + 1} * ((q : ℝ) ^ m + 1) +
          #{v | (G.isHermitian_adjMatrix ℝ).eigenvalues v = -(q + 1)} *
            ((-(q : ℝ)) ^ m + (-1) ^ m))| ≤
      2 * ((Fintype.card V : ℝ) - #{v | (G.isHermitian_adjMatrix ℝ).eigenvalues v = q + 1} -
        #{v | (G.isHermitian_adjMatrix ℝ).eigenvalues v = -(q + 1)}) * √q ^ m := by
  rw [closedNonBacktrackingCount_sub_eq_sum_of_isRegularOfDegree hG hm, ← card_abs_eigenvalues_ne]
  refine (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun v hv ↦ abs_lucasV_le_of_sq_le
    ((Real.abs_le_two_mul_sqrt_iff q.cast_nonneg).1
      ((G.isRamanujan_def q).1 hRam v (mem_filter.1 hv).2)) m).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  ring

/-- **The Ramanujan property as a square-root error term.** A `(q + 1)`-regular graph is Ramanujan
if and only if there is a constant `c` such that, for every `m ≥ 1`, the number `N_m` of closed
non-backtracking walks of length `m` satisfies `|N_m - M_m| ≤ c √q ^ m`, where
`M_m = (e - n) (1 + (-1) ^ m) + κ (q ^ m + 1) + β ((-q) ^ m + (-1) ^ m)` is the main term built
from the numbers `n` of vertices and `e` of edges and the numbers `κ`, `β` of vertices with
`λ_v = q + 1`, `λ_v = -(q + 1)`. -/
theorem isRamanujan_iff_exists_abs_closedNonBacktrackingCount_sub_le
    (hG : G.IsRegularOfDegree (q + 1)) :
    G.IsRamanujan q ↔ ∃ c : ℝ, ∀ m ≠ 0,
      |(G.closedNonBacktrackingCount m : ℝ) -
          (((#G.edgeFinset : ℝ) - Fintype.card V) * (1 + (-1) ^ m) +
            #{v | (G.isHermitian_adjMatrix ℝ).eigenvalues v = q + 1} * ((q : ℝ) ^ m + 1) +
            #{v | (G.isHermitian_adjMatrix ℝ).eigenvalues v = -(q + 1)} *
              ((-(q : ℝ)) ^ m + (-1) ^ m))| ≤ c * √q ^ m := by
  refine ⟨fun hRam ↦ ⟨_, fun m hm ↦ hRam.abs_closedNonBacktrackingCount_sub_le hG hm⟩, ?_⟩
  rintro ⟨c, hc⟩
  by_contra hRam
  set ev := (G.isHermitian_adjMatrix ℝ).eigenvalues with hev
  obtain ⟨v₀, hv₀, hlt⟩ : ∃ v, |ev v| ≠ q + 1 ∧ 2 * √q < |ev v| := by
    simpa [isRamanujan_def] using hRam
  -- the eigenvalue `λ_{v₀}` makes `N_{2k} - M_{2k}` grow like `rᵏ` with `r > q`
  obtain ⟨r, hqr, hr⟩ := exists_lt_forall_pow_le_lucasV_two_mul (P := ev v₀) (Q := q) <| by
    by_contra! h
    exact hlt.not_ge ((Real.abs_le_two_mul_sqrt_iff q.cast_nonneg).2 h)
  have hr0 : 0 < r := q.cast_nonneg.trans_lt hqr
  set C : ℝ := c + 2 * Fintype.card V
  have hbound (k : ℕ) (hk : k ≠ 0) : r ^ k ≤ C * (q : ℝ) ^ k := by
    have h := hc (2 * k) (by omega)
    have hmem : v₀ ∈ univ.filter fun v ↦ |ev v| ≠ q + 1 := mem_filter.2 ⟨mem_univ _, hv₀⟩
    rw [closedNonBacktrackingCount_sub_eq_sum_of_isRegularOfDegree hG (by omega), ← hev, pow_mul,
      Real.sq_sqrt q.cast_nonneg, ← add_sum_erase _ _ hmem] at h
    -- every other vertex contributes `V_{2k} = V_k² - 2 qᵏ ≥ -2 qᵏ`
    have hrest : #((univ.filter fun v ↦ |ev v| ≠ q + 1).erase v₀) • (-(2 * (q : ℝ) ^ k)) ≤
        ∑ v ∈ (univ.filter fun v ↦ |ev v| ≠ q + 1).erase v₀, lucasV (ev v) (q : ℝ) (2 * k) := by
      rw [← sum_const]
      refine sum_le_sum fun v _ ↦ ?_
      rw [lucasV_two_mul]
      linarith [sq_nonneg (lucasV (ev v) (q : ℝ) k)]
    have hcard : (#((univ.filter fun v ↦ |ev v| ≠ q + 1).erase v₀) : ℝ) * (q : ℝ) ^ k ≤
        Fintype.card V * (q : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) (by positivity)
    rw [nsmul_eq_mul] at hrest
    linarith [le_abs_self (lucasV (ev v₀) (q : ℝ) (2 * k) +
      ∑ v ∈ (univ.filter fun v ↦ |ev v| ≠ q + 1).erase v₀, lucasV (ev v) (q : ℝ) (2 * k)), hr k]
  -- but `C (q / r)ᵏ → 0`
  have hlim : Filter.Tendsto (fun k : ℕ ↦ C * (q / r) ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg q.cast_nonneg hr0.le)
      ((div_lt_one hr0).2 hqr)).const_mul C
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  have hk' := hk (k + 1) (by omega)
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hr0 _)] at hk'
  exact hk'.not_ge (hbound (k + 1) (by omega))

end SimpleGraph
