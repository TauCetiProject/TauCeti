/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.DistAdjMatrix
public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.PredistancePolynomial
import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.DistinctEigenvalues
import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.AssociationScheme
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# The spectral excess theorem

Let `G` be a connected `k`-regular graph on `n` vertices with adjacency matrix `A`, distance
matrices `A_i`, `D + 1` distinct adjacency eigenvalues and predistance polynomials `p_i`. The
*spectral excess* of `G` is `p_D(k)`. The average number `κ_D` of vertices at distance `D` from a
vertex is at most the spectral excess, and the two are equal exactly when `G` is
distance-regular. In that case `p_i(A) = A_i` for every `i`, and `p_i(k)` is the number of vertices
at distance `i` from a vertex.

The entry of `p_i(A)` at `(x, y)` vanishes for `i < dist x y`, as `p_i` has degree at most `i`, and
`∑_i p_i(A)` is the all-ones matrix. So the entry of `p_D(A)` at a pair at distance `D` is `1`, and
since `p_D(k) = ⟨p_D, p_D⟩` is the normalized sum of the squares of the entries of `p_D(A)`,

  `p_D(k) - κ_D = (1 / n) ∑_(x, y) (p_D(A) - A_D)_(x, y)²`.

This gives the inequality, with equality exactly when `p_D(A) = A_D`. In that case the three-term
recurrence of the `p_i` shows, by downward induction on `i`, that the entry of `p_i(A)` at `(x, y)`
also vanishes for `dist x y < i`. So `p_i(A) = A_i` for every `i`, the recurrence becomes one for
the `A_i`, and `G` is distance-regular. Conversely, on a distance-regular graph the entries of the
`p_i(A)` depend only on the distance, and orthogonality gives `p_i(A) = A_i`.

The proof of Fiol, Gago and Garriga, which Brouwer and Haemers follow, bounds `κ_D` by projecting
`A_D` on the polynomials in `A`, and compares `∑_i p_i(A)` with `∑_i A_i` in the downward induction.
Here the identity replaces the projection, and the recurrence alone gives the vanishing.

## Main results

* `SimpleGraph.Connected.eval_predistancePolynomial_sub_card_dist_div_card`: the identity for
  `p_D(k) - κ_D`; `SimpleGraph.Connected.card_dist_div_card_le_eval_predistancePolynomial`: the
  inequality `κ_D ≤ p_D(k)`. Both hold when there are at most `D + 1` distinct eigenvalues.
* `SimpleGraph.IsDistanceRegular.aeval_predistancePolynomial`: `p_i(A) = A_i` on a
  distance-regular graph.
* `SimpleGraph.IsDistanceRegular.eval_predistancePolynomial`: `p_i(k) = k_i` on a distance-regular
  graph.
* `SimpleGraph.Connected.isDistanceRegular_iff_aeval_predistancePolynomial_eq`: a connected regular
  graph is distance-regular exactly when `p_D(A) = A_D`.
* `SimpleGraph.spectral_excess`: **the spectral excess theorem**.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.11 and
  Theorem 12.11.1, pp. 183–184.
* M. A. Fiol, S. Gago and E. Garriga, *A simple proof of the spectral excess theorem for
  distance-regular graphs*, Linear Algebra Appl. 432 (2010), 2418–2422.
-/

public section

open Finset Matrix Polynomial TauCeti TauCeti.OrthogonalPolynomials

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-! ### Entries of the predistance polynomials at the adjacency matrix -/

/-- On a connected `k`-regular graph, let `x`, `y` be at distance `i`. If the entries of the
`p_j(A)` at `(x, y)` vanish for `j > i`, then the entry of `p_i(A)` is `1`, since those of all the
`p_j(A)` sum to `1`. -/
private theorem aeval_predistancePolynomial_dist_apply_eq_one (hc : G.Connected)
    (hk : G.IsRegularOfDegree k) {x y : V}
    (h : ∀ j, G.dist x y < j → aeval (G.adjMatrix ℝ) (G.predistancePolynomial k j) x y = 0) :
    aeval (G.adjMatrix ℝ) (G.predistancePolynomial k (G.dist x y)) x y = 1 := by
  have hJ := congrFun₂ (G.sum_aeval_predistancePolynomial hc hk) x y
  rw [Matrix.sum_apply, of_apply, Finset.sum_eq_single (G.dist x y)] at hJ
  · exact hJ
  · intro j _ hj
    obtain hj | hj := hj.lt_or_gt
    · exact G.aeval_predistancePolynomial_apply_eq_zero_of_lt_dist _ hj
    · exact h j hj
  · intro hx
    simp [G.predistancePolynomial_eq_zero _ (not_lt.1 (mt mem_range.2 hx))]

/-- On a connected `k`-regular graph, if the entry of each `p_j(A)` vanishes at the pairs at
distance less than `j`, then `p_i(A) = A_i` for every `i`. -/
private theorem aeval_predistancePolynomial_eq_distAdjMatrix (hc : G.Connected)
    (hk : G.IsRegularOfDegree k)
    (h : ∀ j x y, G.dist x y < j →
      aeval (G.adjMatrix ℝ) (G.predistancePolynomial k j) x y = 0) (i : ℕ) :
    aeval (G.adjMatrix ℝ) (G.predistancePolynomial k i) = G.distAdjMatrix ℝ i := by
  ext x y
  rw [distAdjMatrix_apply]
  obtain hi | rfl | hi := lt_trichotomy (G.dist x y) i
  · rw [h i x y hi, ite_eq_right hi.ne]
  · rw [aeval_predistancePolynomial_dist_apply_eq_one hc hk fun j ↦ h j x y, ite_eq_left rfl]
  · rw [G.aeval_predistancePolynomial_apply_eq_zero_of_lt_dist _ hi, ite_eq_right hi.ne']

/-! ### The predistance polynomials of a distance-regular graph -/

namespace IsDistanceRegular

variable (hG : G.IsDistanceRegular)
include hG

/-- **Predistance polynomials of a distance-regular graph.** On a distance-regular graph, which is
`b_0`-regular, the predistance polynomials at `b_0` satisfy `p_i(A) = A_i` for every `i`; for `i`
beyond the diameter both sides are `0`. -/
theorem aeval_predistancePolynomial (i : ℕ) :
    aeval (G.adjMatrix ℝ) (G.predistancePolynomial (G.intersectionB 0) i) =
      G.distAdjMatrix ℝ i := by
  have hk := hG.isRegularOfDegree
  have := hG.connected.nonempty
  refine aeval_predistancePolynomial_eq_distAdjMatrix hG.connected hk (fun i ↦ ?_) i
  -- By strong induction on `i`: for `j = dist u v < i` the entries of `p_j(A)` vanish off the pairs
  -- at distance `j`, so `0 = ⟨p_i, p_j⟩` makes the constant entry of `p_i(A)` at these pairs `0`.
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro u v huv
    obtain hi | hi := le_or_gt #G.adjSpectrum.toFinset i
    · simp [G.predistancePolynomial_eq_zero _ hi]
    set j := G.dist u v
    set p := G.predistancePolynomial (G.intersectionB 0)
    set P := fun l ↦ aeval (G.adjMatrix ℝ) (p l)
    have hpt (x y : V) : P i x y * P j x y * P j u v = P i u v * (P j x y * P j x y) := by
      obtain h | h | h := lt_trichotomy (G.dist x y) j
      · simp [P, ih j huv x y h]
      · simp only [P, hG.aeval_adjMatrix_apply_eq_of_dist_eq _ h, mul_assoc]
      · simp [P, p, G.aeval_predistancePolynomial_apply_eq_zero_of_lt_dist _ h]
    have h0 : ∑ x, ∑ y, P i x y * P j x y = 0 := by
      have h := pairing_adjSpectralMeasure_eq_sum_aeval_apply_mul G (p i) (p j)
      rw [pairing_predistancePolynomial_eq_zero_of_ne _ _ huv.ne'] at h
      exact (div_eq_zero_iff.1 h.symm).resolve_right (by simp)
    have h1 : ∑ x, ∑ y, P j x y * P j x y ≠ 0 := by
      have h := pairing_adjSpectralMeasure_eq_sum_aeval_apply_mul G (p j) (p j)
      have hpos := (G.predistancePolynomial_spec hk (j := 0) (huv.trans hi)).2.2
      rw [← pairing_predistancePolynomial_self, h] at hpos
      exact (div_ne_zero_iff.1 hpos.ne').1
    have h2 := congrArg (· * P j u v) h0
    simp only [sum_mul, hpt, zero_mul, ← mul_sum] at h2
    exact (mul_eq_zero.1 h2).resolve_right h1

/-- On a distance-regular graph `p_i(b_0) = k_i`, the number of vertices at distance `i` from a
vertex. -/
theorem eval_predistancePolynomial (i : ℕ) :
    (G.predistancePolynomial (G.intersectionB 0) i).eval (G.intersectionB 0 : ℝ) =
      G.sphereCount i := by
  have := hG.connected.nonempty
  have hsq (x y : V) : G.distAdjMatrix ℝ i x y * G.distAdjMatrix ℝ i x y =
      if G.dist x y = i then 1 else 0 := by simp
  rw [← pairing_predistancePolynomial_self, pairing_adjSpectralMeasure_eq_sum_aeval_apply_mul,
    hG.aeval_predistancePolynomial, div_eq_iff (by simp)]
  simp only [hsq, sum_boole, hG.card_dist_eq_sphereCount, sum_const, card_univ, nsmul_eq_mul,
    mul_comm]

end IsDistanceRegular

/-! ### The spectral excess theorem -/

/-- On a `k`-regular graph the matrices `r_j(A)` and `p_j(A)`, where `r_j` is the monic orthogonal
polynomial of degree `j`, are nonzero multiples of each other; both are `0` for `j > D`. -/
private theorem exists_aeval_monic_eq_smul (hk : G.IsRegularOfDegree k) (j : ℕ) :
    ∃ s : ℝ, s ≠ 0 ∧ aeval (G.adjMatrix ℝ) (monic G.adjSpectralMeasure j) =
      s • aeval (G.adjMatrix ℝ) (G.predistancePolynomial k j) := by
  cases isEmpty_or_nonempty V
  · exact ⟨1, one_ne_zero, Subsingleton.elim _ _⟩
  obtain hj | hj := lt_or_ge j #G.adjSpectrum.toFinset
  · have hpos := (G.predistancePolynomial_spec hk (j := 0) hj).2.2
    rw [predistancePolynomial_def, eval_mul, eval_C] at hpos
    have hs := left_ne_zero_of_mul hpos.ne'
    exact ⟨_, inv_ne_zero hs, by
      rw [predistancePolynomial_def, ← smul_eq_C_mul, map_smul, inv_smul_smul₀ hs]⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    -- `⟨r_j, r_j⟩ = 0`, so all entries of `r_j(A)` vanish.
    have h : normSq G.adjSpectralMeasure (monic G.adjSpectralMeasure) j = 0 :=
      (normSq_monic_eq_zero_iff G.integrable_pow_adjSpectralMeasure).2 (by simpa using hj)
    rw [normSq_def, pairing_adjSpectralMeasure_eq_sum_aeval_apply_mul, div_eq_zero_iff,
      or_iff_left hn, ← trace_transpose_mul_eq_sum, trace_transpose_mul_self_eq_zero_iff] at h
    rw [h, G.predistancePolynomial_eq_zero _ hj, map_zero, smul_zero]

/-- **The three-term recurrence of the predistance polynomials** of a `k`-regular graph at the
adjacency matrix: for `i < D`, `A p_(i+1)(A) = a p_(i+2)(A) + b p_(i+1)(A) + c p_i(A)` with
`c ≠ 0`. -/
private theorem exists_adjMatrix_mul_aeval_predistancePolynomial_eq
    (hk : G.IsRegularOfDegree k) {i : ℕ} (hi : i + 1 < #G.adjSpectrum.toFinset) :
    ∃ a b c : ℝ, c ≠ 0 ∧
      G.adjMatrix ℝ * aeval (G.adjMatrix ℝ) (G.predistancePolynomial k (i + 1)) =
        a • aeval (G.adjMatrix ℝ) (G.predistancePolynomial k (i + 2)) +
          b • aeval (G.adjMatrix ℝ) (G.predistancePolynomial k (i + 1)) +
          c • aeval (G.adjMatrix ℝ) (G.predistancePolynomial k i) := by
  obtain ⟨s₀, hs₀, h₀⟩ := exists_aeval_monic_eq_smul hk i
  obtain ⟨s₁, hs₁, h₁⟩ := exists_aeval_monic_eq_smul hk (i + 1)
  obtain ⟨s₂, -, h₂⟩ := exists_aeval_monic_eq_smul hk (i + 2)
  have hlt : ((i + 1 : ℕ) : ℕ∞) < G.adjSpectralMeasure.support.encard := by
    rw [support_adjSpectralMeasure, Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_lt.2 hi
  have hβ := beta_pos_of_lt_encard G.integrable_pow_adjSpectralMeasure hlt
  have hrec := congrArg (aeval (G.adjMatrix ℝ))
    (monic_succ_of_lt_encard G.integrable_pow_adjSpectralMeasure hlt)
  simp only [map_sub, map_mul, aeval_X, sub_mul, ← smul_eq_C_mul, map_smul, Nat.add_sub_cancel,
    h₀, h₁, h₂, Matrix.mul_smul] at hrec
  refine ⟨s₁⁻¹ * s₂, alpha G.adjSpectralMeasure (i + 1),
    s₁⁻¹ * (beta G.adjSpectralMeasure (i + 1) * s₀),
    mul_ne_zero (inv_ne_zero hs₁) (mul_ne_zero hβ.ne' hs₀), ?_⟩
  refine smul_right_injective _ hs₁ ?_
  simp only [smul_add, smul_smul, mul_inv_cancel_left₀ hs₁]
  rw [hrec, mul_comm s₁]
  simp only [smul_smul]
  abel

/-- On a `k`-regular graph with `D + 1` distinct eigenvalues, if `p_D(A) = A_D`, then the entry of
each `p_i(A)` vanishes at the pairs at distance less than `i`. -/
private theorem aeval_predistancePolynomial_apply_eq_zero_of_dist_lt
    (hk : G.IsRegularOfDegree k) {D : ℕ} (hD : #G.adjSpectrum.toFinset = D + 1)
    (h : aeval (G.adjMatrix ℝ) (G.predistancePolynomial k D) = G.distAdjMatrix ℝ D) (i : ℕ)
    (x y : V) (hi : G.dist x y < i) :
    aeval (G.adjMatrix ℝ) (G.predistancePolynomial k i) x y = 0 := by
  have hbig (j : ℕ) (hj : D < j) (x y : V) :
      aeval (G.adjMatrix ℝ) (G.predistancePolynomial k j) x y = 0 := by
    simp [G.predistancePolynomial_eq_zero _ (hD.trans_le hj)]
  obtain hDi | hDi := lt_or_ge D i
  · exact hbig i hDi x y
  -- Downward induction from `D`, for `i` and `i + 1` together.
  suffices H : (∀ x y, G.dist x y < i →
      aeval (G.adjMatrix ℝ) (G.predistancePolynomial k i) x y = 0) ∧
      ∀ x y, G.dist x y < i + 1 →
        aeval (G.adjMatrix ℝ) (G.predistancePolynomial k (i + 1)) x y = 0 from H.1 x y hi
  clear hi x y
  induction hDi using Nat.decreasingInduction with
  | self => exact ⟨fun x y hxy ↦ by simp [h, hxy.ne], fun x y _ ↦ hbig _ D.lt_succ_self x y⟩
  | of_succ i hi ih =>
    refine ⟨fun x y hxy ↦ ?_, ih.1⟩
    obtain ⟨a, b, c, hc0, hrec⟩ :=
      exists_adjMatrix_mul_aeval_predistancePolynomial_eq hk (i := i) (by omega)
    -- At `(x, y)` all terms of the recurrence but `c p_i(A)` vanish: the entry of `A p_(i+1)(A)`
    -- is a sum over the neighbours `z` of `x`, and `dist z y < i + 1`.
    have hxy' := congrFun₂ hrec x y
    rw [adjMatrix_mul_apply, Finset.sum_eq_zero fun z hz ↦ ih.1 z y ?_] at hxy'
    · simpa [ih.1 x y (by omega), ih.2 x y (by omega), hc0] using hxy'
    · have h1 := ((G.mem_neighborFinset x z).1 hz).diff_dist_adj (u := y)
      rw [dist_comm] at hxy ⊢
      omega

/-- On a connected `k`-regular graph with at most `D + 1` distinct eigenvalues,
`p_D(k) - κ_D = (1 / n) ∑_(x, y) (p_D(A) - A_D)_(x, y)²`, where `κ_D` is the average number of
vertices at distance `D` from a vertex. -/
theorem Connected.eval_predistancePolynomial_sub_card_dist_div_card (hc : G.Connected)
    (hk : G.IsRegularOfDegree k) {D : ℕ} (hD : #G.adjSpectrum.toFinset ≤ D + 1) :
    (G.predistancePolynomial k D).eval (k : ℝ) -
        (#{p : V × V | G.dist p.1 p.2 = D} : ℝ) / Fintype.card V =
      (∑ x, ∑ y, (aeval (G.adjMatrix ℝ) (G.predistancePolynomial k D) - G.distAdjMatrix ℝ D) x y
        ^ 2) / Fintype.card V := by
  set P := aeval (G.adjMatrix ℝ) (G.predistancePolynomial k D) with hP
  have hsq (x y : V) : (P - G.distAdjMatrix ℝ D) x y ^ 2 =
      P x y * P x y - if G.dist x y = D then 1 else 0 := by
    rw [Matrix.sub_apply, distAdjMatrix_apply]
    split_ifs with h
    · subst h
      rw [hP, aeval_predistancePolynomial_dist_apply_eq_one hc hk fun j hj ↦ by
        simp [G.predistancePolynomial_eq_zero _ (hD.trans hj)]]
      norm_num
    · ring
  have hcard : (#{p : V × V | G.dist p.1 p.2 = D} : ℝ) =
      ∑ x, ∑ y, if G.dist x y = D then 1 else 0 := by
    rw [← Fintype.sum_prod_type', sum_boole]
  rw [hcard, ← pairing_predistancePolynomial_self,
    pairing_adjSpectralMeasure_eq_sum_aeval_apply_mul, ← hP, ← sub_div]
  simp only [hsq, sum_sub_distrib]

/-- **The spectral excess inequality.** On a connected `k`-regular graph with at most `D + 1`
distinct eigenvalues, the average number of vertices at distance `D` from a vertex is at most
`p_D(k)`. -/
theorem Connected.card_dist_div_card_le_eval_predistancePolynomial (hc : G.Connected)
    (hk : G.IsRegularOfDegree k) {D : ℕ} (hD : #G.adjSpectrum.toFinset ≤ D + 1) :
    (#{p : V × V | G.dist p.1 p.2 = D} : ℝ) / Fintype.card V ≤
      (G.predistancePolynomial k D).eval (k : ℝ) := by
  rw [← sub_nonneg, hc.eval_predistancePolynomial_sub_card_dist_div_card hk hD]
  positivity

/-- A connected `k`-regular graph with `D + 1` distinct eigenvalues is distance-regular exactly
when `p_D(A)` is the distance matrix `A_D`. -/
theorem Connected.isDistanceRegular_iff_aeval_predistancePolynomial_eq {D : ℕ}
    (hc : G.Connected) (hk : G.IsRegularOfDegree k) (hD : #G.adjSpectrum.toFinset = D + 1) :
    G.IsDistanceRegular ↔
      aeval (G.adjMatrix ℝ) (G.predistancePolynomial k D) = G.distAdjMatrix ℝ D := by
  have := hc.nonempty
  refine ⟨fun hG ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x⟩ := hc.nonempty
    rw [← hG.aeval_predistancePolynomial, ← hk.degree_eq x, hG.isRegularOfDegree.degree_eq x]
  have hA := aeval_predistancePolynomial_eq_distAdjMatrix hc hk
    (aeval_predistancePolynomial_apply_eq_zero_of_dist_lt hk hD h)
  have hG := connected_iff_ediam_ne_top.1 hc
  -- By the recurrence, the entries of `A A_j` depend only on the distance.
  have hmem (j : ℕ) : G.adjMatrix ℝ * G.distAdjMatrix ℝ j ∈ bmAlgebra G.distRel := by
    have hA' (i : ℕ) (a : ℝ) : a • G.distAdjMatrix ℝ i ∈ bmAlgebra G.distRel :=
      Submodule.smul_mem _ _ (distAdjMatrix_mem_bmAlgebra hG i)
    obtain _ | j := j
    · rw [hc.preconnected.distAdjMatrix_zero, Matrix.mul_one, ← distAdjMatrix_one]
      exact distAdjMatrix_mem_bmAlgebra hG 1
    obtain hj | hj := lt_or_ge (j + 1) #G.adjSpectrum.toFinset
    · obtain ⟨a, b, c, -, hrec⟩ := exists_adjMatrix_mul_aeval_predistancePolynomial_eq hk hj
      simp only [hA] at hrec
      rw [hrec]
      exact add_mem (add_mem (hA' _ a) (hA' _ b)) (hA' _ c)
    · rw [← hA, G.predistancePolynomial_eq_zero _ hj, map_zero, Matrix.mul_zero]
      exact zero_mem _
  refine isDistanceRegular_iff_card_adj_dist_eq.2 ⟨hc, fun x y x' y' hxy j ↦ ?_⟩
  rw [← Nat.cast_inj (R := ℝ), ← adjMatrix_mul_distAdjMatrix_apply_eq_card,
    ← adjMatrix_mul_distAdjMatrix_apply_eq_card]
  exact (mem_bmAlgebra_distRel_iff hG).1 (hmem j) y x y' x'
    (by rwa [dist_comm, dist_comm (u := y')])

/-- **The spectral excess theorem.** For a connected `k`-regular graph with `D + 1` distinct
eigenvalues, the average number `κ_D` of vertices at distance `D` from a vertex is at most
`p_D(k)`, with equality exactly when the graph is distance-regular. -/
theorem spectral_excess (hc : G.Connected) (hk : G.IsRegularOfDegree k) :
    (#{p : V × V | G.dist p.1 p.2 = #G.adjSpectrum.toFinset - 1} : ℝ) / Fintype.card V ≤
        (G.predistancePolynomial k (#G.adjSpectrum.toFinset - 1)).eval (k : ℝ) ∧
      ((#{p : V × V | G.dist p.1 p.2 = #G.adjSpectrum.toFinset - 1} : ℝ) / Fintype.card V =
          (G.predistancePolynomial k (#G.adjSpectrum.toFinset - 1)).eval (k : ℝ) ↔
        G.IsDistanceRegular) := by
  have := hc.nonempty
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hD : #G.adjSpectrum.toFinset = #G.adjSpectrum.toFinset - 1 + 1 := by
    have := G.diam_add_one_le_card_adjSpectrum_toFinset
    omega
  refine ⟨hc.card_dist_div_card_le_eval_predistancePolynomial hk hD.le, ?_⟩
  rw [hc.isDistanceRegular_iff_aeval_predistancePolynomial_eq hk hD, eq_comm, ← sub_eq_zero,
    hc.eval_predistancePolynomial_sub_card_dist_div_card hk hD.le, div_eq_zero_iff, or_iff_left hn]
  simp only [sq, ← trace_transpose_mul_eq_sum, trace_transpose_mul_self_eq_zero_iff, sub_eq_zero]

end SimpleGraph
