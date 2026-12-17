/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.SeparatedSets
import TauCeti.Combinatorics.SimpleGraph.BallPacking
import TauCeti.Combinatorics.SimpleGraph.Diam
import TauCeti.Combinatorics.SimpleGraph.Metric
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# Quenell's lower bound on adjacency eigenvalues from the diameter

If every vertex of a finite graph has degree at least `k`, then the graph induced on a ball has a
large top eigenvalue, and a graph of large diameter contains many such balls far apart from each
other. Together with the bound of adjacency eigenvalues by separated induced subgraphs
(`SimpleGraph.exists_largestEigenvalue_induce_le_adjEigenvalues_of_separated_sets`) this bounds the
higher adjacency eigenvalues of graphs of large diameter from below.

## Main results

* `SimpleGraph.lt_largestEigenvalue_induce_ball`: if every vertex of the open ball of radius
  `r ≥ 2` around `c` has degree at least `k ≥ 1`, the graph induced on this ball has largest
  adjacency eigenvalue greater than `2 √(k - 1) cos (π / (r + 1))`.
* `SimpleGraph.lt_adjEigenvalues_of_le_diam`: **Quenell's bound.** If every vertex has degree at
  least `k`, `1 ≤ i` and `4 i ≤ D = G.diam`, the adjacency eigenvalue of index `i` (the
  `(i + 1)`-st largest one) is greater than `2 √(k - 1) cos (π / (⌊D / (2 i)⌋ + 1))`.

## Implementation notes

The test vector on the ball around `c` is radial, `x ↦ σ (dist c x)`. The sequence `σ` is the
radial eigenfunction of the infinite `k`-regular tree for the eigenvalue `μ`: `σ 0 = 1`,
`k σ 1 = μ` and `(k - 1) σ (j + 2) = μ σ (j + 1) - σ j`. For `μ ≤ k` it decreases as long as it
stays nonnegative; cut off at its first nonpositive value, it is a nonnegative, antitone sequence
with `A f ≥ μ f` entrywise, because every vertex at distance `j + 1` from `c` has a neighbour at
distance `j` and its other neighbours are at distance at most `j + 2`. For
`μ = 2 √(k - 1) cos θ`, `θ = π / (r + 1)`, the closed form
`k sin θ (√(k - 1)) ^ j σ j = k sin θ cos (j θ) + (k - 2) cos θ sin (j θ)` shows `σ r < 0`; by
continuity in `μ` the same holds for some slightly larger `μ`, which gives the strict inequality.

Quenell picks instead the value of `μ` for which the first zero of `σ` is exactly `r`; the
continuity argument avoids locating this zero.

## References

* G. T. Quenell, *Eigenvalue comparisons in graph theory*, Pacific J. Math. 176 (1996),
  no. 2, 443–461, Lemmas 4.1–4.3, Theorem 5.2 and Theorem 6.2.
-/

public section

open Finset Matrix Real

namespace SimpleGraph

/-! ### The radial sequence -/

/-- The radial eigenfunction of the `k`-regular tree for the eigenvalue `μ`. -/
private noncomputable def treeSeq (k μ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => μ / k
  | j + 2 => (μ * treeSeq k μ (j + 1) - treeSeq k μ j) / (k - 1)

private theorem treeSeq_zero (k μ : ℝ) : treeSeq k μ 0 = 1 := by
  rw [treeSeq]

private theorem treeSeq_one (k μ : ℝ) : treeSeq k μ 1 = μ / k := by
  rw [treeSeq]

private theorem treeSeq_add_two (k μ : ℝ) (j : ℕ) :
    treeSeq k μ (j + 2) = (μ * treeSeq k μ (j + 1) - treeSeq k μ j) / (k - 1) := by
  rw [treeSeq]

private theorem continuous_treeSeq (k : ℝ) (j : ℕ) : Continuous fun μ ↦ treeSeq k μ j := by
  suffices h : ∀ j, Continuous (fun μ ↦ treeSeq k μ j) ∧ Continuous fun μ ↦ treeSeq k μ (j + 1)
    from (h j).1
  intro j
  induction j with
  | zero =>
    simp only [zero_add, treeSeq_zero, treeSeq_one]
    exact ⟨continuous_const, continuous_id.div_const _⟩
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    simp only [treeSeq_add_two]
    exact ((continuous_id.mul ih.2).sub ih.1).div_const _

/-- For `μ ≤ k` the radial sequence decreases as long as it stays nonnegative. -/
private theorem treeSeq_succ_le {k μ : ℝ} (hk : 1 ≤ k) (hμ : μ ≤ k) {j : ℕ}
    (hpos : ∀ i ≤ j, 0 ≤ treeSeq k μ i) : treeSeq k μ (j + 1) ≤ treeSeq k μ j := by
  induction j with
  | zero =>
    rw [treeSeq_zero, treeSeq_one, div_le_one (by linarith)]
    exact hμ
  | succ j ih =>
    have h1 := ih fun i hi ↦ hpos i (by omega)
    have h2 := hpos (j + 1) le_rfl
    obtain rfl | hk := hk.eq_or_lt
    · rw [treeSeq_add_two, sub_self, div_zero]
      exact h2
    rw [treeSeq_add_two, div_le_iff₀ (by linarith)]
    nlinarith

/-- The closed form of the radial sequence at `μ = 2 √(k - 1) cos θ`. -/
private theorem mul_treeSeq_eq {k : ℝ} (hk : 1 < k) (θ : ℝ) (j : ℕ) :
    k * sin θ * √(k - 1) ^ j * treeSeq k (2 * √(k - 1) * cos θ) j =
      k * sin θ * cos (j * θ) + (k - 2) * cos θ * sin (j * θ) := by
  have hs : √(k - 1) ^ 2 = k - 1 := sq_sqrt (by linarith)
  have hk0 : k ≠ 0 := by positivity
  have hk1 : k - 1 ≠ 0 := by linarith
  suffices h : ∀ j : ℕ,
      (k * sin θ * √(k - 1) ^ j * treeSeq k (2 * √(k - 1) * cos θ) j =
        k * sin θ * cos (j * θ) + (k - 2) * cos θ * sin (j * θ)) ∧
      (k * sin θ * √(k - 1) ^ (j + 1) * treeSeq k (2 * √(k - 1) * cos θ) (j + 1) =
        k * sin θ * cos ((j + 1 : ℕ) * θ) + (k - 2) * cos θ * sin ((j + 1 : ℕ) * θ))
    from (h j).1
  intro j
  induction j with
  | zero =>
    refine ⟨by simp [treeSeq_zero], ?_⟩
    rw [treeSeq_one]
    simp only [zero_add, pow_one, Nat.cast_one, one_mul]
    field_simp
    rw [hs]
    ring
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨h0, h1⟩ := ih
    have hc : cos ((j + 2 : ℕ) * θ) = 2 * cos θ * cos ((j + 1 : ℕ) * θ) - cos (j * θ) := by
      have e1 : ((j + 2 : ℕ) : ℝ) * θ = (j + 1 : ℕ) * θ + θ := by push_cast; ring
      have e2 : (j : ℝ) * θ = (j + 1 : ℕ) * θ - θ := by push_cast; ring
      rw [e1, e2, cos_add, cos_sub]
      ring
    have hs' : sin ((j + 2 : ℕ) * θ) = 2 * cos θ * sin ((j + 1 : ℕ) * θ) - sin (j * θ) := by
      have e1 : ((j + 2 : ℕ) : ℝ) * θ = (j + 1 : ℕ) * θ + θ := by push_cast; ring
      have e2 : (j : ℝ) * θ = (j + 1 : ℕ) * θ - θ := by push_cast; ring
      rw [e1, e2, sin_add, sin_sub]
      ring
    rw [show j + 1 + 1 = j + 2 from rfl, hc, hs', treeSeq_add_two]
    have : k * sin θ * √(k - 1) ^ (j + 2) *
        ((2 * √(k - 1) * cos θ * treeSeq k (2 * √(k - 1) * cos θ) (j + 1) -
          treeSeq k (2 * √(k - 1) * cos θ) j) / (k - 1)) =
        2 * cos θ * (k * sin θ * √(k - 1) ^ (j + 1) * treeSeq k (2 * √(k - 1) * cos θ) (j + 1))
          - k * sin θ * √(k - 1) ^ j * treeSeq k (2 * √(k - 1) * cos θ) j := by
      rw [show √(k - 1) ^ (j + 2) = √(k - 1) ^ j * (k - 1) by rw [pow_add, hs]]
      field_simp
      ring
    rw [this, h0, h1]
    ring

/-! ### Radial test vectors on balls -/

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A nonnegative test vector bounds the largest eigenvalue of an induced subgraph from below.
If `f ≥ 0` vanishes outside `s`, is positive at some vertex of `s` and satisfies `μ f ≤ A f` at
every vertex of `s`, then `μ` is at most the largest eigenvalue of the graph induced on `s`. -/
private theorem le_largestEigenvalue_induce_of_smul_le_mulVec (s : Set V)
    [DecidablePred (· ∈ s)] [Nonempty s] {f : V → ℝ} {μ : ℝ} (hf : ∀ v, 0 ≤ f v)
    (hfout : ∀ v ∉ s, f v = 0) {c : V} (hc : c ∈ s) (hfc : 0 < f c)
    (hAf : ∀ v ∈ s, μ * f v ≤ (G.adjMatrix ℝ *ᵥ f) v) :
    μ ≤ (G.induce s).largestEigenvalue := by
  let g : s → ℝ := fun x ↦ f x
  have hext : Function.extend Subtype.val g 0 = f := by
    funext v
    by_cases hv : v ∈ s
    · exact Subtype.val_injective.extend_apply g 0 ⟨v, hv⟩
    · rw [Function.extend_val_apply' hv, Pi.zero_apply, hfout v hv]
  -- On `s`, the adjacency matrix of `G[s]` acts on `g` as that of `G` acts on `f`.
  have hAg (x : s) : ((G.induce s).adjMatrix ℝ *ᵥ g) x = (G.adjMatrix ℝ *ᵥ f) x := by
    rw [← submatrix_adjMatrix_induce, submatrix_mulVec_apply,
      ← mulVec_extend_zero Subtype.val_injective, hext]
  have hgg : 0 < g ⬝ᵥ g :=
    (mul_pos hfc hfc).trans_le <|
      single_le_sum (f := fun x ↦ g x * g x) (fun x _ ↦ mul_self_nonneg _) (mem_univ ⟨c, hc⟩)
  have hlow : μ * (g ⬝ᵥ g) ≤ g ⬝ᵥ ((G.induce s).adjMatrix ℝ *ᵥ g) := by
    simp only [dotProduct, mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    rw [hAg]
    calc μ * (g x * g x) = g x * (μ * f x) := by ring
      _ ≤ g x * (G.adjMatrix ℝ *ᵥ f) x := mul_le_mul_of_nonneg_left (hAf x x.property) (hf x)
  exact le_of_mul_le_mul_right (hlow.trans ((G.induce s).dotProduct_mulVec_adjMatrix_le g)) hgg

/-- A radial test vector bounds the largest eigenvalue of a ball from below. Let `τ` be an
antitone sequence with `0 < τ 0`, vanishing from index `r` on, such that `μ τ 0 ≤ k τ 1` and
`μ τ (j + 1) ≤ τ j + (k - 1) τ (j + 2)`. If every vertex of the open ball of radius `r` around `c`
has degree at least `k`, then `μ` is at most the largest eigenvalue of the graph induced on this
ball. -/
private theorem le_largestEigenvalue_induce_ball_of_radial (c : V) {r k : ℕ}
    [DecidablePred (· ∈ G.ball c r)] [Nonempty (G.ball c r)]
    (hdeg : ∀ v ∈ G.ball c r, k ≤ G.degree v) {μ : ℝ} {τ : ℕ → ℝ}
    (hτ0 : 0 < τ 0) (hanti : Antitone τ) (hτr : ∀ j, r ≤ j → τ j = 0)
    (h0 : μ * τ 0 ≤ k * τ 1) (hrec : ∀ j, μ * τ (j + 1) ≤ τ j + (k - 1) * τ (j + 2)) :
    μ ≤ (G.induce (G.ball c r)).largestEigenvalue := by
  have hτ (j : ℕ) : 0 ≤ τ j := (hτr _ (le_max_right j r)).ge.trans (hanti (le_max_left j r))
  let f : V → ℝ := fun v ↦ if G.Reachable c v then τ (G.dist c v) else 0
  have hf (v : V) : 0 ≤ f v := ite_nonneg (hτ _) le_rfl
  have hfout (v : V) (hv : v ∉ G.ball c r) : f v = 0 := by
    simp only [f]
    split_ifs with hcv
    · refine hτr _ ?_
      rw [mem_ball, not_lt, edist_comm, ← hcv.coe_dist_eq_edist] at hv
      exact_mod_cast hv
    · rfl
  -- Neighbours of a vertex at distance `d` carry values at least `τ (d + 1)`.
  have hnbr (v w : V) (hcv : G.Reachable c v) (hvw : G.Adj v w) :
      τ (G.dist c v + 1) ≤ f w := by
    have hcw : G.Reachable c w := hcv.trans hvw.reachable
    simp only [f, hcw, ↓reduceIte]
    exact hanti (by simpa [dist_eq_one_iff_adj.mpr hvw] using hcv.dist_triangle_left w)
  -- The test vector satisfies `μ f ≤ A f` on the ball.
  have hAf (v : V) (hv : v ∈ G.ball c r) : μ * f v ≤ (G.adjMatrix ℝ *ᵥ f) v := by
    have hcv : G.Reachable c v := (edist_ne_top_iff_reachable.mp (mem_ball.mp hv).ne_top).symm
    rw [adjMatrix_mulVec_apply]
    have hdegv : (k : ℝ) ≤ G.degree v := by exact_mod_cast hdeg v hv
    rw [show f v = τ (G.dist c v) by simp only [f, hcv, ↓reduceIte]]
    cases hd : G.dist c v with
    | zero =>
      have hsum : (G.degree v : ℝ) * τ 1 ≤ ∑ w ∈ G.neighborFinset v, f w := by
        rw [← card_neighborFinset_eq_degree, ← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun w hw ↦ by
          simpa [hd] using hnbr v w hcv ((mem_neighborFinset _ _ _).mp hw)
      nlinarith [hτ 1]
    | succ d =>
      obtain ⟨u, huv, hu⟩ := exists_adj_dist_add_one_eq (G := G) (x := c) (v := v) (by omega)
      have hu' : u ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr huv.symm
      have hfu : f u = τ d := by
        simp only [f, hcv.trans huv.symm.reachable, ↓reduceIte]
        congr 1
        omega
      have hrest : ((G.degree v : ℝ) - 1) * τ (d + 2) ≤
          ∑ w ∈ (G.neighborFinset v).erase u, f w := by
        have hcard : (((G.neighborFinset v).erase u).card : ℝ) = G.degree v - 1 := by
          rw [card_erase_of_mem hu', card_neighborFinset_eq_degree,
            Nat.cast_sub (huv.symm.degree_pos_left), Nat.cast_one]
        rw [← hcard, ← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun w hw ↦ by
          simpa [hd] using hnbr v w hcv ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase hw))
      rw [← add_sum_erase _ _ hu', hfu]
      nlinarith [hτ (d + 2), hrec d]
  obtain ⟨⟨v₀, hv₀⟩⟩ := ‹Nonempty (G.ball c r)›
  exact G.le_largestEigenvalue_induce_of_smul_le_mulVec _ hf hfout (mem_ball_self (pos_of_gt hv₀))
    (by simpa [f] using hτ0) hAf

/-- If `μ ≤ k` and the radial sequence of the `k`-regular tree for `μ` is nonpositive at index
`r`, then `μ` is at most the largest eigenvalue of the open ball of radius `r`, provided every
vertex of this ball has degree at least `k ≥ 2`. The test sequence is the radial sequence cut off
at its first nonpositive value. -/
private theorem le_largestEigenvalue_induce_ball_of_treeSeq (c : V) {r k : ℕ}
    [DecidablePred (· ∈ G.ball c r)] [Nonempty (G.ball c r)]
    (hdeg : ∀ v ∈ G.ball c r, k ≤ G.degree v) (hk : 2 ≤ k) {μ : ℝ} (hμk : μ ≤ k)
    (hneg : treeSeq k μ r ≤ 0) : μ ≤ (G.induce (G.ball c r)).largestEigenvalue := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hex : ∃ n, treeSeq k μ n ≤ 0 := ⟨r, hneg⟩
  -- `N` is the first index at which the radial sequence is nonpositive.
  obtain ⟨N, hσN, hlt, hNr⟩ : ∃ N, treeSeq k μ N ≤ 0 ∧ (∀ n < N, 0 < treeSeq k μ n) ∧ N ≤ r :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n hn ↦ lt_of_not_ge (Nat.find_min hex hn),
      Nat.find_min' hex hneg⟩
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, treeSeq_zero] at hσN
    linarith
  let τ : ℕ → ℝ := fun j ↦ if j < N then treeSeq k μ j else 0
  have hτeq (j : ℕ) (hj : j < N) : τ j = treeSeq k μ j := by simp only [τ, hj, ↓reduceIte]
  have hτzero (j : ℕ) (hj : N ≤ j) : τ j = 0 := by
    simp only [τ, show ¬j < N by omega, ↓reduceIte]
  have hτ (j : ℕ) : 0 ≤ τ j := by
    rcases lt_or_ge j N with hj | hj
    · exact (hτeq j hj).symm ▸ (hlt j hj).le
    · exact (hτzero j hj).ge
  have hτge (j : ℕ) (hj : j ≤ N) : treeSeq k μ j ≤ τ j := by
    rcases hj.lt_or_eq with hj | hj
    · exact (hτeq j hj).ge
    · rw [hτzero j hj.ge, hj]
      exact hσN
  refine le_largestEigenvalue_induce_ball_of_radial G c hdeg (τ := τ) ?_ ?_
    (fun j hj ↦ hτzero j (hNr.trans hj)) ?_ ?_
  · rw [hτeq 0 hN0, treeSeq_zero]
    exact one_pos
  · refine antitone_nat_of_succ_le fun j ↦ ?_
    rcases lt_or_ge (j + 1) N with hj | hj
    · rw [hτeq j (by omega), hτeq (j + 1) hj]
      exact treeSeq_succ_le hk1.le hμk fun i hi ↦ (hlt i (by omega)).le
    · exact (hτzero (j + 1) hj).symm ▸ hτ j
  · rw [hτeq 0 hN0, treeSeq_zero, mul_one]
    rcases lt_or_ge 1 N with h1 | h1
    · rw [hτeq 1 h1, treeSeq_one, mul_div_cancel₀ _ (by positivity)]
    · have h := hτge 1 hN0
      rw [hτzero 1 h1, treeSeq_one, div_nonpos_iff] at h
      rw [hτzero 1 h1, mul_zero]
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · linarith
      · exact h
  · intro j
    rcases lt_or_ge (j + 1) N with hj | hj
    · have hrec : (k - 1) * treeSeq k μ (j + 2) = μ * treeSeq k μ (j + 1) - treeSeq k μ j := by
        rw [treeSeq_add_two, mul_div_cancel₀ _ (by linarith)]
      rw [hτeq j (by omega), hτeq (j + 1) hj]
      nlinarith [hτge (j + 2) (by omega)]
    · rw [hτzero (j + 1) hj, mul_zero]
      nlinarith [hτ j, hτ (j + 2)]

/-- **Quenell's bound for balls.** If every vertex of the open ball of radius `r ≥ 2` around `c`
(the closed ball of radius `r - 1`) has degree at least `k ≥ 1`, then the graph induced on this
ball has largest adjacency eigenvalue greater than `2 √(k - 1) cos (π / (r + 1))`. -/
theorem lt_largestEigenvalue_induce_ball (c : V) {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    [DecidablePred (· ∈ G.ball c r)] [Nonempty (G.ball c r)]
    (hdeg : ∀ v ∈ G.ball c r, k ≤ G.degree v) :
    2 * √((k : ℝ) - 1) * cos (π / (r + 1)) < (G.induce (G.ball c r)).largestEigenvalue := by
  have hc : c ∈ G.ball c r := mem_ball_self (by exact_mod_cast (by omega : 0 < r))
  obtain rfl | hk2 := hk.eq_or_lt
  · -- For `k = 1` the bound is `0`, and the ball contains the edge from `c` to a neighbour.
    rw [Nat.cast_one, sub_self, sqrt_zero, mul_zero, zero_mul, largestEigenvalue_pos_iff]
    obtain ⟨w, hcw⟩ := (G.degree_pos_iff_exists_adj c).mp (hdeg c hc)
    have hw : w ∈ G.ball c r := by
      rw [mem_ball, edist_eq_one_iff_adj.mpr hcw.symm]
      exact_mod_cast (by omega : 1 < r)
    intro h
    have hadj : (G.induce (G.ball c r)).Adj ⟨c, hc⟩ ⟨w, hw⟩ := by simpa using hcw
    rw [h] at hadj
    exact hadj
  -- For `k ≥ 2`, compare with the radial sequence of the `k`-regular tree at `θ = π / (r + 1)`.
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk2
  set θ := π / (r + 1) with hθ
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hθ0 : 0 < θ := by positivity
  have hθ2 : θ < π / 2 := div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  have hs : 0 < √((k : ℝ) - 1) := sqrt_pos.mpr (by linarith)
  -- At `μ₀ = 2 √(k - 1) cos θ` the radial sequence is negative at index `r`.
  have hneg : treeSeq k (2 * √((k : ℝ) - 1) * cos θ) r < 0 := by
    have h := mul_treeSeq_eq hk1 θ r
    have hrθ : (r : ℝ) * θ = π - θ := by
      rw [hθ]
      field_simp
      ring
    rw [hrθ, cos_pi_sub, sin_pi_sub] at h
    have hP : 0 < k * sin θ * √((k : ℝ) - 1) ^ r :=
      mul_pos (mul_pos (by linarith) hsin) (pow_pos hs r)
    refine lt_of_not_ge fun hσ ↦ ?_
    nlinarith [mul_nonneg hP.le hσ, mul_pos hsin hcos]
  have hμ₀ : 2 * √((k : ℝ) - 1) * cos θ < k := by
    have hcos1 : cos θ < 1 := by
      rw [← cos_zero]
      exact cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hθ2.le hθ0
    have hsq : √((k : ℝ) - 1) ^ 2 = k - 1 := sq_sqrt (by linarith)
    nlinarith [sq_nonneg (√((k : ℝ) - 1) - 1)]
  -- By continuity, the same holds for some slightly larger `μ`.
  have hev : ∀ᶠ μ in nhdsWithin (2 * √((k : ℝ) - 1) * cos θ)
      (Set.Ioi (2 * √((k : ℝ) - 1) * cos θ)), treeSeq k μ r < 0 ∧ μ < k :=
    nhdsWithin_le_nhds ((((continuous_treeSeq k r).tendsto _).eventually (gt_mem_nhds hneg)).and
      (gt_mem_nhds hμ₀))
  obtain ⟨μ, ⟨hμr, hμk⟩, hμ⟩ := (hev.and self_mem_nhdsWithin).exists
  exact hμ.trans_le (le_largestEigenvalue_induce_ball_of_treeSeq G c hdeg hk2 hμk.le hμr.le)

/-- **Quenell's bound.** If every vertex has degree at least `k`, `G` has diameter `D` and
`1 ≤ i` with `4 i ≤ D`, then the adjacency eigenvalue of index `i` (the `(i + 1)`-st largest one)
exceeds `2 √(k - 1) cos (π / (⌊D / (2 i)⌋ + 1))`. -/
theorem lt_adjEigenvalues_of_le_diam {k : ℕ} (hdeg : ∀ v, k ≤ G.degree v)
    (i : Fin (Fintype.card V)) (hi : 1 ≤ (i : ℕ)) (hD : 4 * (i : ℕ) ≤ G.diam) :
    2 * √((k : ℝ) - 1) * cos (π / ((G.diam / (2 * (i : ℕ)) : ℕ) + 1)) <
      G.adjEigenvalues i := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp i.pos
  have : Nontrivial V := nontrivial_of_diam_ne_zero (G := G) (by omega)
  set r := G.diam / (2 * (i : ℕ))
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hpack : 2 * r * i ≤ G.diam :=
    calc 2 * r * i = r * (2 * i) := by ring
      _ ≤ G.diam := Nat.div_mul_le_self _ _
  -- Centres of `i + 1` separated balls of radius `r` along a diametral path.
  obtain ⟨c, hdisj, hsep⟩ := G.exists_separated_balls_of_mul_le_diam hpack
  have hne (j : Fin (i + 1)) : Nonempty (G.ball (c j) r) :=
    ⟨⟨c j, mem_ball_self (by exact_mod_cast (by omega : 0 < r))⟩⟩
  obtain ⟨j, hj⟩ := G.exists_largestEigenvalue_induce_le_adjEigenvalues_of_separated_sets
    (fun j ↦ G.ball (c j) r) hdisj hsep i (by simp)
  refine lt_of_lt_of_le ?_ hj
  -- A connected graph with two vertices has no isolated vertex, so `max k 1` is a degree bound.
  have hpos := (connected_of_diam_ne_zero (G := G) (by omega)).preconnected.degree_pos_of_nontrivial
  have hlt := G.lt_largestEigenvalue_induce_ball (c j) hr2 (le_max_right k 1)
    fun v _ ↦ max_le (hdeg v) (hpos v)
  have hsqrt : √((k : ℝ) - 1) = √(((max k 1 : ℕ) : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [sqrt_eq_zero'.mpr (by norm_num)]
      simp
    · rw [max_eq_left hk]
  rwa [hsqrt]

end SimpleGraph
