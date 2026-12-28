/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.SeparatedSets
public import TauCeti.Combinatorics.SimpleGraph.MooreBound
import TauCeti.Analysis.Real.Sqrt.NatCastSubOne
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Alon–Boppana bound

The second largest adjacency eigenvalue of a large finite `d`-regular graph is at least
`2 √(d - 1) - ε` for any fixed `ε > 0`. This limits how large a spectral gap a family of
regular graphs of fixed degree can have.

We use the Moore bound to find two separated balls, even in disconnected graphs, and
`SimpleGraph.exists_largestEigenvalue_induce_le_adjEigenvalues_of_separated_sets` to compare
their largest eigenvalues with the second eigenvalue of the graph. On each ball we test the
Rayleigh quotient with the vector taking value `q⁻ʲ` at distance `j` from the centre.
Across an edge its entries are equal or differ by a factor of `q`, giving a lower bound
`2q/(1 + q²)` times the degree weighted by the squared entries. Only the outer sphere can
lose degree, and its squared mass tends to zero for `q > √(d - 1)`. This gives
`SimpleGraph.IsRegularOfDegree.le_secondAdjEigenvalue_of_mooreBound_lt_card`.
Letting `q` approach `√(d - 1)` from above then gives `SimpleGraph.alon_boppana`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, Proposition 4.1.1
  (Alon–Boppana).
* G. T. Quenell, *Eigenvalue comparisons in graph theory*, Pacific J. Math. 176 (1996),
  Theorem 6.1 (separated balls).
-/

public section

namespace SimpleGraph

open Finset Matrix TauCeti Filter Topology

variable {V : Type*} {G : SimpleGraph V}

-- On an edge joining consecutive levels the inequality is an equality.
private theorem radial_edge_le (q : ℝ) (c : V) {v w : V} (h : G.Adj v w) :
    2 * q / (1 + q ^ 2) * (((q⁻¹) ^ G.dist c v) ^ 2 + ((q⁻¹) ^ G.dist c w) ^ 2) ≤
      2 * ((q⁻¹) ^ G.dist c v * (q⁻¹) ^ G.dist c w) := by
  by_cases hq : q = 0
  · simp only [hq, mul_zero, zero_div, zero_mul, _root_.inv_zero]
    positivity
  have hdist := h.diff_dist_adj (u := c)
  have : G.dist c v = G.dist c w ∨ G.dist c v = G.dist c w + 1 ∨
      G.dist c w = G.dist c v + 1 := by omega
  rcases this with he | hstep
  · rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((q - 1) * (q⁻¹) ^ G.dist c w)]
  · apply le_of_eq
    rcases hstep with he | he <;> rw [he, pow_succ q⁻¹, ← div_eq_mul_inv]
    all_goals field_simp
    ring

variable [Fintype V] [DecidableEq V]

private theorem radial_rayleigh_le (G : SimpleGraph V) [DecidableRel G.Adj] (c : V)
    (s : Set V) [DecidablePred (· ∈ s)] [Nonempty s] (q : ℝ) :
    let f := fun v : s ↦ (q⁻¹) ^ G.dist c v
    2 * q / (1 + q ^ 2) * (∑ v, ((G.induce s).degree v : ℝ) * f v ^ 2) ≤
      (G.induce s).largestEigenvalue * (∑ v, f v ^ 2) := by
  intro f
  let H := G.induce s
  let a := 2 * q / (1 + q ^ 2)
  have hsum : (∑ v, ∑ w ∈ H.neighborFinset v, a * (f v ^ 2 + f w ^ 2)) ≤
      ∑ v, ∑ w ∈ H.neighborFinset v, 2 * (f v * f w) := by
    refine sum_le_sum fun v _ ↦ sum_le_sum fun w hw ↦ ?_
    exact radial_edge_le q c (induce_adj.mp ((H.mem_neighborFinset v w).mp hw))
  have hleft : (∑ v, ∑ w ∈ H.neighborFinset v, a * (f v ^ 2 + f w ^ 2)) =
      2 * (a * ∑ v, (H.degree v : ℝ) * f v ^ 2) := by
    simp only [← mul_sum, sum_add_distrib, sum_const, card_neighborFinset_eq_degree,
      H.sum_sum_neighborFinset, nsmul_eq_mul, two_mul, mul_add]
  have hright : (∑ v, ∑ w ∈ H.neighborFinset v, 2 * (f v * f w)) =
      2 * (f ⬝ᵥ (H.adjMatrix ℝ *ᵥ f)) := by
    simp only [dotProduct, adjMatrix_mulVec_apply, ← mul_sum]
  rw [hleft, hright] at hsum
  refine (le_of_mul_le_mul_left hsum (by norm_num)).trans ?_
  simpa only [dotProduct, sq] using H.dotProduct_mulVec_adjMatrix_le f

variable [DecidableRel G.Adj] {d : ℕ}

-- The outer sphere of the closed ball of radius r + 1 carries at most this much squared mass.
omit [DecidableEq V] in
private theorem radial_boundary_le (hd : ∀ v, G.degree v ≤ d) (c : V) (r : ℕ)
    (s : Set V) [DecidablePred (· ∈ s)] (q : ℝ) :
    (∑ v : s, if G.dist c v = r + 1 then ((q⁻¹) ^ G.dist c v) ^ 2 else 0) ≤
      d / q ^ 2 * ((↑(d - 1) : ℝ) / q ^ 2) ^ r := by
  classical
  let t := {v : s | G.dist c v = r + 1}.toFinset
  have hcard : #t ≤ d * (d - 1) ^ r := by
    have hb := encard_setOf_dist_eq_add_one_le (G := G) (k := d)
      (fun v ↦ by simpa using hd v) c r
    rw [Set.encard_eq_coe_toFinset_card] at hb
    refine le_trans ?_ (Nat.cast_le.mp hb)
    exact card_le_card_of_injOn Subtype.val (fun v hv ↦ by simpa [t] using hv)
      Subtype.val_injective.injOn
  rw [← sum_filter]
  calc
    _ = (#t : ℝ) * ((q⁻¹) ^ (r + 1)) ^ 2 := by
      simp only [t, Set.toFinset_ofPred, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun v hv ↦ by rw [(mem_filter.mp hv).2]
    _ ≤ (↑(d * (d - 1) ^ r) : ℝ) * ((q⁻¹) ^ (r + 1)) ^ 2 := by gcongr
    _ = _ := by
      simp only [Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv, mul_pow, ← inv_pow]
      ring

-- All neighbours of an interior vertex are still in the ball. Bound the lost degree on
-- the outer sphere by d, and use the fact that the centre alone contributes 1 to the mass.
omit [DecidableEq V] in
private theorem radial_degree_le (hd : G.IsRegularOfDegree d) (c : V) (r : ℕ)
    [DecidablePred (· ∈ G.ball c (↑(r + 1) + 1))] (q : ℝ) :
    let s := G.ball c (↑(r + 1) + 1)
    let f := fun v : s ↦ (q⁻¹) ^ G.dist c v
    (d : ℝ) * (1 - d / q ^ 2 * ((↑(d - 1) : ℝ) / q ^ 2) ^ r) * (∑ v, f v ^ 2) ≤
      ∑ v, ((G.induce s).degree v : ℝ) * f v ^ 2 := by
  intro s f
  have hmass : 1 ≤ ∑ v, f v ^ 2 := by
    let v : s := ⟨c, mem_ball_self (by positivity)⟩
    simpa [f, v] using single_le_sum (f := fun w ↦ f w ^ 2) (fun _ _ ↦ sq_nonneg _)
      (mem_univ v)
  have hb := (radial_boundary_le (fun v ↦ (hd.degree_eq v).le) c r s q).trans
    (le_mul_of_one_le_right (by positivity) hmass)
  rw [mul_assoc, sub_mul, one_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) (by positivity)) ?_
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun v _ ↦ ?_
  by_cases hv : G.dist c v = r + 1
  · rw [ite_eq_left hv]
    simp only [f, sub_self, mul_zero]
    positivity
  have hsub : G.neighborSet v ⊆ s := by
    have hvc := mem_ball.mp v.property
    rw [edist_comm, ENat.lt_add_one_iff (ENat.natCast_ne_top _)] at hvc
    have hlt : G.edist c v < ↑(r + 1) := hvc.lt_of_ne fun he ↦
      hv (by simp [dist, he])
    intro w hw
    rw [mem_ball, edist_comm]
    refine (G.edist_triangle (v := v.val)).trans_lt ?_
    rw [edist_eq_one_iff_adj.mpr ((G.mem_neighborSet _ _).mp hw)]
    exact (ENat.add_lt_add_iff_right ENat.one_ne_top).mpr hlt
  rw [ite_eq_right hv, sub_zero, degree_induce_of_neighborSet_subset hsub, hd.degree_eq]

/-- A finite Alon–Boppana estimate. Once the order exceeds the Moore bound for diameter
`2r + 3`, the second largest adjacency eigenvalue is bounded below by `2qd/(1 + q²)` times
a correction factor for the outer sphere of radius `r + 1`. The correction tends to one
as `r` grows for any fixed `q > √(d - 1)`. -/
theorem IsRegularOfDegree.le_secondAdjEigenvalue_of_mooreBound_lt_card
    (hd : G.IsRegularOfDegree d) {r : ℕ} (hn : mooreBound d (2 * r + 3) < Fintype.card V)
    {q : ℝ} (hq : 0 ≤ q) :
    2 * q / (1 + q ^ 2) * (d * (1 - d / q ^ 2 * ((↑(d - 1) : ℝ) / q ^ 2) ^ r)) ≤
      G.secondAdjEigenvalue := by
  classical
  have htwo : 2 ≤ Fintype.card V := by rw [mooreBound_def] at hn; omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨y, hy⟩ := G.exists_edist_eq_eccent_of_finite x
  have hxy : (↑(r + 1) + 1 : ℕ∞) + (↑(r + 1) + 1) ≤ G.edist x y := by
    have hlt : ↑(2 * r + 3) < G.eccent x := lt_of_not_ge fun he ↦
      hn.not_ge (card_le_mooreBound_of_eccent_le (fun v ↦ (hd.degree_eq v).le) he)
    rw [hy]
    rw [← ENat.add_one_le_iff (ENat.natCast_ne_top _)] at hlt
    exact le_trans (by push_cast; exact le_of_eq (by ring)) hlt
  let c : Bool → V := fun i ↦ if i then x else y
  let s := fun i ↦ G.ball (c i) (↑(r + 1) + 1)
  have hsep (i j : Bool) (h : i ≠ j) :
      (↑(r + 1) + 1 : ℕ∞) + (↑(r + 1) + 1) ≤ G.edist (c i) (c j) := by
    cases i <;> cases j
    · exact (h rfl).elim
    · exact (edist_comm (G := G) (u := x) (v := y)) ▸ hxy
    · exact hxy
    · exact (h rfl).elim
  have (i : Bool) : Nonempty (s i) := ⟨c i, mem_ball_self (by positivity)⟩
  rw [G.secondAdjEigenvalue_eq htwo]
  obtain ⟨i, hi⟩ := G.exists_largestEigenvalue_induce_le_adjEigenvalues_of_separated_sets s
    (fun _ _ h ↦ disjoint_ball_of_add_le_edist_add_one (le_add_right (hsep _ _ h)))
    (fun _ _ h _ hv _ hw ↦ not_adj_of_add_le_edist_of_mem_ball (hsep _ _ h) hv hw)
    ⟨1, htwo⟩ (by simp)
  refine le_trans ?_ hi
  let f := fun v : s i ↦ (q⁻¹) ^ G.dist (c i) v
  let v : s i := ⟨c i, mem_ball_self (by positivity)⟩
  have hpos : 0 < ∑ w, f w ^ 2 := sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨v, mem_univ _, by simp [f, v]⟩
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (radial_degree_le hd (c i) r q) (by positivity)).trans
    (G.radial_rayleigh_le (c i) (s i) q)

/-- **Alon–Boppana bound.** For each fixed degree `d` and every `ε > 0`, every sufficiently
large `d`-regular graph has second largest adjacency eigenvalue at least `2 √(d - 1) - ε`.
The index is zero-based and eigenvalues are counted with multiplicity. -/
theorem alon_boppana (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree d → ∀ i : Fin (Fintype.card (Fin n)), (i : ℕ) = 1 →
        2 * Real.sqrt ((d : ℝ) - 1) - ε ≤ G.adjEigenvalues i := by
  let a := Real.sqrt ((d : ℝ) - 1)
  let φ := fun q : ℝ ↦ 2 * q / (1 + q ^ 2) * d
  have ha : a ^ 2 = (↑(d - 1) : ℝ) := Real.sq_sqrt_natCast_sub_one d
  have heq : φ a = 2 * a := by
    unfold φ
    rw [ha]
    cases d with
    | zero => simp [a, Real.sqrt_eq_zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
    | succ d =>
      rw [Nat.add_sub_cancel, Nat.cast_succ, add_comm 1, div_mul_cancel₀ _ (by positivity)]
  -- First choose q just above the critical value, then make the boundary error small.
  have hlim : Tendsto φ (𝓝[>] a) (𝓝 (φ a)) := by
    apply Continuous.continuousWithinAt
    unfold φ
    fun_prop (disch := intro x; positivity)
  have hlt : 2 * a - ε < φ a := by rw [heq]; exact sub_lt_self _ hε
  obtain ⟨q, hq, haq⟩ := ((hlim.eventually_const_lt hlt).and self_mem_nhdsWithin).exists
  have hqpos : 0 < q := (Real.sqrt_nonneg _).trans_lt haq
  have hratio : (↑(d - 1) : ℝ) / q ^ 2 < 1 := by
    rw [div_lt_one (by positivity), ← ha]
    exact pow_lt_pow_left₀ haq (Real.sqrt_nonneg _) (by norm_num)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio
  have ht := (tendsto_const_nhds (x := 1) |>.sub (hpow.const_mul (d / q ^ 2))).const_mul (φ q)
  rw [mul_zero, sub_zero, mul_one] at ht
  obtain ⟨r, hr⟩ := (ht.eventually_const_lt hq).exists
  refine ⟨mooreBound d (2 * r + 3) + 1, ?_⟩
  intro n hn G _ hd i hi
  have hn' : mooreBound d (2 * r + 3) < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact hn
  have htwo : 2 ≤ Fintype.card (Fin n) := by omega
  rw [Fin.ext (b := ⟨1, htwo⟩) hi, ← G.secondAdjEigenvalue_eq htwo]
  refine le_trans (le_of_lt hr) ?_
  unfold φ
  rw [mul_assoc]
  exact hd.le_secondAdjEigenvalue_of_mooreBound_lt_card hn' hqpos.le

end SimpleGraph
