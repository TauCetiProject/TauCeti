/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Quasirandom.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Algebra.BigOperators.Finset.WeightedCauchySchwarz
import TauCeti.Combinatorics.SimpleGraph.Codegree
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# The 4-cycle, codegrees and discrepancy

For a finite graph `G` on `n` vertices and a density `p ∈ [0, 1]`, this file proves two of the
implications between the quasirandom properties of Chung, Graham and Wilson, with explicit
tolerances, at every density and with no regularity assumption. Both use the standing edge-density
hypothesis `p - δ ≤ t(K₂, G)`, where `t(K₂, G) = homDensityFin ⊤ G = 2|E| / n²`.

## Main results

* `SimpleGraph.isCodeg_of_cycleGraph_four` (C4 implies CODEG): if `p - δ ≤ t(K₂, G)` and the
  `4`-cycle homomorphism density satisfies `t(C₄, G) ≤ p⁴ + δ`, then `G` satisfies CODEG with
  tolerance `√(5δ)`.
* `SimpleGraph.isDisc_of_isCodeg` (CODEG implies DISC): if `p - δ ≤ t(K₂, G)` and `G` satisfies
  CODEG with tolerance `δ`, then `G` satisfies DISC with tolerance `√(δ + 2√(3δ))`.

The proofs follow Zhao: the codegree sums `∑ codeg(u, v) = ∑ (deg x)²` and
`∑ codeg(u, v)² = hom(C₄, G)` turn the hypotheses into a bound on the sum of the squared codegree
deviations, then Cauchy–Schwarz bounds the sum of the absolute deviations; for DISC the same
argument is applied to the degrees and to the numbers of neighbours in a vertex set `Y`. On the
empty vertex type both conclusions hold for every tolerance, since both sides vanish; on a
nonempty vertex type the hypotheses of either implication force `δ ≥ 0`, so the junk value `0` of
`Real.sqrt` at a negative number never enters.

## References

* F. R. K. Chung, R. L. Graham and R. M. Wilson, *Quasi-random graphs*, Combinatorica **9**
  (1989), 345–362.
* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Theorem 3.1.1 and its proof, pp. 96–97.
-/

public section

open Finset TauCeti.DenseGraphLimits
open scoped unitInterval

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : I} {δ : ℝ}

/-- The arithmetic core of C4 implies CODEG: for `p ∈ [0, 1]`, `p - δ ≤ t` and `δ ≥ 0`,
`2 p⁴ + δ - 2 p² t² ≤ 5 δ`, while for `δ < 0` the left side is negative. -/
private theorem codeg_bound_aux {p t δ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (h₂ : p - δ ≤ t) :
    (0 ≤ δ → 2 * p ^ 4 + δ - 2 * p ^ 2 * t ^ 2 ≤ 5 * δ) ∧
      (δ < 0 → 2 * p ^ 4 + δ - 2 * p ^ 2 * t ^ 2 < 0) := by
  have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ hp₀ hp₁
  have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
  refine ⟨fun hδ ↦ ?_, fun hδ ↦ ?_⟩
  · rcases le_or_gt p δ with hpδ | hpδ
    · nlinarith [mul_nonneg hp2 (sq_nonneg t), mul_le_mul_of_nonneg_left hpδ (pow_nonneg hp₀ 3)]
    · have ht2 : (p - δ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) h₂ 2
      nlinarith [mul_le_mul_of_nonneg_left ht2 hp2, mul_nonneg hp2 (sq_nonneg δ),
        mul_le_mul_of_nonneg_right hp3 hδ]
  · have ht2 : (p - δ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) h₂ 2
    nlinarith [mul_le_mul_of_nonneg_left ht2 hp2, mul_nonneg hp2 (sq_nonneg δ),
      mul_nonneg hp2 (mul_nonneg hp₀ (neg_nonneg.2 hδ.le))]

/-- The sum of the squared codegree deviations `∑ (codeg(u, v) - p² n)²` in terms of the
`4`-cycle density, the squared degrees and `p`. -/
private theorem sum_sum_sq_codeg_sub_eq :
    ∑ u, ∑ v, ((#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) - (p : ℝ) ^ 2 * Fintype.card V)
      ^ 2 = homDensityFin (cycleGraph 4) G * (Fintype.card V : ℝ) ^ 4 -
        2 * (p : ℝ) ^ 2 * Fintype.card V * ∑ x, (G.degree x : ℝ) ^ 2 +
          (p : ℝ) ^ 4 * (Fintype.card V : ℝ) ^ 4 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have h4 : ∑ u, ∑ v, (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 =
      homDensityFin (cycleGraph 4) G * (Fintype.card V : ℝ) ^ 4 := by
    rw [homDensityFin_def, Fintype.card_fin, div_mul_cancel₀ _ (by positivity),
      card_hom_cycleGraph_four_eq_sum_sum_sq_card_inter_neighborFinset]
    push_cast
    rfl
  have h2 : ∑ u, ∑ v, (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) =
      ∑ x, (G.degree x : ℝ) ^ 2 := by
    exact_mod_cast G.sum_sum_card_inter_neighborFinset
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← sum_mul, ← mul_sum, h4]
  rw [← h2]
  ring

/-- Under the hypotheses of C4 implies CODEG, the sum of the squared codegree deviations is at
most `5 δ n⁴`. -/
private theorem sum_sum_sq_codeg_sub_le
    (h₂ : (p : ℝ) - δ ≤ homDensityFin (⊤ : SimpleGraph (Fin 2)) G)
    (h₄ : homDensityFin (cycleGraph 4) G ≤ (p : ℝ) ^ 4 + δ) :
    ∑ u, ∑ v, ((#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) - (p : ℝ) ^ 2 * Fintype.card V)
      ^ 2 ≤ 5 * δ * (Fintype.card V : ℝ) ^ 4 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hE := sum_sum_sq_codeg_sub_eq (G := G) (p := p)
  set n : ℝ := (Fintype.card V : ℝ)
  set t := homDensityFin (⊤ : SimpleGraph (Fin 2)) G with ht_def
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hdeg : ∑ x, (G.degree x : ℝ) = t * n ^ 2 := by
    rw [ht_def, homDensityFin_top_fin_two, div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hcs : (t * n ^ 2) ^ 2 ≤ n * ∑ x, (G.degree x : ℝ) ^ 2 := by
    simpa [hdeg] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x ↦ (G.degree x : ℝ))
  have hS : t ^ 2 * n ^ 3 ≤ ∑ x, (G.degree x : ℝ) ^ 2 :=
    le_of_mul_le_mul_left (by nlinarith) hn
  have hp : 0 ≤ 2 * (p : ℝ) ^ 2 * n := by positivity
  have hQ := hE.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hS hp,
      mul_le_mul_of_nonneg_right h₄ (pow_nonneg hn.le 4)] :
      _ ≤ n ^ 4 * (2 * (p : ℝ) ^ 4 + δ - 2 * (p : ℝ) ^ 2 * t ^ 2))
  obtain ⟨hpos, hneg⟩ := codeg_bound_aux (unitInterval.nonneg p) (unitInterval.le_one p) h₂
  rcases le_or_gt 0 δ with hδ | hδ
  · exact hQ.trans (by nlinarith [hpos hδ, pow_pos hn 4])
  · exact absurd (hQ.trans_lt (mul_neg_of_pos_of_neg (pow_pos hn 4) (hneg hδ)))
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).not_gt

/-- **C4 implies CODEG.** If the edge density satisfies `p - δ ≤ t(K₂, G)` and the `4`-cycle
homomorphism density satisfies `t(C₄, G) ≤ p⁴ + δ`, then `G` satisfies CODEG with tolerance
`√(5δ)`: `∑ u, ∑ v, |codeg(u, v) - p² n| ≤ √(5δ) n³`. For `δ < 0` the hypotheses force the vertex
type to be empty. -/
theorem isCodeg_of_cycleGraph_four (G : SimpleGraph V) [DecidableRel G.Adj] {p : I} {δ : ℝ}
    (h₂ : (p : ℝ) - δ ≤ homDensityFin (⊤ : SimpleGraph (Fin 2)) G)
    (h₄ : homDensityFin (cycleGraph 4) G ≤ (p : ℝ) ^ 4 + δ) :
    G.IsCodeg p (√(5 * δ)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [isCodeg_iff]
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hQ := sum_sum_sq_codeg_sub_le h₂ h₄
  have h := sum_sum_abs_le_sqrt univ univ
    (fun u v ↦ (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) - (p : ℝ) ^ 2 * Fintype.card V)
    (ε := 5 * δ * (Fintype.card V : ℝ) ^ 3) (by
      rw [card_univ, div_le_iff₀ hn]
      linarith)
  rw [card_univ, show (Fintype.card V : ℝ) * (5 * δ * Fintype.card V ^ 3) =
    5 * δ * ((Fintype.card V : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_mul' _ (by positivity),
    Real.sqrt_sq (by positivity)] at h
  rw [isCodeg_iff]
  linarith

/-- Under CODEG with tolerance `δ`, the codegrees over the ordered pairs of a vertex set `s` sum to
at most `|s|² p² n + δ n³`. -/
private theorem IsCodeg.sum_sum_le (h : G.IsCodeg p δ) (s : Finset V) :
    ∑ u ∈ s, ∑ v ∈ s, (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤
      #s ^ 2 * ((p : ℝ) ^ 2 * Fintype.card V) + δ * (Fintype.card V : ℝ) ^ 3 := by
  set a := (p : ℝ) ^ 2 * Fintype.card V
  set f := fun u v ↦ |(#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) - a|
  have hle (u v : V) : (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤ a + f u v := by
    linarith [le_abs_self ((#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) - a)]
  calc _ ≤ ∑ u ∈ s, ∑ v ∈ s, (a + f u v) := sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ hle u v
    _ = #s ^ 2 * a + ∑ u ∈ s, ∑ v ∈ s, f u v := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
        ring
    _ ≤ #s ^ 2 * a + ∑ u, ∑ v, f u v := by
        gcongr
        refine (sum_le_sum fun u _ ↦ sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans ?_
        exact sum_le_univ_sum_of_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
    _ ≤ _ := by
        gcongr
        exact (isCodeg_iff).1 h

/-- Under CODEG with tolerance `δ` and the edge-density hypothesis `p - δ ≤ t(K₂, G)`, the degrees
deviate from `p n` by at most `√(3δ) n²` in total. -/
private theorem IsCodeg.sum_abs_degree_sub_le
    (h₂ : (p : ℝ) - δ ≤ homDensityFin (⊤ : SimpleGraph (Fin 2)) G) (h : G.IsCodeg p δ) :
    ∑ u, |(G.degree u : ℝ) - p * Fintype.card V| ≤ √(3 * δ) * (Fintype.card V : ℝ) ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hS : ∑ x, (G.degree x : ℝ) ^ 2 ≤
      (Fintype.card V : ℝ) ^ 2 * ((p : ℝ) ^ 2 * Fintype.card V) +
        δ * (Fintype.card V : ℝ) ^ 3 := by
    have hcast : ∑ u, ∑ v, (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) =
        ∑ x, (G.degree x : ℝ) ^ 2 := by
      exact_mod_cast G.sum_sum_card_inter_neighborFinset
    simpa [hcast] using h.sum_sum_le univ
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hδ : 0 ≤ δ := h.nonneg
  have hdeg : ∑ x, (G.degree x : ℝ) = homDensityFin (⊤ : SimpleGraph (Fin 2)) G * n ^ 2 := by
    rw [homDensityFin_top_fin_two, div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsq : ∑ u, ((G.degree u : ℝ) - p * n) ^ 2 ≤ 3 * δ * n ^ 3 := by
    have hp0 : 0 ≤ 2 * (p : ℝ) * n ^ 3 :=
      mul_nonneg (mul_nonneg zero_le_two (unitInterval.nonneg p)) (pow_nonneg hn.le 3)
    have hn3 : 0 ≤ 2 * δ * n ^ 3 := by positivity
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← sum_mul, ← mul_sum, hdeg]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hp0,
      mul_le_mul_of_nonneg_left (unitInterval.le_one p) hn3]
  have := sum_abs_le_sqrt univ (fun u ↦ (G.degree u : ℝ) - p * n) (ε := 3 * δ * n ^ 2) (by
    rw [card_univ, div_le_iff₀ hn]
    linarith)
  rw [card_univ, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq hn.le] at this
  linarith

omit [DecidableEq V] in
/-- The DISC deviation of `(X, Y)` is controlled by the deviations of the numbers of neighbours in
`Y`: `(e(X, Y) - p |X| |Y|)² ≤ n ∑ x, (|N(x) ∩ Y| - p |Y|)²`. -/
private theorem sq_card_interedges_sub_le (G : SimpleGraph V) [DecidableRel G.Adj] (p : I)
    (X Y : Finset V) :
    ((#(G.interedges X Y) : ℝ) - p * #X * #Y) ^ 2 ≤
      Fintype.card V * ∑ x, ((#{y ∈ Y | G.Adj x y} : ℝ) - p * #Y) ^ 2 := by
  have he : (#(G.interedges X Y) : ℝ) - p * #X * #Y =
      ∑ x ∈ X, ((#{y ∈ Y | G.Adj x y} : ℝ) - p * #Y) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_interedges_eq_sum]
    push_cast
    ring
  rw [he]
  refine (sq_sum_le_card_mul_sum_sq).trans (mul_le_mul (Nat.cast_le.2 (card_le_univ X))
    (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _))

/-- Under CODEG with tolerance `δ` and the edge-density hypothesis, the numbers of neighbours in a
vertex set `Y` deviate from `p |Y|` with sum of squares at most `(δ + 2√(3δ)) n³`. -/
private theorem IsCodeg.sum_sq_card_filter_adj_sub_le
    (h₂ : (p : ℝ) - δ ≤ homDensityFin (⊤ : SimpleGraph (Fin 2)) G) (h : G.IsCodeg p δ)
    (Y : Finset V) :
    ∑ x, ((#{y ∈ Y | G.Adj x y} : ℝ) - p * #Y) ^ 2 ≤
      (δ + 2 * √(3 * δ)) * (Fintype.card V : ℝ) ^ 3 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hsq : ∑ x, (#{y ∈ Y | G.Adj x y} : ℝ) ^ 2 ≤
      #Y ^ 2 * ((p : ℝ) ^ 2 * Fintype.card V) + δ * (Fintype.card V : ℝ) ^ 3 := by
    have hcast : ∑ x, (#{y ∈ Y | G.Adj x y} : ℝ) ^ 2 =
        ∑ u ∈ Y, ∑ v ∈ Y, (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) := by
      exact_mod_cast G.sum_sq_card_filter_adj_eq_sum_sum_card_inter_neighborFinset Y
    exact hcast ▸ h.sum_sum_le Y
  have hdev := h.sum_abs_degree_sub_le h₂
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hY : (#Y : ℝ) ≤ n := Nat.cast_le.2 (card_le_univ Y)
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hsum : (p : ℝ) * n * #Y - √(3 * δ) * n ^ 2 ≤ ∑ x, (#{y ∈ Y | G.Adj x y} : ℝ) := by
    have hle : ∑ y ∈ Y, |(G.degree y : ℝ) - p * n| ≤ ∑ y, |(G.degree y : ℝ) - p * n| :=
      sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    have hlow : ∑ y ∈ Y, ((p : ℝ) * n - |(G.degree y : ℝ) - p * n|) ≤ ∑ y ∈ Y, (G.degree y : ℝ) :=
      sum_le_sum fun y _ ↦ by linarith [neg_abs_le ((G.degree y : ℝ) - p * n)]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hlow
    have hcast : ∑ x, (#{y ∈ Y | G.Adj x y} : ℝ) = ∑ y ∈ Y, (G.degree y : ℝ) := by
      exact_mod_cast G.sum_card_filter_adj_eq_sum_degree Y
    rw [hcast]
    linarith
  have hpY : (p : ℝ) * #Y ≤ n :=
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (unitInterval.le_one p)).trans hY
  have hpY0 : 0 ≤ 2 * ((p : ℝ) * #Y) := by positivity
  have hr : 0 ≤ 2 * √(3 * δ) * n ^ 2 := by positivity
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← sum_mul, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hsum hpY0, mul_le_mul_of_nonneg_right hpY hr]

/-- **CODEG implies DISC.** If the edge density satisfies `p - δ ≤ t(K₂, G)` and `G` satisfies
CODEG with tolerance `δ`, then `G` satisfies DISC with tolerance `√(δ + 2√(3δ))`: for all finsets
`X`, `Y`, `|e(X, Y) - p |X| |Y|| ≤ √(δ + 2√(3δ)) n²`. -/
theorem isDisc_of_isCodeg (G : SimpleGraph V) [DecidableRel G.Adj] {p : I} {δ : ℝ}
    (h₂ : (p : ℝ) - δ ≤ homDensityFin (⊤ : SimpleGraph (Fin 2)) G) (h : G.IsCodeg p δ) :
    G.IsDisc p (√(δ + 2 * √(3 * δ))) := by
  rw [isDisc_iff]
  rcases isEmpty_or_nonempty V with hV | hV
  · intro X Y
    simp [eq_empty_of_isEmpty X, eq_empty_of_isEmpty Y]
  intro X Y
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2), ← Real.sqrt_mul'
    _ (by positivity), show (δ + 2 * √(3 * δ)) * ((Fintype.card V : ℝ) ^ 2) ^ 2 =
      Fintype.card V * ((δ + 2 * √(3 * δ)) * Fintype.card V ^ 3) by ring]
  refine Real.abs_le_sqrt ((sq_card_interedges_sub_le G p X Y).trans ?_)
  exact mul_le_mul_of_nonneg_left (h.sum_sq_card_filter_adj_sub_le h₂ Y) hn

end SimpleGraph
