/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.MetastableSet
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TwoWell
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.ElectricalNetwork.EquilibriumHittingTime
import TauCeti.Examples.Combinatorics.ElectricalNetwork.EscapeProbability

/-!
# Metastable points of the two-well network

On the network of `TauCeti.Examples.Combinatorics.ElectricalNetwork.TwoWell` the wells `{0, 4}` are
a set of metastable points with `b = 20/21`, `a = 462` and `ε = 1/440`:

* from `1`, `2` and `3` the walk enters `{0, 4}` before it returns with probability `40/41`, `20/21`
  and `40/41`;
* from `0` it enters `4` before it returns with probability `1/462`, and from `4` it enters `0`
  before it returns with probability `1/882`.

So the mean time to reach `{0, 4}` is at most `63/20` from every vertex. The exact mean times are
`0`, `11/10`, `21/10`, `11/10` and `0`.

## The hypotheses on `b`

* The bound on the mean time needs `0 < b`: for `b = 0` it would be the junk value `3 / 0 = 0`.
* Without `b ≤ 1` the definition would say nothing: the set of all vertices of any network would
  satisfy the other conditions, with `ε` as small as wanted. With `b ≤ 1` this does not happen on
  a complete graph with at least two vertices, where the set of all vertices is metastable only with
  `ε ≥ 1/2`.
-/

public section

open MeasureTheory

namespace TauCeti.Examples.ElectricalNetworkMetastableSet

open TauCeti ElectricalNetwork ElectricalNetworkTwoWell

/-- The escape probability from `x` to `M`, read off the potential that is `1` at `x`, `0` on `M`
and harmonic elsewhere. -/
private theorem escapeProb_twoWell {x : Fin 5} {M : Finset (Fin 5)} (hx : x ∉ M) {w p : ℝ}
    (hw : ∑ y, twoWell.cond x y = w) (hw0 : w ≠ 0)
    (h : ∑ y, twoWell.cond x y * (1 - twoWell.hitBefore {x} M y) = w * p) :
    twoWell.escapeProb {x} M x = p := by
  have hd : Disjoint ({x} : Set (Fin 5)) M := Set.disjoint_singleton_left.2 (by simpa using hx)
  have h' := sum_cond_mul_sub_hitBefore (N := twoWell) hd rfl
  rw [hitBefore_eq_one_of_mem_of_disjoint hd rfl, h, weight_eq_sum, hw] at h'
  exact (mul_left_cancel₀ hw0 h').symm

/-- From `1` the walk enters `{0, 4}` before it returns with probability `40/41`. -/
theorem escapeProb_twoWell_one :
    twoWell.escapeProb {1} ({0, 4} : Finset (Fin 5)) 1 = 40 / 41 := by
  have h2 := sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {1})
    (B := ({0, 4} : Finset (Fin 5))) (x := 2) (by simp) (by simp)
  have h3 := sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {1})
    (B := ({0, 4} : Finset (Fin 5))) (x := 3) (by simp) (by simp)
  refine escapeProb_twoWell (w := 21 / 20) (by decide) ?_ (by norm_num) ?_
  · norm_num [Fin.sum_univ_five, twoWell_cond]
  · simp [Fin.sum_univ_five, twoWell_cond] at h2 h3 ⊢
    linarith

/-- From `2` the walk enters `{0, 4}` before it returns with probability `20/21`. -/
theorem escapeProb_twoWell_two :
    twoWell.escapeProb {2} ({0, 4} : Finset (Fin 5)) 2 = 20 / 21 := by
  have h1 := sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {2})
    (B := ({0, 4} : Finset (Fin 5))) (x := 1) (by simp) (by simp)
  have h3 := sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {2})
    (B := ({0, 4} : Finset (Fin 5))) (x := 3) (by simp) (by simp)
  refine escapeProb_twoWell (w := 1 / 10) (by decide) ?_ (by norm_num) ?_
  · norm_num [Fin.sum_univ_five, twoWell_cond]
  · simp [Fin.sum_univ_five, twoWell_cond] at h1 h3 ⊢
    linarith

/-- From `3` the walk enters `{0, 4}` before it returns with probability `40/41`. -/
theorem escapeProb_twoWell_three :
    twoWell.escapeProb {3} ({0, 4} : Finset (Fin 5)) 3 = 40 / 41 := by
  have h1 := sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {3})
    (B := ({0, 4} : Finset (Fin 5))) (x := 1) (by simp) (by simp)
  have h2 := sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {3})
    (B := ({0, 4} : Finset (Fin 5))) (x := 2) (by simp) (by simp)
  refine escapeProb_twoWell (w := 21 / 20) (by decide) ?_ (by norm_num) ?_
  · norm_num [Fin.sum_univ_five, twoWell_cond]
  · simp [Fin.sum_univ_five, twoWell_cond] at h1 h2 ⊢
    linarith

/-- From `0` the walk enters `4` before it returns with probability `1/462`. -/
theorem escapeProb_twoWell_zero_four : twoWell.escapeProb {0} {4} 0 = 1 / 462 := by
  have h1 := sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {0})
    (B := ({4} : Finset (Fin 5))) (x := 1) (by simp) (by simp)
  have h2 := sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {0})
    (B := ({4} : Finset (Fin 5))) (x := 2) (by simp) (by simp)
  have h3 := sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {0})
    (B := ({4} : Finset (Fin 5))) (x := 3) (by simp) (by simp)
  have h := escapeProb_twoWell (x := 0) (M := {4}) (w := 11) (p := 1 / 462) (by decide)
    (by norm_num [Fin.sum_univ_five, twoWell_cond]) (by norm_num) (by
      simp [Fin.sum_univ_five, twoWell_cond] at h1 h2 h3 ⊢
      linarith)
  simpa using h

/-- From `4` the walk enters `0` before it returns with probability `1/882`. -/
theorem escapeProb_twoWell_four_zero : twoWell.escapeProb {4} {0} 4 = 1 / 882 := by
  have h1 := sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {4})
    (B := ({0} : Finset (Fin 5))) (x := 1) (by simp) (by simp)
  have h2 := sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {4})
    (B := ({0} : Finset (Fin 5))) (x := 2) (by simp) (by simp)
  have h3 := sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {4})
    (B := ({0} : Finset (Fin 5))) (x := 3) (by simp) (by simp)
  have h := escapeProb_twoWell (x := 4) (M := {0}) (w := 21) (p := 1 / 882) (by decide)
    (by norm_num [Fin.sum_univ_five, twoWell_cond]) (by norm_num) (by
      simp [Fin.sum_univ_five, twoWell_cond] at h1 h2 h3 ⊢
      linarith)
  simpa using h

/-- The two wells are metastable points. -/
theorem isMetastableSet_twoWell : twoWell.IsMetastableSet {0, 4} (1 / 440) 462 (20 / 21) where
  a_pos := by norm_num
  b_pos := by norm_num
  b_le_one := by norm_num
  ratio := by norm_num
  recurrence z hz := by
    fin_cases z
    · simp at hz
    · exact escapeProb_twoWell_one ▸ by norm_num
    · exact escapeProb_twoWell_two ▸ le_rfl
    · exact escapeProb_twoWell_three ▸ by norm_num
    · simp at hz
  rare x hx y hy hxy := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact escapeProb_twoWell_zero_four ▸ by norm_num
    · exact escapeProb_twoWell_four_zero ▸ by norm_num
    · exact absurd rfl hxy

/-- The mean time to reach one of the wells is at most `63/20` from every vertex. -/
theorem meanHittingTime_twoWell_le (z : Fin 5) :
    twoWell.walk.meanHittingTime (Measure.dirac z) (({0, 4} : Finset (Fin 5)) : Set (Fin 5)) ≤
      ENNReal.ofReal (63 / 20) := by
  refine (isMetastableSet_twoWell.meanHittingTime_le z).trans_eq (congrArg _ ?_)
  rw [show Finset.card (({0, 4} : Finset (Fin 5))ᶜ) = 3 by decide]
  norm_num

/-- **Check: the exact mean times** to reach one of the wells. -/
theorem meanHittingTime_twoWell (z : Fin 5) :
    twoWell.walk.meanHittingTime (Measure.dirac z) (({0, 4} : Finset (Fin 5)) : Set (Fin 5)) =
      ENNReal.ofReal (![0, 11 / 10, 21 / 10, 11 / 10, 0] z) := by
  rw [meanHittingTime_walk_eq_sum_hitBefore_div fun v => ⟨0, by simp, preconnected_twoWell v 0⟩,
    show ({0, 4} : Finset (Fin 5))ᶜ = {1, 2, 3} by
    decide, Finset.sum_insert (by decide), Finset.sum_pair (by decide), escapeProb_twoWell_one,
    escapeProb_twoWell_two, escapeProb_twoWell_three]
  congr 1
  have h (y v : Fin 5) (hy : v ≠ y) (hv : v ∉ ({0, 4} : Finset (Fin 5))) :=
    sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {y})
      (B := (({0, 4} : Finset (Fin 5)) : Set (Fin 5))) (x := v) (by simpa using hy)
      (by simpa using hv)
  have h12 := h 1 2 (by decide) (by decide)
  have h13 := h 1 3 (by decide) (by decide)
  have h21 := h 2 1 (by decide) (by decide)
  have h23 := h 2 3 (by decide) (by decide)
  have h31 := h 3 1 (by decide) (by decide)
  have h32 := h 3 2 (by decide) (by decide)
  simp [Fin.sum_univ_five, twoWell_cond] at h12 h13 h21 h23 h31 h32
  fin_cases z <;> simp <;> linarith

/-- **Non-example: `b = 0`.** The junk value `3 / 0 = 0` does not bound the mean time to reach the
wells from `2`. -/
theorem card_div_zero_lt_meanHittingTime_twoWell :
    ENNReal.ofReal (Finset.card (({0, 4} : Finset (Fin 5))ᶜ) / 0) <
      twoWell.walk.meanHittingTime (Measure.dirac 2)
        (({0, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
  rw [meanHittingTime_twoWell, div_zero, ENNReal.ofReal_zero, ENNReal.ofReal_pos]
  simp

/-- **Non-example: without `b ≤ 1`.** On every network the set of all vertices satisfies the other
conditions of `IsMetastableSet` with `a = 1`, every `b > 0` and `ε = 1 / b`. -/
theorem isMetastableSet_conditions_univ {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (N : ElectricalNetwork V) {b : ℝ} (hb : 0 < b) :
    (1 : ℝ)⁻¹ ≤ 1 / b * b ∧
      (∀ z ∉ (Finset.univ : Finset V), b ≤ N.escapeProb {z} (Finset.univ : Finset V) z) ∧
      ∀ x ∈ (Finset.univ : Finset V), ∀ y ∈ (Finset.univ : Finset V), x ≠ y →
        N.escapeProb {x} {y} x ≤ (1 : ℝ)⁻¹ :=
  ⟨by rw [one_div_mul_cancel hb.ne', inv_one], fun z hz => absurd (Finset.mem_univ z) hz,
    fun x _ y _ _ => by simpa using escapeProb_le_one _ _ _⟩

open ElectricalNetworkEscapeProbability in
/-- With `b ≤ 1`, the set of all vertices of a complete graph with at least two vertices is
metastable only with ratio `ε ≥ 1/2`. -/
theorem le_of_isMetastableSet_unitNetwork_top_univ {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] [MeasurableSpace V] [MeasurableSingletonClass V] {ε a b : ℝ}
    (h : (⊤ : SimpleGraph V).unitNetwork.IsMetastableSet Finset.univ ε a b) : 1 / 2 ≤ ε := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have hn : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card
  have h1 := (h.rare x (Finset.mem_univ _) y (Finset.mem_univ _) hxy).trans h.ratio
  have h2 : 1 / 2 ≤ (Fintype.card V : ℝ) / (2 * (Fintype.card V - 1)) := by
    rw [div_le_div_iff₀ two_pos (by linarith)]
    linarith
  rw [escapeProb_unitNetwork_top hxy] at h1
  nlinarith [h.b_pos, h.b_le_one]

end TauCeti.Examples.ElectricalNetworkMetastableSet
