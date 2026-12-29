/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import TauCeti.Combinatorics.ElectricalNetwork.Dirichlet.ExitTime
public import TauCeti.Combinatorics.ElectricalNetwork.MeanExitTime
public import TauCeti.Combinatorics.ElectricalNetwork.MetastableSet
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TwoWell
import Mathlib.Tactic.FinCases

/-!
# Two wells with a vanishing saddle

The networks `saddle e` on the path `0, 1, 2, 3, 4` have conductances `c(0, 1) = c(3, 4) = 1`,
`c(1, 2) = c(2, 3) = e` and loops `c(0, 0) = 10`, `c(4, 4) = 20`; the network of
`TauCeti.Examples.Combinatorics.ElectricalNetwork.TwoWell` is `saddle (1 / 20)`. As `e → 0` the
wells `0` and `4` are cut off from each other, and the walk shows metastability with all constants
explicit:

* `{0, 4}` is a set of metastable points with ratio `e / 22`, which tends to `0`. The mean time to
  reach it is at most `3 (1 + e)` from every vertex, so it stays bounded.
* The mean time to cross from `0` to `4` is `E_0 τ_4 = 4 (6 + e) (1 + e) / e`, so
  `e * E_0 τ_4 → 24`: crossing takes a time of order `1 / e`.
* The vertices `1` and `3` belong to the valleys of `0` and `4` with the ratio of capacities
  `δ = e / (2 + e)`, which tends to `0`. The two-sided bounds on
  `cap({0}, {4}) * E_0 τ_4 = 12 + 2 e` are `(1 - δ) (12 + e)` and `12 + 3 e + δ (1 + e)`, and both
  tend to `12`, the limit of the weight of the valley `{0, 1}`.
* No vertex is farther from `4` in mean time than `0`, so the principal Dirichlet eigenvalue
  `λ` outside `4` satisfies `1 ≤ λ * E_0 τ_4 ≤ (∑ c h) / ∑ c h ^ 2` with the potential
  `h = P_·(τ_0 < τ_4)`. The upper bound tends to `1`, so `λ * E_0 τ_4 → 1`, and `λ / e → 1 / 24`.

## References

* A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, *Metastability and low lying spectra in
  reversible Markov chains*, Comm. Math. Phys. 228 (2002), 219–255, Definition 1.1, Theorem 3.5
  and Lemma 4.2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal

namespace TauCeti.Examples.ElectricalNetworkTwoWell

open TauCeti ElectricalNetwork

/-- The two-well network with conductance `e` on both edges at the saddle `2`. -/
noncomputable def saddle (e : ℝ≥0) : ElectricalNetwork (Fin 5) where
  cond i j := ![![10, 1, 0, 0, 0], ![1, 0, (e : ℝ), 0, 0], ![0, (e : ℝ), 0, (e : ℝ), 0],
    ![0, 0, (e : ℝ), 0, 1], ![0, 0, 0, 1, 20]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> simp

variable {e : ℝ≥0}

/-- The conductances of `saddle e`. -/
theorem saddle_cond (e : ℝ≥0) (i j : Fin 5) :
    (saddle e).cond i j = ![![10, 1, 0, 0, 0], ![1, 0, (e : ℝ), 0, 0],
      ![0, (e : ℝ), 0, (e : ℝ), 0], ![0, 0, (e : ℝ), 0, 1], ![0, 0, 0, 1, 20]] i j := (rfl)

/-- The two-well network is the member `e = 1 / 20` of the family. -/
theorem saddle_one_div_twenty : saddle (1 / 20) = twoWell := by
  ext i j
  rw [saddle_cond, twoWell_cond]
  norm_num

/-- The weights of `saddle e` are `11, 1 + e, 2 e, 1 + e, 21`. -/
theorem weight_saddle (e : ℝ≥0) :
    (saddle e).weight = ![11, 1 + (e : ℝ), 2 * e, 1 + e, 21] := by
  funext x
  fin_cases x <;> simp [weight_eq_sum, Fin.sum_univ_five, saddle_cond] <;> ring

/-- For `e > 0` the network `saddle e` is connected. -/
theorem preconnected_saddle (he : 0 < e) : (saddle e).graph.Preconnected := by
  have h (i j : Fin 5) (hij : i ≠ j) (h : 0 < (saddle e).cond i j) :
      (saddle e).graph.Reachable i j := ((saddle e).graph_adj.2 ⟨hij, h⟩).reachable
  have h01 := h 0 1 (by decide) (by simp [saddle_cond])
  have h12 := h 1 2 (by decide) (by simpa [saddle_cond] using he)
  have h23 := h 2 3 (by decide) (by simpa [saddle_cond] using he)
  have h34 := h 3 4 (by decide) (by simp [saddle_cond])
  have h0 (x : Fin 5) : (saddle e).graph.Reachable 0 x := by
    fin_cases x
    exacts [.rfl, h01, h01.trans h12, (h01.trans h12).trans h23,
      ((h01.trans h12).trans h23).trans h34]
  exact fun x y => (h0 x).symm.trans (h0 y)

/-! ### Potentials and capacities -/

/-- The potential `P_·(τ_x < τ_B)` and the capacity `cap({x}, B)` on `saddle e`, read off a solution
`f` of the Dirichlet problem. -/
private theorem hitBefore_and_capacity_saddle (he : 0 < e) {x : Fin 5} {B : Finset (Fin 5)}
    (f : Fin 5 → ℝ) (hx : f x = 1) (hB : ∀ v ∈ B, f v = 0)
    (hf : ∀ v, v ≠ x → v ∉ B → ∑ y, (saddle e).cond v y * (f y - f v) = 0) :
    (saddle e).hitBefore {x} B = f ∧
      (saddle e).capacity {x} B = ∑ y, (saddle e).cond x y * (1 - f y) := by
  have hreach (v : Fin 5) :
      ∃ b ∈ ((({x} : Finset (Fin 5)) : Set (Fin 5)) ∪ B), (saddle e).graph.Reachable v b :=
    ⟨x, by simp, preconnected_saddle he v x⟩
  have hharm (v : Fin 5) (hv : v ∉ ((({x} : Finset (Fin 5)) : Set (Fin 5)) ∪ B)) :
      (saddle e).HarmonicAt f v := by
    simp only [Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe,
      not_or] at hv
    exact (saddle e).harmonicAt_def.2 (hf v hv.1 hv.2)
  constructor
  · rw [← Finset.coe_singleton]
    exact hitBefore_eq_of_harmonicAt hreach (by simpa using hx) hB hharm
  · rw [capacity_eq_sum_cond_mul_of_harmonicAt hreach (by simpa using hx) hB hharm,
      Finset.sum_singleton]

/-- The potential of the wells and the capacity between them. -/
private theorem wells_saddle (he : 0 < e) :
    (saddle e).hitBefore {0} ({4} : Finset (Fin 5)) =
        (![1, 1 - e / (2 * (1 + e)), 1 / 2, e / (2 * (1 + e)), 0] : Fin 5 → ℝ) ∧
      (saddle e).capacity {0} {4} = e / (2 * (1 + e)) := by
  obtain ⟨h, hc⟩ := hitBefore_and_capacity_saddle he (x := 0) (B := {4})
    ![1, 1 - e / (2 * (1 + e)), 1 / 2, e / (2 * (1 + e)), 0] (by simp) (by simp)
    fun v hv hvB => by
      fin_cases v <;> simp [Fin.sum_univ_five, saddle_cond] at hv hvB ⊢ <;> field_simp <;> ring
  exact ⟨h, hc.trans (by simp [Fin.sum_univ_five, saddle_cond])⟩

/-- **The equilibrium potential** `P_·(τ_0 < τ_4)` of the two wells. -/
theorem hitBefore_saddle (he : 0 < e) :
    (saddle e).hitBefore {0} {4} =
      (![1, 1 - e / (2 * (1 + e)), 1 / 2, e / (2 * (1 + e)), 0] : Fin 5 → ℝ) := by
  simpa using (wells_saddle he).1

/-- **The capacity between the wells** is `e / (2 (1 + e))`. -/
theorem capacity_saddle_zero_four (he : 0 < e) :
    (saddle e).capacity {0} {4} = e / (2 * (1 + e)) := (wells_saddle he).2

/-- The vertex `1` is tied to the well `0` with capacity `1`. -/
theorem capacity_saddle_one_zero (he : 0 < e) : (saddle e).capacity {1} {0} = 1 := by
  refine (hitBefore_and_capacity_saddle he ![0, 1, 1, 1, 1] (by simp) (by simp)
    fun v hv hvB => ?_).2.trans (by simp [Fin.sum_univ_five, saddle_cond])
  fin_cases v <;> simp [Fin.sum_univ_five, saddle_cond] at hv hvB ⊢

/-- The vertex `1` is tied to the well `4` with capacity `e / (2 + e)`. -/
theorem capacity_saddle_one_four (he : 0 < e) :
    (saddle e).capacity {1} {4} = e / (2 + e) := by
  refine (hitBefore_and_capacity_saddle he ![1, 1, (1 + e) / (2 + e), e / (2 + e), 0] (by simp)
    (by simp) fun v hv hvB => ?_).2.trans ?_
  · fin_cases v <;> simp [Fin.sum_univ_five, saddle_cond] at hv hvB ⊢ <;> field_simp <;> ring
  · simp [Fin.sum_univ_five, saddle_cond]
    field_simp
    ring

/-- The vertex `3` is tied to the well `4` with capacity `1`. -/
theorem capacity_saddle_three_four (he : 0 < e) : (saddle e).capacity {3} {4} = 1 := by
  refine (hitBefore_and_capacity_saddle he ![1, 1, 1, 1, 0] (by simp) (by simp)
    fun v hv hvB => ?_).2.trans (by simp [Fin.sum_univ_five, saddle_cond])
  fin_cases v <;> simp [Fin.sum_univ_five, saddle_cond] at hv hvB ⊢

/-- The vertex `3` is tied to the well `0` with capacity `e / (2 + e)`. -/
theorem capacity_saddle_three_zero (he : 0 < e) :
    (saddle e).capacity {3} {0} = e / (2 + e) := by
  refine (hitBefore_and_capacity_saddle he ![0, e / (2 + e), (1 + e) / (2 + e), 1, 1] (by simp)
    (by simp) fun v hv hvB => ?_).2.trans ?_
  · fin_cases v <;> simp [Fin.sum_univ_five, saddle_cond] at hv hvB ⊢ <;> field_simp <;> ring
  · simp [Fin.sum_univ_five, saddle_cond]
    field_simp
    ring

/-! ### The wells are metastable points -/

/-- The escape probability from a vertex is its capacity over its weight. -/
private theorem escapeProb_saddle (he : 0 < e) (x : Fin 5) (B : Finset (Fin 5)) :
    (saddle e).escapeProb {x} B x = (saddle e).capacity {x} B / (saddle e).weight x := by
  rw [capacity_singleton_left,
    mul_div_cancel_left₀ _ ((saddle e).weight_pos_of_preconnected (preconnected_saddle he) x).ne']

/-- From `1` the walk enters `{0, 4}` before it returns with probability `2 / (2 + e)`. -/
theorem escapeProb_saddle_one (he : 0 < e) :
    (saddle e).escapeProb {1} ({0, 4} : Finset (Fin 5)) 1 = 2 / (2 + e) := by
  rw [escapeProb_saddle he, (hitBefore_and_capacity_saddle he
    ![0, 1, (1 + e) / (2 + e), e / (2 + e), 0] (by simp) (by simp) fun v hv hvB => ?_).2]
  · simp [Fin.sum_univ_five, saddle_cond, weight_saddle]
    field_simp
    ring
  · fin_cases v <;> simp [Fin.sum_univ_five, saddle_cond] at hv hvB ⊢ <;> field_simp <;> ring

/-- From `2` the walk enters `{0, 4}` before it returns with probability `1 / (1 + e)`. -/
theorem escapeProb_saddle_two (he : 0 < e) :
    (saddle e).escapeProb {2} ({0, 4} : Finset (Fin 5)) 2 = 1 / (1 + e) := by
  rw [escapeProb_saddle he, (hitBefore_and_capacity_saddle he
    ![0, e / (1 + e), 1, e / (1 + e), 0] (by simp) (by simp) fun v hv hvB => ?_).2]
  · simp [Fin.sum_univ_five, saddle_cond, weight_saddle]
    field_simp
    ring
  · fin_cases v <;> simp [Fin.sum_univ_five, saddle_cond] at hv hvB ⊢ <;> field_simp <;> ring

/-- From `3` the walk enters `{0, 4}` before it returns with probability `2 / (2 + e)`. -/
theorem escapeProb_saddle_three (he : 0 < e) :
    (saddle e).escapeProb {3} ({0, 4} : Finset (Fin 5)) 3 = 2 / (2 + e) := by
  rw [escapeProb_saddle he, (hitBefore_and_capacity_saddle he
    ![0, e / (2 + e), (1 + e) / (2 + e), 1, 0] (by simp) (by simp) fun v hv hvB => ?_).2]
  · simp [Fin.sum_univ_five, saddle_cond, weight_saddle]
    field_simp
    ring
  · fin_cases v <;> simp [Fin.sum_univ_five, saddle_cond] at hv hvB ⊢ <;> field_simp <;> ring

/-- From `0` the walk enters `4` before it returns with probability `e / (22 (1 + e))`. -/
theorem escapeProb_saddle_zero_four (he : 0 < e) :
    (saddle e).escapeProb {0} {4} 0 = e / (22 * (1 + e)) := by
  have h := escapeProb_saddle he 0 {4}
  rw [Finset.coe_singleton, capacity_saddle_zero_four he, weight_saddle] at h
  rw [h]
  simp
  field_simp
  ring

/-- From `4` the walk enters `0` before it returns with probability `e / (42 (1 + e))`. -/
theorem escapeProb_saddle_four_zero (he : 0 < e) :
    (saddle e).escapeProb {4} {0} 4 = e / (42 * (1 + e)) := by
  have h := escapeProb_saddle he 4 {0}
  rw [Finset.coe_singleton, capacity_comm (by decide), capacity_saddle_zero_four he,
    weight_saddle] at h
  rw [h]
  simp
  field_simp
  ring

/-- **The wells are metastable points** with ratio `e / 22`. -/
theorem isMetastableSet_saddle (he : 0 < e) :
    (saddle e).IsMetastableSet {0, 4} (e / 22) (22 * (1 + e) / e) (1 / (1 + e)) := by
  have he' : (0 : ℝ) < e := he
  refine ⟨by positivity, by positivity, ?_, ?_, fun z hz => ?_, fun x hx y hy hxy => ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  · refine le_of_eq ?_
    field_simp
  · fin_cases z
    · simp at hz
    · refine le_of_le_of_eq ?_ (escapeProb_saddle_one he).symm
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    · exact (escapeProb_saddle_two he).ge
    · refine le_of_le_of_eq ?_ (escapeProb_saddle_three he).symm
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    · simp at hz
  · rw [inv_div]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact (escapeProb_saddle_zero_four he).le
    · rw [escapeProb_saddle_four_zero he]
      gcongr
      norm_num
    · exact absurd rfl hxy

/-- **The family is metastable**: as `e → 0`, the wells are metastable points with every ratio
`ε > 0`. -/
theorem eventually_isMetastableSet_saddle {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ e : ℝ≥0 in 𝓝[>] 0, ∃ a b, (saddle e).IsMetastableSet {0, 4} ε a b := by
  have h : Tendsto (fun e : ℝ≥0 => (e : ℝ) / 22) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun e : ℝ≥0 => (e : ℝ) / 22).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [h.eventually_le_const hε, self_mem_nhdsWithin] with e hle he
  exact ⟨_, _, (isMetastableSet_saddle he).mono hle⟩

/-- The mean time to reach one of the wells is at most `3 (1 + e)` from every vertex. -/
theorem meanHittingTime_saddle_wells_le (he : 0 < e) (z : Fin 5) :
    (saddle e).walk.meanHittingTime (Measure.dirac z) (({0, 4} : Finset (Fin 5)) : Set (Fin 5)) ≤
      ENNReal.ofReal (3 * (1 + e)) := by
  refine ((isMetastableSet_saddle he).meanHittingTime_le z).trans_eq (congrArg _ ?_)
  rw [show Finset.card (({0, 4} : Finset (Fin 5))ᶜ) = 3 by decide]
  simp

/-! ### The mean time to cross from one well to the other -/

/-- The mean hitting times of the well `4`, in `ℝ`. -/
theorem toReal_meanHittingTime_saddle_four (he : 0 < e) :
    (fun x => ((saddle e).walk.meanHittingTime (Measure.dirac x) {4}).toReal) =
      (![4 * (6 + e) * (1 + e) / e, 4 * (6 + e) * (1 + e) / e - 11,
        (12 + 3 * e) / e + 13 + 4 * e, 13 + 4 * e, 0] : Fin 5 → ℝ) := by
  have hw := (saddle e).weight_pos_of_preconnected (preconnected_saddle he)
  refine ((Kernel.eq_toReal_meanHittingTime_iff fun x => ?_).2 ⟨by simp, fun x hx => ?_⟩).symm
  · exact (Kernel.reaches_def x 4).1
      ((saddle e).reaches_walk_of_reachable (preconnected_saddle he x 4))
  · simp_rw [measureReal_def, (saddle e).toReal_walk_apply_singleton (hw x)]
    fin_cases x <;> simp [weight_saddle, saddle_cond, Fin.sum_univ_five] at hx ⊢ <;>
      field_simp <;> ring

/-- **The mean time to cross** from the well `0` to the well `4` is `4 (6 + e) (1 + e) / e`. -/
theorem meanHittingTime_saddle_zero_four (he : 0 < e) :
    (saddle e).walk.meanHittingTime (Measure.dirac 0) {4} =
      ENNReal.ofReal (4 * (6 + e) * (1 + e) / e) := by
  rw [← ENNReal.ofReal_toReal ((saddle e).meanHittingTime_walk_ne_top (preconnected_saddle he) 0 4)]
  exact congrArg _ (congrFun (toReal_meanHittingTime_saddle_four he) 0)

/-- From no vertex does the walk take longer in the mean to hit `4` than from the well `0`. -/
theorem iSup_meanHittingTime_saddle (he : 0 < e) :
    ⨆ y, (saddle e).walk.meanHittingTime (Measure.dirac y) {4} =
      (saddle e).walk.meanHittingTime (Measure.dirac 0) {4} := by
  have he' : (0 : ℝ) < e := he
  refine le_antisymm (iSup_le fun y => ?_) (le_iSup_of_le 0 le_rfl)
  have hfin := (saddle e).meanHittingTime_walk_ne_top (preconnected_saddle he)
  have h := congrFun (toReal_meanHittingTime_saddle_four he)
  have h0 : 4 * (6 + (e : ℝ)) * (1 + e) / e =
      11 + (12 + e) / e + ((12 + 3 * e) / e + 13 + 4 * e) := by
    field_simp
    ring
  have h1 : 0 < (12 + (e : ℝ)) / e := by positivity
  have h2 : 0 < (12 + 3 * (e : ℝ)) / e := by positivity
  rw [← ENNReal.toReal_le_toReal (hfin y 4) (hfin 0 4)]
  refine (h y).trans_le (le_of_le_of_eq ?_ (h 0).symm)
  fin_cases y <;> simp <;> linarith

/-- **Crossing takes a time of order `1 / e`**: `e * E_0 τ_4 → 24` as `e → 0`. -/
theorem tendsto_mul_meanHittingTime_saddle :
    Tendsto (fun e : ℝ≥0 => e * ((saddle e).walk.meanHittingTime (Measure.dirac 0) {4}).toReal)
      (𝓝[>] 0) (𝓝 24) := by
  have h : Tendsto (fun e : ℝ≥0 => 4 * (6 + (e : ℝ)) * (1 + e)) (𝓝[>] 0) (𝓝 24) :=
    ((by fun_prop : Continuous fun e : ℝ≥0 => 4 * (6 + (e : ℝ)) * (1 + e)).tendsto' 0 24
      (by norm_num)).mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : (0 : ℝ) < e := he
  rw [congrFun (toReal_meanHittingTime_saddle_four he) 0]
  simp
  field_simp

/-! ### The two-sided bounds on the mean exit time -/

/-- The ratio of capacities `δ = e / (2 + e)` that puts `1` in the valley of `0` and `3` in that of
`4` tends to `0`. -/
theorem tendsto_ratio_saddle :
    Tendsto (fun e : ℝ≥0 => (e : ℝ) / (2 + e)) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous fun e : ℝ≥0 => (e : ℝ) / (2 + e) :=
    Continuous.div (by fun_prop) (by fun_prop) fun e => by positivity
  exact (h.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds

/-- The exact value of `cap({0}, {4}) * E_0 τ_4` is `12 + 2 e`. -/
theorem capacity_mul_meanHittingTime_saddle (he : 0 < e) :
    ENNReal.ofReal ((saddle e).capacity {0} {4}) *
      (saddle e).walk.meanHittingTime (Measure.dirac 0) {4} = ENNReal.ofReal (12 + 2 * e) := by
  rw [capacity_saddle_zero_four he, meanHittingTime_saddle_zero_four he,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- **The lower bound on the mean exit time**, with the valley `U = {0, 1}` of `0` and
`δ = e / (2 + e)`. -/
theorem le_capacity_mul_meanHittingTime_saddle (he : 0 < e) :
    ENNReal.ofReal ((1 - e / (2 + e)) * (12 + e)) ≤ ENNReal.ofReal ((saddle e).capacity {0} {4}) *
      (saddle e).walk.meanHittingTime (Measure.dirac 0) {4} := by
  have h := le_ofReal_capacity_mul_meanHittingTime (N := saddle e) (B := {4}) (U := {0, 1})
    (x := 0) (δ := e / (2 + e)) (fun v => ⟨4, by simp, preconnected_saddle he v 4⟩) (by decide)
    (by positivity) (by simp [capacity_saddle_one_four he, capacity_saddle_one_zero he])
  rw [Finset.coe_singleton, Finset.sum_pair (by decide), weight_saddle] at h
  convert h using 3
  simp
  ring

/-- **The upper bound on the mean exit time**, with the valley `W = {3}` of `4` and
`δ = e / (2 + e)`. -/
theorem capacity_mul_meanHittingTime_saddle_le (he : 0 < e) :
    ENNReal.ofReal ((saddle e).capacity {0} {4}) *
      (saddle e).walk.meanHittingTime (Measure.dirac 0) {4} ≤
        ENNReal.ofReal (12 + 3 * e + e / (2 + e) * (1 + e)) := by
  have h := ofReal_capacity_mul_meanHittingTime_le (N := saddle e) (B := {4}) (W := {3}) (x := 0)
    (δ := e / (2 + e)) (fun v => ⟨4, by simp, preconnected_saddle he v 4⟩)
    (by simp [capacity_saddle_three_four he, capacity_saddle_three_zero he])
  rw [Finset.coe_singleton, show (({4} ∪ {3} : Finset (Fin 5))ᶜ) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_singleton,
    weight_saddle] at h
  convert h using 2
  simp
  ring

/-- **Both bounds on `cap({0}, {4}) * E_0 τ_4` tend to `12`** as `e → 0`. -/
theorem tendsto_exitTime_bounds_saddle :
    Tendsto (fun e : ℝ≥0 => (1 - (e : ℝ) / (2 + e)) * (12 + e)) (𝓝[>] 0) (𝓝 12) ∧
      Tendsto (fun e : ℝ≥0 => 12 + 3 * (e : ℝ) + e / (2 + e) * (1 + e)) (𝓝[>] 0) (𝓝 12) := by
  have hid : Tendsto (fun e : ℝ≥0 => (e : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (NNReal.continuous_coe.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
  constructor
  · simpa using (tendsto_ratio_saddle.const_sub 1).mul (hid.const_add 12)
  · simpa using ((hid.const_mul 3).const_add 12).add (tendsto_ratio_saddle.mul (hid.const_add 1))

/-! ### The principal Dirichlet eigenvalue -/

/-- The lower bound `1 ≤ λ * E_0 τ_4` for the principal Dirichlet eigenvalue `λ` outside `4`. -/
theorem one_le_dirichletEigenvalue_mul_meanHittingTime_saddle (he : 0 < e) :
    1 ≤ ENNReal.ofReal ((saddle e).dirichletEigenvalue {4}) *
      (saddle e).walk.meanHittingTime (Measure.dirac 0) {4} := by
  have h := one_le_dirichletEigenvalue_mul_iSup_meanHittingTime (N := saddle e) (B := {4})
    (fun v => ⟨4, by simp, preconnected_saddle he v 4⟩) ⟨0, by decide⟩
  rwa [Finset.coe_singleton, iSup_meanHittingTime_saddle he] at h

/-- The upper bound `λ * E_0 τ_4 ≤ (∑ y, c y * h y) / ∑ y, c y * h y ^ 2` for the principal
Dirichlet eigenvalue `λ` outside `4`, where `h = P_·(τ_0 < τ_4)`. -/
theorem dirichletEigenvalue_mul_meanHittingTime_saddle_le (he : 0 < e) :
    ENNReal.ofReal ((saddle e).dirichletEigenvalue {4}) *
      (saddle e).walk.meanHittingTime (Measure.dirac 0) {4} ≤
        ENNReal.ofReal ((12 + 2 * e) / (12 + e / 2 + e ^ 2 / (2 * (1 + e)))) := by
  have h := ofReal_dirichletEigenvalue_mul_meanHittingTime_le (N := saddle e) (B := {4})
    (fun v => ⟨4, by simp, preconnected_saddle he v 4⟩) 0
  rw [Finset.coe_singleton, hitBefore_saddle he, weight_saddle] at h
  convert h using 3
  · simp [Fin.sum_univ_five]
    field_simp
    ring
  · simp [Fin.sum_univ_five]
    field_simp
    ring

/-- **The eigenvalue is the inverse of the crossing time**: `λ * E_0 τ_4 → 1` as `e → 0`, for the
principal Dirichlet eigenvalue `λ` outside `4`. -/
theorem tendsto_dirichletEigenvalue_mul_meanHittingTime_saddle :
    Tendsto (fun e : ℝ≥0 => ENNReal.ofReal ((saddle e).dirichletEigenvalue {4}) *
      (saddle e).walk.meanHittingTime (Measure.dirac 0) {4}) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun e : ℝ≥0 =>
      (12 + 2 * (e : ℝ)) / (12 + e / 2 + (e : ℝ) ^ 2 / (2 * (1 + e))) :=
    Continuous.div (by fun_prop) (.add (by fun_prop) (.div (by fun_prop) (by fun_prop)
      fun e => by positivity)) fun e => by positivity
  have h := ENNReal.tendsto_ofReal ((hc.tendsto' 0 1 (by simp)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  rw [ENNReal.ofReal_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with e he
  · exact one_le_dirichletEigenvalue_mul_meanHittingTime_saddle he
  · exact dirichletEigenvalue_mul_meanHittingTime_saddle_le he

/-- The principal Dirichlet eigenvalue `λ` outside `4` is asymptotically `e / 24` as `e → 0`. -/
theorem tendsto_dirichletEigenvalue_saddle_div :
    Tendsto (fun e : ℝ≥0 => (saddle e).dirichletEigenvalue {4} / e) (𝓝[>] 0) (𝓝 (1 / 24)) := by
  have h := ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
    tendsto_dirichletEigenvalue_mul_meanHittingTime_saddle).div
      tendsto_mul_meanHittingTime_saddle (by norm_num)
  rw [ENNReal.toReal_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have hT : ((saddle e).walk.meanHittingTime (Measure.dirac 0) {4}).toReal ≠ 0 := by
    have he' : (0 : ℝ) < e := he
    rw [congrFun (toReal_meanHittingTime_saddle_four he) 0]
    exact (by positivity : (0 : ℝ) < 4 * (6 + e) * (1 + e) / e).ne'
  simp only [Pi.div_apply, Function.comp_apply]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((saddle e).dirichletEigenvalue_nonneg _),
    mul_div_mul_right _ _ hT]

end TauCeti.Examples.ElectricalNetworkTwoWell
