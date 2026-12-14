/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.Gibbs.Ising.Glauber
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gibbs.Glauber

/-!
# The monotone heat-bath update of the Ising model

For the Ising law on a finite simple graph, the conditional probability of spin `+1` at `v`
given the other spins is `(1 + tanh (β * G.neighborSum x v)) / 2`
(`SimpleGraph.cond_isingGibbs_pi_compl_singleton`). The update `SimpleGraph.isingUpdate`
sets that spin to `+1` when a uniform number in `[0, 1]` is at most this threshold.

* `SimpleGraph.measurable_isingUpdate` and `SimpleGraph.map_isingUpdate` give a measurable
  realization of the Glauber dynamics using a uniform vertex and an independent uniform number.
* `SimpleGraph.monotone_isingUpdate` allows all starting configurations to use the same draws
  while preserving their order for `0 ≤ β`. Since `true` represents spin `-1`, larger
  configurations have smaller local fields.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society (2017), Section 3.3.5, (15.1) on p. 215, and Example 22.2 on pp. 305–306.
-/

public section

open MeasureTheory ProbabilityTheory Finset Function Real TauCeti
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The local field is antitone in the configuration: more spins `-1` give a smaller field. -/
theorem antitone_neighborSum (v : V) : Antitone fun x ↦ G.neighborSum x v := by
  intro x y hxy
  simp only [neighborSum_def]
  exact sum_le_sum fun w _ => antitone_spin w hxy

variable [DecidableEq V]

/-- **The heat-bath probabilities.** Under the Ising law, given the spins off `v`, the spin at
`v` is `1` with probability `(1 + tanh (β S(x, v))) / 2` and `-1` with probability
`(1 - tanh (β S(x, v))) / 2`. -/
theorem cond_isingGibbs_pi_compl_singleton [MeasurableSpace (V → Bool)]
    [MeasurableSingletonClass (V → Bool)] (β : ℝ) (x : V → Bool) (v : V) :
    (G.isingGibbs β)[|({v}ᶜ : Set V).pi fun w ↦ {x w}] =
      ENNReal.ofReal ((1 + tanh (β * G.neighborSum x v)) / 2) • Measure.dirac (update x v false) +
        ENNReal.ofReal ((1 - tanh (β * G.neighborSum x v)) / 2) •
          Measure.dirac (update x v true) := by
  rw [isingGibbs_def, cond_gibbs_pi_compl_singleton, Fintype.sum_bool, Fintype.sum_bool,
    add_comm (ENNReal.ofReal _ • Measure.dirac (update x v true)),
    one_add_tanh_div_two, one_sub_tanh_div_two]
  set U := ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0
  have hd : 2 * (β * G.neighborSum x v) =
      -(β * U (update x v false)) - -(β * U (update x v true)) := by
    linear_combination -β * G.ising_update_true_sub_ising_update_false x v
  rw [hd, neg_sub]
  simp only [sigmoid_def, neg_sub, exp_sub]
  congr 3 <;> field_simp
  ring

/-! ### The monotone grand coupling -/

/-- The heat-bath update driven by a site `v` and a number `u ∈ [0, 1]`: the spin at `v` becomes
`1` (the value `false`) when `u ≤ (1 + tanh (β S(x, v))) / 2` and `-1` (the value `true`)
otherwise; the other spins are kept. -/
noncomputable def isingUpdate (β : ℝ) (x : V → Bool) (vu : V × unitInterval) : V → Bool :=
  update x vu.1 (decide ((1 + tanh (β * G.neighborSum x vu.1)) / 2 < (vu.2 : ℝ)))

/-- The defining formula of `SimpleGraph.isingUpdate`. -/
theorem isingUpdate_def (β : ℝ) (x : V → Bool) (vu : V × unitInterval) :
    G.isingUpdate β x vu =
      update x vu.1 (decide ((1 + tanh (β * G.neighborSum x vu.1)) / 2 < (vu.2 : ℝ))) :=
  (rfl)

/-- The new bit at the chosen vertex records whether the draw exceeds the threshold. -/
@[simp]
theorem isingUpdate_apply_self (β : ℝ) (x : V → Bool) (vu : V × unitInterval) :
    G.isingUpdate β x vu vu.1 =
      decide ((1 + tanh (β * G.neighborSum x vu.1)) / 2 < (vu.2 : ℝ)) := by
  rw [isingUpdate_def, update_self]

/-- An update leaves every other vertex unchanged. -/
@[simp]
theorem isingUpdate_apply_of_ne (β : ℝ) (x : V → Bool) (vu : V × unitInterval)
    {w : V} (h : w ≠ vu.1) : G.isingUpdate β x vu w = x w := by
  rw [isingUpdate_def, update_of_ne h]

/-- The heat-bath update sets the spin `-1` exactly when `u` exceeds the heat-bath probability. -/
theorem isingUpdate_eq_ite (β : ℝ) (x : V → Bool) (v : V) (u : unitInterval) :
    G.isingUpdate β x (v, u) = if (1 + tanh (β * G.neighborSum x v)) / 2 < (u : ℝ) then
      update x v true else update x v false := by
  by_cases h : (1 + tanh (β * G.neighborSum x v)) / 2 < (u : ℝ) <;> simp [isingUpdate_def, h]

/-- For `β ≥ 0` every heat-bath update is monotone for the coordinatewise order on `V → Bool`
(`false < true`, so a larger configuration has more spins `-1`). -/
theorem monotone_isingUpdate {β : ℝ} (hβ : 0 ≤ β) (vu : V × unitInterval) :
    Monotone fun x ↦ G.isingUpdate β x vu := by
  intro x y hxy w
  have hp : (1 + tanh (β * G.neighborSum y vu.1)) / 2 ≤
      (1 + tanh (β * G.neighborSum x vu.1)) / 2 := by
    gcongr
    exact tanh_strictMono.monotone
      (mul_le_mul_of_nonneg_left (G.antitone_neighborSum vu.1 hxy) hβ)
  by_cases hw : w = vu.1
  · simp only [hw, isingUpdate_apply_self]
    by_cases h : (1 + tanh (β * G.neighborSum x vu.1)) / 2 < (vu.2 : ℝ)
    · simp [hp.trans_lt h]
    · simp [h]
  · simp only [isingUpdate_apply_of_ne _ _ _ _ hw]
    exact hxy w

variable [MeasurableSpace (V → Bool)]

/-- For fixed `x` and `v`, the heat-bath update is measurable in `u`. -/
theorem measurable_isingUpdate_prodMk_left (β : ℝ) (x : V → Bool) (v : V) :
    Measurable fun u : unitInterval ↦ G.isingUpdate β x (v, u) := by
  simp_rw [isingUpdate_eq_ite]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_subtypeVal)
    measurable_const measurable_const

/-- For fixed configuration, the update is jointly measurable in the vertex and draw. -/
theorem measurable_isingUpdate [MeasurableSpace V] [MeasurableSingletonClass V]
    (β : ℝ) (x : V → Bool) : Measurable (G.isingUpdate β x) :=
  measurable_from_prod_countable_right (G.measurable_isingUpdate_prodMk_left β x)

variable [MeasurableSingletonClass (V → Bool)]

/-- With `u` uniform in `[0, 1]`, the heat-bath update at `v` gives the spin `1` at `v` with
probability `(1 + tanh (β S(x, v))) / 2` and the spin `-1` with the complementary probability. -/
theorem map_volume_isingUpdate (β : ℝ) (x : V → Bool) (v : V) :
    (volume : Measure unitInterval).map (fun u ↦ G.isingUpdate β x (v, u)) =
      ENNReal.ofReal ((1 + tanh (β * G.neighborSum x v)) / 2) • Measure.dirac (update x v false) +
        ENNReal.ofReal ((1 - tanh (β * G.neighborSum x v)) / 2) •
          Measure.dirac (update x v true) := by
  set c := (1 + tanh (β * G.neighborSum x v)) / 2
  have hc : c ∈ unitInterval := by
    simp only [c]
    exact ⟨by linarith [neg_one_lt_tanh (β * G.neighborSum x v)],
      by linarith [tanh_lt_one (β * G.neighborSum x v)]⟩
  set p : unitInterval := ⟨c, hc⟩
  have hab : update x v false ≠ update x v true := (update_injective x v).ne (by decide)
  have hfalse : (fun u ↦ G.isingUpdate β x (v, u)) ⁻¹' {update x v false} = Set.Iic p := by
    ext u
    rw [Set.mem_Iic, ← Subtype.coe_le_coe, Set.mem_preimage, Set.mem_singleton_iff,
      isingUpdate_eq_ite]
    simp [p, c, hab.symm]
  have htrue : (fun u ↦ G.isingUpdate β x (v, u)) ⁻¹' {update x v true} = Set.Ioi p := by
    ext u
    rw [Set.mem_Ioi, ← Subtype.coe_lt_coe, Set.mem_preimage, Set.mem_singleton_iff,
      isingUpdate_eq_ite]
    simp [p, c, hab]
  have htwo : ∀ᵐ u : unitInterval, G.isingUpdate β x (v, u) = update x v false ∨
      G.isingUpdate β x (v, u) = update x v true := by
    filter_upwards with u
    rw [isingUpdate_eq_ite]
    split <;> simp
  rw [(Measure.ae_eq_or_eq_iff_map_eq_dirac_add_dirac
    (G.measurable_isingUpdate_prodMk_left β x v).aemeasurable hab).1 htwo,
    hfalse, htrue, unitInterval.volume_Iic, unitInterval.volume_Ioi]
  have hcomp : 1 - (p : ℝ) = (1 - tanh (β * G.neighborSum x v)) / 2 := by
    simp only [p, c]
    ring
  rw [hcomp]

/-- **The heat-bath update realizes the Glauber dynamics.** With a uniform site and an
independent uniform number in `[0, 1]`, the heat-bath update from `x` has law
`(G.isingGibbs β).glauber x`, for every real `β`. -/
theorem map_isingUpdate [MeasurableSpace V] [MeasurableSingletonClass V] (β : ℝ) (x : V → Bool) :
    ((Measure.uniformOfFinset (univ : Finset V)).prod (volume : Measure unitInterval)).map
      (G.isingUpdate β x) = (G.isingGibbs β).glauber x := by
  have hmeas_v := G.measurable_isingUpdate_prodMk_left β x
  refine Measure.ext_of_singleton fun y => ?_
  have hpre : G.isingUpdate β x ⁻¹' {y} =
      ⋃ v, {v} ×ˢ ((fun u ↦ G.isingUpdate β x (v, u)) ⁻¹' {y}) := by
    ext ⟨v, u⟩
    simp
  rw [Measure.map_apply (G.measurable_isingUpdate β x) (measurableSet_singleton y), hpre,
    measure_iUnion, tsum_fintype, glauber_isingGibbs_apply]
  · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ _), card_univ,
      ← map_volume_isingUpdate, _root_.sum_apply, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [Measure.map_apply (hmeas_v v) (measurableSet_singleton y)]
  · intro v w hvw
    exact Set.disjoint_prod.2 (Or.inl (Set.disjoint_singleton.2 hvw))
  · exact fun v => (measurableSet_singleton v).prod (hmeas_v v (measurableSet_singleton y))

end SimpleGraph
