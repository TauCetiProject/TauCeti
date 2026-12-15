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
import TauCeti.Probability.Distributions.Bernoulli.Uniform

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

variable [DecidableEq V]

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
  intro x y hxy
  simp only [isingUpdate_def]
  refine update_le_update_iff.2 ⟨?_, fun w _ ↦ hxy w⟩
  have hp : (1 + tanh (β * G.neighborSum y vu.1)) / 2 ≤
      (1 + tanh (β * G.neighborSum x vu.1)) / 2 := by
    gcongr
    exact tanh_strictMono.monotone
      (mul_le_mul_of_nonneg_left (G.antitone_neighborSum vu.1 hxy) hβ)
  by_cases h : (1 + tanh (β * G.neighborSum x vu.1)) / 2 < (vu.2 : ℝ)
  · simp [hp.trans_lt h]
  · simp [h]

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

/-- With `u` uniform in `[0, 1]`, the heat-bath update at `v` gives the spin `1` at `v` with
probability `(1 + tanh (β S(x, v))) / 2` and the spin `-1` with the complementary probability. -/
theorem map_volume_isingUpdate (β : ℝ) (x : V → Bool) (v : V) :
    (volume : Measure unitInterval).map (fun u ↦ G.isingUpdate β x (v, u)) =
      ENNReal.ofReal ((1 + tanh (β * G.neighborSum x v)) / 2) • Measure.dirac (update x v false) +
        ENNReal.ofReal ((1 - tanh (β * G.neighborSum x v)) / 2) •
          Measure.dirac (update x v true) := by
  -- The threshold is the value `p` of the sigmoid function, so the update is a threshold variable.
  set p := unitInterval.sigmoid (2 * (β * G.neighborSum x v))
  have hp : (p : ℝ) = (1 + tanh (β * G.neighborSum x v)) / 2 := (one_add_tanh_div_two _).symm
  have hq : (unitInterval.symm p : ℝ) = (1 - tanh (β * G.neighborSum x v)) / 2 := by
    rw [unitInterval.coe_symm_eq, hp]
    ring
  simp_rw [isingUpdate_eq_ite, ← hp, ← hq, Subtype.coe_lt_coe]
  rw [map_volume_ite_lt_eq_bernoulliMeasure, bernoulliMeasure_def, ← unitInterval.coe_toNNReal p,
    ← unitInterval.coe_toNNReal (unitInterval.symm p)]
  simp only [ENNReal.ofReal_coe_nnreal, ENNReal.smul_def]

variable [MeasurableSingletonClass (V → Bool)]

/-- **The heat-bath update realizes the Glauber dynamics.** With a uniform site and an
independent uniform number in `[0, 1]`, the heat-bath update from `x` has law
`(G.isingGibbs β).glauber x`, for every real `β`. -/
theorem map_isingUpdate [MeasurableSpace V] [MeasurableSingletonClass V] (β : ℝ) (x : V → Bool) :
    ((Measure.uniformOfFinset (univ : Finset V)).prod (volume : Measure unitInterval)).map
      (G.isingUpdate β x) = (G.isingGibbs β).glauber x := by
  have hm := G.measurable_isingUpdate β x
  ext s hs
  -- the section of the event at `v` has the mass given by the law of the update at `v`
  have hsec (v : V) : volume (Prod.mk v ⁻¹' (G.isingUpdate β x ⁻¹' s)) =
      (ENNReal.ofReal ((1 + tanh (β * G.neighborSum x v)) / 2) •
          Measure.dirac (update x v false) +
        ENNReal.ofReal ((1 - tanh (β * G.neighborSum x v)) / 2) •
          Measure.dirac (update x v true)) s := by
    rw [← map_volume_isingUpdate,
      Measure.map_apply (G.measurable_isingUpdate_prodMk_left β x v) hs, Set.preimage_preimage]
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), lintegral_fintype,
    glauber_isingGibbs_apply, _root_.smul_apply, _root_.sum_apply, smul_eq_mul,
    ← ENNReal.div_eq_inv_mul, div_eq_mul_inv, sum_mul]
  simp only [hsec, Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ _), card_univ]

end SimpleGraph
