/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.MarkovChain.Absorbing
public import TauCeti.Probability.MarkovChain.MeanHittingTime.LinearSystem

/-!
# Examples: mean hitting times and the first-step equations

Worked values of the mean hitting time `E_x τ_A` (`ProbabilityTheory.Kernel.meanHittingTime`),
obtained from the first-step equations alone.

* For the identity kernel on two states, `E_true τ_{false} = ⊤`: the chain never leaves `true`.
* For the absorbing two-state chain `TauCeti.Probability.absorbingChain p`, in which `true` is
  absorbing and `false` stays put with probability `p`, the value `⊤` is forced at the absorbing
  state: the first-step equation there reads `h true = 1 + h true`, so `E_true τ_{false} = ⊤`.
* With `p = 1/2`, `E_false τ_{true} = 2`, the mean of a geometric law with parameter `1/2`. Both
  `h false = 2` and `h false = ⊤` solve the equation `h false = 1 + h false / 2`; the mean
  hitting time is the least solution, which selects `2`.
* For every `p < 1` the absorbing state is reachable from both states, so the real mean hitting
  time is the unique real solution of the first-step equations:
  `E_false τ_{true} = 1 / (1 - p)`, the mean of a geometric law with parameter `1 - p`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.3.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.MeanHittingTime

-- The identity kernel on two states never leaves `true`, so `{false}` is never hit from there.
example : (Kernel.id : Kernel Bool Bool).meanHittingTime (Measure.dirac true) {false} = ⊤ :=
  Kernel.meanHittingTime_dirac_eq_top_of_apply_eq_dirac (measurableSet_singleton false) (by simp)
    (Kernel.id_apply true)

-- At the absorbing state `true` the first-step equation reads `h true = 1 + h true`, so the mean
-- hitting time of `{false}` from `true` is `⊤`, whatever the staying probability `p`.
example (p : unitInterval) :
    (absorbingChain p).meanHittingTime (Measure.dirac true) {false} = ⊤ :=
  Kernel.meanHittingTime_dirac_eq_top_of_apply_eq_dirac (measurableSet_singleton false) (by simp)
    (absorbingChain_true p)

section Half

variable {p : unitInterval} (hp : (p : ℝ) = 1 / 2)

include hp

/-- With `p = 1/2`, a step from `false` averages a function over the two states with equal
weights `1/2`. -/
theorem lintegral_absorbingChain_false (h : Bool → ℝ≥0∞) :
    ∫⁻ y, h y ∂absorbingChain p false = 2⁻¹ * h false + 2⁻¹ * h true := by
  have hσ : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) = 2⁻¹ := by
    have h' : unitInterval.toNNReal (unitInterval.symm p) = 2⁻¹ :=
      NNReal.eq (by norm_num [hp])
    simp [h']
  rw [absorbingChain_false, lintegral_fintype, Fintype.sum_bool,
    bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton true) (by simp) (by simp),
    bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton false) (by simp) (by simp),
    hσ, AbsorbingChain.coe_toNNReal_eq_inv_two hp]
  ring

-- With `p = 1/2`, the mean hitting time of the absorbing state from `false` is `2`. The equation
-- `E = 1 + E / 2` at `false` has the two solutions `2` and `⊤` in `ℝ≥0∞`; minimality bounds `E` by
-- the solution `2`, and the equation then pins it down.
example : (absorbingChain p).meanHittingTime (Measure.dirac false) {true} = 2 := by
  -- The function equal to `2` at `false` and `0` at `true` solves the first-step equations.
  have hle : (absorbingChain p).meanHittingTime (Measure.dirac false) {true} ≤ 2 := by
    refine Kernel.meanHittingTime_dirac_le (measurableSet_singleton true)
      (h := fun b => if b then 0 else 2) (fun x hx => ?_) false
    obtain rfl : x = false := by simpa using hx
    rw [lintegral_absorbingChain_false hp]
    norm_num [ENNReal.inv_mul_cancel]
  have heq : (absorbingChain p).meanHittingTime (Measure.dirac false) {true} =
      1 + 2⁻¹ * (absorbingChain p).meanHittingTime (Measure.dirac false) {true} := by
    conv_lhs => rw [Kernel.meanHittingTime_dirac_of_notMem (measurableSet_singleton true)
      (by simp)]
    rw [lintegral_absorbingChain_false hp,
      Kernel.meanHittingTime_dirac_of_mem (measurableSet_singleton true) rfl, mul_zero, add_zero]
  generalize (absorbingChain p).meanHittingTime (Measure.dirac false) {true} = E at hle heq ⊢
  obtain ⟨e, rfl⟩ : ∃ e : NNReal, E = e :=
    ⟨E.toNNReal, (ENNReal.coe_toNNReal (hle.trans_lt ENNReal.ofNat_lt_top).ne).symm⟩
  have hnn : e = 1 + 2⁻¹ * e := by
    rw [← ENNReal.coe_inv_two] at heq
    exact_mod_cast heq
  have hreal := congrArg ((↑) : NNReal → ℝ) hnn
  push_cast at hreal
  have he2 : e = 2 := NNReal.eq (by push_cast; linarith)
  simp [he2]

end Half

-- For `p < 1` the absorbing state `true` is reachable in one step from both states, so the real
-- mean hitting time of `true` is the unique real solution of the first-step equations,
-- `h true = 0` and `h false = 1 + p * h false`, which is `h false = 1 / (1 - p)`.
example (p : unitInterval) (hp : (p : ℝ) < 1) :
    ((absorbingChain p).meanHittingTime (Measure.dirac false) {true}).toReal = 1 / (1 - p) := by
  have hp' : (0 : ℝ) < 1 - p := sub_pos.2 hp
  have hreach (x : Bool) : ∃ n : ℕ, 0 < (absorbingChain p ^ n) x {true} := by
    refine ⟨1, ?_⟩
    rw [pow_one]
    cases x <;> simp [← NNReal.coe_pos, hp']
  have hsol := (Kernel.eq_toReal_meanHittingTime_iff hreach (h := fun b => if b then 0 else
    1 / (1 - p))).2 ⟨fun a ha => by simp_all, fun x hx => ?_⟩
  · simpa using (congrFun hsol false).symm
  obtain rfl : x = false := by simpa using hx
  simp only [Bool.false_eq_true, ↓reduceIte, one_div, Fintype.univ_bool, absorbingChain_false,
    MeasurableSpace.measurableSet_top, mul_ite, mul_zero, Finset.mem_singleton,
    Bool.true_eq_false, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    Set.mem_singleton_iff, bernoulliMeasure_real_apply_of_mem_of_notMem, zero_add]
  field_simp
  ring

end TauCeti.Examples.MeanHittingTime
