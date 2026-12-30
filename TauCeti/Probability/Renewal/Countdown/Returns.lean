/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Countdown.Basic
public import TauCeti.Probability.Process.Markov.Chain
public import Mathlib.Probability.Process.HittingTime

/-!
# First returns of the renewal countdown chain

Almost every path of the countdown chain counts down from its state at any time `m`, so that
`X (m + k) = X m - k` for `k ≤ X m`.
For the countdown chain with reset law `μ`, the first entrance to zero at or after time `m`
is almost surely `m + X m`. In particular the positive return time to zero is `1 + X 1`.
Started at zero, `X 1` has law `μ`, so the return time has the law of the reset plus one.
If the reset is obtained by subtracting one from a positive integer gap law, the first return
has exactly that gap law, viewed in `WithTop ℕ`.

These identities identify the return cycles of the residual-life chain with renewal gaps.
They use no bounded-support or moment assumption; the extended return mean can be infinite.
The time-zero entrance and the positive return remain distinct even for the one-state chain.
Law transfer permits the same return-law assertion on arbitrary measurable sample spaces.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  second edition (1971), Chapter XI, the residual-life chain for arithmetic renewals.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

private theorem ae_countdown_step (ν : Measure ℕ) [SFinite ν] :
    ∀ᵐ ω ∂markovChainLaw ν μ.countdownKernel,
      ∀ n, ω n ≠ 0 → ω (n + 1) = ω n - 1 := by
  apply ae_all_iff.2
  intro n
  have hpair : Measurable (fun ω : ℕ → ℕ => (ω n, ω (n + 1))) := by fun_prop
  rw [← ae_map_iff hpair.aemeasurable
    (p := fun z : ℕ × ℕ => z.1 ≠ 0 → z.2 = z.1 - 1)
    (to_countable _).measurableSet, markovChainLaw_map_pair_succ]
  apply (Measure.ae_compProd_iff (to_countable _).measurableSet).2
  apply ae_of_all
  intro j
  cases j <;> simp

/-- Almost every path of the countdown chain counts down deterministically from its state at any
time `m`: `X (m + k) = X m - k` for every `k ≤ X m`. This allows any s-finite initial law. -/
theorem ae_forall_apply_add_countdownKernel (ν : Measure ℕ) [SFinite ν] :
    ∀ᵐ ω ∂markovChainLaw ν μ.countdownKernel, ∀ m k, k ≤ ω m → ω (m + k) = ω m - k := by
  filter_upwards [ae_countdown_step μ ν] with ω hω m k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hi := ih (by omega)
    have hpos : ω (m + k) ≠ 0 := by omega
    rw [← Nat.add_assoc, hω (m + k) hpos, hi]
    omega

/-- The first zero at or after any deterministic time is reached by counting down from the
state at that time. This includes entrance at time zero and allows any s-finite initial
law. -/
theorem ae_hittingAfter_countdownKernel (ν : Measure ℕ) [SFinite ν] (m : ℕ) :
    ∀ᵐ ω ∂markovChainLaw ν μ.countdownKernel,
      Function.hittingAfter ω {0} m = ((m + ω m : ℕ) : WithTop ℕ) := by
  filter_upwards [μ.ae_forall_apply_add_countdownKernel ν] with ω hω
  have hdown := hω m
  apply le_antisymm
  · exact Function.hittingAfter_le_of_mem (Nat.le_add_right _ _) (by simp [hdown _ le_rfl])
  · apply le_of_not_gt
    intro hlt
    obtain ⟨j, ⟨hmj, hj⟩, hj0⟩ := (Function.hittingAfter_lt_iff (f := ω) (t := m + ω m)).1 hlt
    have hd := hdown (j - m) (by omega)
    rw [Nat.add_sub_of_le hmj] at hd
    simp only [mem_singleton_iff] at hj0
    omega

/-- The first positive return to zero has the reset law shifted by one. The codomain retains
infinity, although this return is almost surely finite for every probability reset law. -/
theorem hasLaw_hittingAfter_countdownKernel :
    HasLaw (fun ω : ℕ → ℕ => Function.hittingAfter ω {0} 1)
      (μ.map (fun j => ((j + 1 : ℕ) : WithTop ℕ)))
      (markovChainLaw (dirac 0) μ.countdownKernel) := by
  have heval : HasLaw (fun ω : ℕ → ℕ => ω 1) μ (markovChainLaw (dirac 0) μ.countdownKernel) :=
    ⟨(measurable_pi_apply 1).aemeasurable,
      (markovChainLaw_dirac_map_eval_one _ 0).trans μ.countdownKernel_zero⟩
  have hshift := (hasLaw_map
    (measurable_of_countable (fun j : ℕ => ((j + 1 : ℕ) : WithTop ℕ))).aemeasurable).fun_comp heval
  apply hshift.congr
  filter_upwards [μ.ae_hittingAfter_countdownKernel (dirac 0) 1] with ω hω
  simpa only [Nat.add_comm] using hω

/-- The probability of a positive return at time `j + 1` equals the reset mass at `j`,
including an immediate return when the reset is zero. -/
@[simp] theorem markovChainLaw_countdownKernel_hittingAfter_eq_succ (j : ℕ) :
    markovChainLaw (dirac 0) μ.countdownKernel
      {ω : ℕ → ℕ | Function.hittingAfter ω {0} 1 = (j : WithTop ℕ) + 1} = μ {j} := by
  rw [(μ.hasLaw_hittingAfter_countdownKernel).measure_eq (measurableSet_singleton _)]
  rw [Measure.map_apply (measurable_of_countable _) (by measurability)]
  congr 1
  ext k
  simp

/-- For a positive integer gap law, resetting with the gap minus one recovers exactly the
original gap law as the positive return-time law. No finite-mean hypothesis is needed. -/
theorem hasLaw_hittingAfter_countdownKernel_map_pred (hμ : μ {0} = 0) :
    HasLaw (fun ω : ℕ → ℕ => Function.hittingAfter ω {0} 1)
      (μ.map (fun j : ℕ => (j : WithTop ℕ)))
      (markovChainLaw (dirac 0) (μ.map Nat.pred).countdownKernel) := by
  have heq : (μ.map Nat.pred).map (fun j => ((j + 1 : ℕ) : WithTop ℕ)) =
      μ.map (fun j : ℕ => (j : WithTop ℕ)) := by
    calc
      _ = ((μ.map Nat.pred).map Nat.succ).map (fun j : ℕ => (j : WithTop ℕ)) :=
        (Measure.map_map (measurable_of_countable _) (measurable_of_countable _)).symm
      _ = _ := by rw [map_succ_map_pred hμ]
  simpa only [heq] using (μ.map Nat.pred).hasLaw_hittingAfter_countdownKernel

/-- The extended mean positive return time is the extended mean gap. This identity includes
infinite means and uses the return time in `WithTop ℕ`, not a real-valued integral. -/
theorem lintegral_hittingAfter_countdownKernel_map_pred (hμ : μ {0} = 0) :
    ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω {0} 1)
        ∂markovChainLaw (dirac 0) (μ.map Nat.pred).countdownKernel =
      ∫⁻ j, (j : ℝ≥0∞) ∂μ := by
  rw [(μ.hasLaw_hittingAfter_countdownKernel_map_pred hμ).lintegral_comp
    (f := fun t : WithTop ℕ => ENat.toENNReal t) (measurable_of_countable _).aemeasurable,
    lintegral_map (f := fun t : WithTop ℕ => ENat.toENNReal t)
      (measurable_of_countable _) (measurable_of_countable _)]
  exact lintegral_congr fun j => ENat.toENNReal_coe j

end MeasureTheory.Measure

namespace ProbabilityTheory.HasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]

/-- Transfer the countdown first-return law to any measurable realization of its path law. -/
theorem hittingAfter_countdownKernel_map_pred
    (hX : HasLaw (fun ω n => X n ω)
      (markovChainLaw (Measure.dirac 0) (μ.map Nat.pred).countdownKernel) P)
    (hμ : μ {0} = 0) :
    HasLaw (fun ω => Function.hittingAfter (X · ω) {0} 1)
      (μ.map (fun j : ℕ => (j : WithTop ℕ))) P :=
  (μ.hasLaw_hittingAfter_countdownKernel_map_pred hμ).fun_comp hX

end ProbabilityTheory.HasLaw
