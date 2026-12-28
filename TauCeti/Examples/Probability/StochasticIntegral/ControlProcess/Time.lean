/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.ControlProcess.Time
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative

/-!
# Localizing times of a control process with a jump, and in discrete time

The localizing time `τ_k = TauCeti.controlTime A V k` bounds a control process `A` by `k` strictly
before `τ_k`, not at `τ_k`. The first example shows that this cannot be improved: the deterministic
process `A_t = 1 + c 1_{t ≥ 1}` on `ℝ≥0` jumps at time `1`, all the levels `2 ≤ k ≤ 1 + c` have the
same localizing time `1`, and `A` takes the value `1 + c` there, however large `c` is. The measure
`dA` gives no mass to the open interval `(0, 1)`, and mass `c` to `(0, 1]`.

The other example is on `ℕ`, where `∫_{(0, n]} ‖V‖² dA` is the sum of the `‖V_i‖² (A_i - A_{i-1})`.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

namespace TauCeti.Examples.ControlTime

variable {Ω E : Type*} [NormedAddCommGroup E]

/-- The process equal to `1` before time `1` and to `1 + c` from time `1` on. -/
def jumpControl (c : ℝ≥0) (t : ℝ≥0) (_ : Ω) : ℝ := 1 + (Ici 1).indicator (fun _ ↦ (c : ℝ)) t

theorem jumpControl_of_lt {c t : ℝ≥0} (ht : t < 1) (ω : Ω) : jumpControl c t ω = 1 := by
  simp [jumpControl, ht]

theorem jumpControl_of_le {c t : ℝ≥0} (ht : 1 ≤ t) (ω : Ω) : jumpControl c t ω = 1 + c := by
  simp [jumpControl, ht]

theorem monotone_jumpControl (c : ℝ≥0) (ω : Ω) : Monotone (jumpControl c · ω) := by
  intro s t hst
  rcases lt_or_ge s 1 with hs | hs
  · rcases lt_or_ge t 1 with ht | ht
    · simp [jumpControl_of_lt hs, jumpControl_of_lt ht]
    · simp [jumpControl_of_lt hs, jumpControl_of_le ht]
  · simp [jumpControl_of_le hs, jumpControl_of_le (hs.trans hst)]

theorem isRightContinuous_jumpControl (c : ℝ≥0) (ω : Ω) :
    IsRightContinuous (jumpControl c · ω) := by
  intro t
  rcases lt_or_ge t 1 with ht | ht
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_
      (jumpControl_of_lt ht ω)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
      using jumpControl_of_lt hs ω
  · exact (continuousWithinAt_const (b := 1 + (c : ℝ))).congr
      (fun s hs ↦ jumpControl_of_le (ht.trans (le_of_lt hs)) ω) (jumpControl_of_le ht ω)

/-- All the levels `2 ≤ k ≤ 1 + c` are reached at the jump time `1`. -/
theorem controlTime_jumpControl {c : ℝ≥0} {k : ℕ} (hk : 2 ≤ k) (hkc : (k : ℝ≥0) ≤ 1 + c) (ω : Ω) :
    controlTime (jumpControl c) (0 : ℝ≥0 → Ω → E) k ω = (1 : ℝ≥0) := by
  have h_iff (t : ℝ≥0) : controlTime (jumpControl c) (0 : ℝ≥0 → Ω → E) k ω ≤ t ↔
      (k : ℝ≥0∞) ≤ ENNReal.ofReal (jumpControl c t ω) := by
    rw [controlTime_le_iff (monotone_jumpControl c ω) (isRightContinuous_jumpControl c ω)
      (by simp)]
    simp [controlBound_def]
  refine le_antisymm ((h_iff 1).2 ?_) (le_of_forall_lt fun s hs ↦ ?_)
  · rw [jumpControl_of_le le_rfl, ← NNReal.coe_one, ← NNReal.coe_add, ENNReal.ofReal_coe_nnreal]
    exact_mod_cast hkc
  · lift s to ℝ≥0 using hs.ne_top
    rw [← not_le, h_iff, jumpControl_of_lt (WithTop.coe_lt_coe.1 hs), ENNReal.ofReal_one, not_le]
    exact_mod_cast hk

/-- The control process is above the level `k` at `τ_k = 1`, by an arbitrary amount. -/
example {c : ℝ≥0} {k : ℕ} (hk : 2 ≤ k) (hkc : (k : ℝ≥0) < 1 + c) (ω : Ω) :
    controlTime (jumpControl c) (0 : ℝ≥0 → Ω → E) k ω = (1 : ℝ≥0) ∧
      (k : ℝ) < jumpControl c 1 ω := by
  refine ⟨controlTime_jumpControl hk hkc.le ω, ?_⟩
  rw [jumpControl_of_le le_rfl]
  exact_mod_cast hkc

/-- The Stieltjes measure of the control process has mass `c` on `(0, 1]`, carried by `{1}`. -/
example (c : ℝ≥0) (ω : Ω) :
    stieltjesMeasureOfMono (jumpControl c · ω) (Ioc 0 1) = c ∧
      stieltjesMeasureOfMono (jumpControl c · ω) (Ioo 0 1) = 0 := by
  have h (b : ℝ≥0) := (monotone_jumpControl c ω).stieltjesMeasureOfMono_Ioc
    (isRightContinuous_jumpControl c ω) 0 b
  refine ⟨by simp [h, jumpControl_of_lt, jumpControl_of_le], ?_⟩
  have h_eq : Ioo (0 : ℝ≥0) 1 = Iio 1 ∩ Ioi 0 := by
    ext
    simp [and_comm]
  rw [← setLIntegral_one, h_eq, (IsLowerSet.Iio 1).setLIntegral_inter_Ioi_eq_iSup]
  simp only [ENNReal.iSup_eq_zero, setLIntegral_one]
  intro b hb
  simp [h, jumpControl_of_lt hb, jumpControl_of_lt one_pos]

/-- On `ℕ`, the integral of `‖V‖²` against `dA` is a sum over the increments of `A`. -/
example {A : ℕ → Ω → ℝ} {V : ℕ → Ω → E} {ω : Ω} (hA : Monotone (A · ω)) (n : ℕ) :
    ∫⁻ s in Ioc ⊥ n, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) =
      ∑ i ∈ Finset.range n, ‖V (i + 1) ω‖ₑ ^ 2 * ENNReal.ofReal (A (i + 1) ω - A i ω) := by
  refine (sum_setLIntegral_Ioc_adjacent_intervals (a := id) monotone_id n).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h_eq : Ioc i (i + 1) = {i + 1} := by
    ext
    simp
    lia
  simp only [id, h_eq, lintegral_singleton]
  rw [hA.stieltjesMeasureOfMono_singleton_of_covBy continuous_of_discreteTopology.isRightContinuous
    (Order.covBy_add_one i)]

end TauCeti.Examples.ControlTime
