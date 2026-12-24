/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional
public import TauCeti.Probability.Process.SkorokhodSpace.Jump.Functional
import TauCeti.Probability.Process.SkorokhodSpace.Measurable

/-!
# Checks: the jump functional and continuous limits of càdlàg paths

These examples check the statements of `TauCeti.Probability.Process.SkorokhodSpace.Jump.Functional`
on the paths `1_{[a, ∞)}`:

* for `a > 0`, the jump functional of `1_{[a, ∞)}` is `e⁻ᵃ`, so the constant sequence at
  `1_{[1, ∞)}`, whose limit is not continuous, has jump functionals that do not tend to `0`;
* `x ↦ min (x 1) 1` preserves convergence in law to a limit with continuous paths, but not the J1
  convergence of `1_{[1 + 1 / (n + 1), ∞)}` to `1_{[1, ∞)}`, whose limit jumps at `1`.
-/

open Filter Function MeasureTheory Set TauCeti.Cadlag TauCeti.Examples.SkorokhodFiniteDimensional
open scoped NNReal Topology

public noncomputable section

namespace TauCeti.Examples.SkorokhodJumpFunctional

/-- For `a > 0`, the jump functional of `1_{[a, ∞)}` is `e⁻ᵃ`. -/
theorem jumpFunctional_unitStep {a : ℝ≥0} (ha : 0 < a) :
    (unitStep a).jumpFunctional = Real.exp (-a) := by
  have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ha⟩
  refine le_antisymm ?_ ?_
  · -- There is no jump before `a`, so `e⁻ᵀ` is an upper bound for every `T < a`.
    have hlim : Tendsto (fun T : ℝ≥0 ↦ Real.exp (-T)) (𝓝[<] a) (𝓝 (Real.exp (-a))) :=
      ((by fun_prop : Continuous fun T : ℝ≥0 ↦ Real.exp (-T)).tendsto a).mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    have hmax : (unitStep a).maxJump T = 0 :=
      maxJump_eq_zero_iff.2 fun t ht ↦ continuousAt_unitStep (ht.trans_lt hT).ne
    simpa [hmax] using (unitStep a).jumpFunctional_le_maxJump_add_exp_neg T
  · have hmax : 1 ≤ (unitStep a).maxJump a :=
      (jumpSize_unitStep_self ha).ge.trans ((unitStep a).le_maxJump le_rfl)
    simpa [hmax] using (unitStep a).exp_neg_mul_min_maxJump_le_jumpFunctional a

-- The constant sequence at `1_{[1, ∞)}` has jump functionals equal to `e⁻¹`.
example : (unitStep 1).jumpFunctional = Real.exp (-1) := by
  simpa using jumpFunctional_unitStep one_pos

-- These do not tend to `0` in law, because the limit `1_{[1, ∞)}` is not continuous.
example : ¬TendstoInDistribution (fun (_ : ℕ) (_ : Unit) ↦ (unitStep 1).jumpFunctional) atTop
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
  rw [← TendstoInDistribution.ae_continuous_iff_tendstoInDistribution_jumpFunctional
    (Z := fun _ : Unit ↦ unitStep 1) .const_const]
  simpa using fun h : Continuous (unitStep 1) ↦ not_continuousAt_unitStep one_pos h.continuousAt

-- The functional `x ↦ min (x 1) 1` preserves convergence in law to a limit with continuous paths.
example {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {X : ∀ n, Ω n → Cadlag ℝ} {Z : Ω' → Cadlag ℝ}
    (h : TendstoInDistribution X atTop Z μ μ') (hZ : ∀ᵐ ω ∂μ', Continuous (Z ω)) :
    TendstoInDistribution (fun n ω ↦ min (X n ω 1) 1) atTop (fun ω ↦ min (Z ω 1) 1) μ μ' :=
  h.cadlag_comp_of_ae_continuous (f := fun x ↦ min (x 1) 1) hZ
    (fun _ ↦ ((measurable_eval 1).min measurable_const).aemeasurable)
    fun _ _ hx hu ↦ (hu.tendsto_comp hx.continuousAt tendsto_const_nhds).min tendsto_const_nhds

-- Negative control: the same functional does not pass to the limit along the J1-convergent paths
-- `1_{[1 + 1 / (n + 1), ∞)}`, whose limit `1_{[1, ∞)}` is not continuous.
example : Tendsto (fun n : ℕ ↦ unitStep (1 + 1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (unitStep 1)) ∧
    ¬Tendsto (fun n : ℕ ↦ min (unitStep (1 + 1 / ((n : ℝ≥0) + 1)) 1) 1) atTop
      (𝓝 (min (unitStep 1 1) 1)) := by
  refine ⟨tendsto_unitStep one_pos, ?_⟩
  simp [unitStep_apply, tendsto_const_nhds_iff]

end TauCeti.Examples.SkorokhodJumpFunctional
