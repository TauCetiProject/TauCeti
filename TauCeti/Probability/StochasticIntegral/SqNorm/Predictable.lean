/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
public import TauCeti.Probability.StochasticIntegral.SqNorm.Integral
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Process.SimpleProcess.NormalForm
import TauCeti.Probability.Process.SimpleProcess.Predictable
import TauCeti.Probability.Process.SimpleProcess.Stieltjes

/-!
# Predictability of the integral of a squared norm against a predictable process

For a simple process `V` and a predictable process `A` with nondecreasing right-continuous paths,
the process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` (`TauCeti.sqNormIntegral`) is predictable. Indeed `‖V‖²` is the
process of a real simple process, and `∫ ‖V‖² dA` is its elementary integral against `A`.

## Main statements

* `TauCeti.SimpleProcess.isStronglyPredictable_sqNormIntegral`

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.
-/

public section

open MeasureTheory

namespace TauCeti.SimpleProcess

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] {𝓕 : Filtration ι mΩ} {A : ι → Ω → ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a simple process `V` and a predictable process `A` with nondecreasing right-continuous
paths, the process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` is predictable: it is the elementary integral against
`A` of a real simple process with process `‖V‖²`. -/
theorem isStronglyPredictable_sqNormIntegral (V : SimpleProcess E 𝓕)
    (hA : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) :
    IsStronglyPredictable 𝓕 (sqNormIntegral A V) := by
  obtain ⟨W, hW⟩ := V.exists_coe_eq_comp (g := fun x ↦ ‖x‖ ^ 2) (by fun_prop) (by simp)
    fun D ↦ ⟨D ^ 2, fun x hx ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg x) hx 2⟩
  suffices h : sqNormIntegral A V = (W ●[ContinuousLinearMap.mul ℝ ℝ] A) from
    h ▸ W.isStronglyPredictable_integral hA
  ext t ω
  rw [W.integral_apply_eq_setIntegral_stieltjesMeasureOfMono (hA_mono ω) (hA_rc ω) t,
    sqNormIntegral_def, ← integral_norm_sq_eq_toReal_lintegral_enorm
      V.isStronglyPredictable.stronglyMeasurable_path.aestronglyMeasurable]
  simp [hW]

end TauCeti.SimpleProcess
