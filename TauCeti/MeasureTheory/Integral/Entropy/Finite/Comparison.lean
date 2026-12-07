/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Duality

import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing entropy under finite probability measures

The variational bound `MeasureTheory.Measure.entropy_le_integral_mul_log_sub` only requires
a nonnegative mean and a positive reference value. For nonnegative observables its integrand
is nonnegative. Comparing those integrals bounds entropy under two probability measures by
the largest singleton-mass ratio, assuming the first measure is absolutely continuous with
respect to the second.

This is the entropy comparison in Aldous and Fill, *Reversible Markov Chains and Random Walks
on Graphs*, Chapter 8, Lemma 8.38. It supplies the change of reference measure needed to compare
logarithmic Sobolev constants.
-/

public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Under absolute continuity, entropy of a nonnegative function under one finite probability
measure is at most its entropy under the second multiplied by the largest singleton-mass ratio.
Both measures may be supported on a proper subset of the state space. -/
theorem entropy_le_iSup_singleton_mass_ratio_mul_entropy (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν)
    {g : S → ℝ} (hg : ∀ x, 0 ≤ g x) :
    μ.entropy g ≤ (⨆ x, μ.real {x} / ν.real {x}) * ν.entropy g := by
  let := Fintype.ofFinite S
  let M := ⨆ x, μ.real {x} / ν.real {x}
  let m := ∫ x, g x ∂ν
  have hmass (x : S) : μ.real {x} ≤ M * ν.real {x} := by
    by_cases hx : ν {x} = 0
    · simp [measureReal_def, hx, hμν hx]
    · exact (div_le_iff₀ (ENNReal.toReal_pos hx (measure_ne_top _ _))).mp
      (le_ciSup (f := fun z => μ.real {z} / ν.real {z}) (Set.finite_range _).bddAbove x)
  by_cases hm : m = 0
  · have hzero : g =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hg) Integrable.of_finite).mp hm
    rw [entropy_congr_ae μ (hμν.ae_eq hzero), entropy_congr_ae ν hzero,
      entropy_zero, entropy_zero, mul_zero]
  · have hmpos : 0 < m := (integral_nonneg hg).lt_of_ne' hm
    have hgap (x : S) : 0 ≤ g x * (Real.log (g x) - Real.log m) - (g x - m) := by
      have h := Real.mul_log_sub_mul_log_ge hmpos (hg x)
      nlinarith
    have hle :
        (∫ x, g x * (Real.log (g x) - Real.log m) - (g x - m) ∂μ) ≤
          M * ∫ x, g x * (Real.log (g x) - Real.log m) - (g x - m) ∂ν := by
      exact μ.integral_le_mul_integral_of_measureReal_le ν Integrable.of_finite
        Integrable.of_finite (Filter.Eventually.of_forall hgap) hmass
    have heq : (∫ x, g x * (Real.log (g x) - Real.log m) - (g x - m) ∂ν) =
        ν.entropy g := by
      rw [ν.integral_mul_log_sub_eq_entropy_add Integrable.of_finite Integrable.of_finite m]
      dsimp only [m]
      ring
    exact (μ.entropy_le_integral_mul_log_sub (integral_nonneg hg)
      Integrable.of_finite Integrable.of_finite hmpos).trans (heq ▸ hle)

end MeasureTheory.Measure
