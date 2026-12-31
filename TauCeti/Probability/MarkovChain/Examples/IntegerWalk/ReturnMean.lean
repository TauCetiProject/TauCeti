/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Recurrence
public import TauCeti.Probability.MarkovChain.Occupation
public import TauCeti.Analysis.SpecificLimits.CentralBinomial
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Infinite mean return time of nearest-neighbor integer walks

Every nearest-neighbor integer walk `integerWalk p` (`p : unitInterval`) has infinite
extended mean first positive return time, with no symmetry assumption on `p`. For the
symmetric walk (`p = 1 / 2`), central binomial return probabilities tend to zero, so their
Cesàro averages vanish whereas the occupation strong law identifies their limit with the
reciprocal extended mean return time; a finite mean would give a positive reciprocal. For
every biased walk (`p ≠ 1 / 2`), including the deterministic endpoints `0` and `1`, the
walk is transient and therefore also has infinite mean return time.

By the occupation strong law, every such walk therefore spends a vanishing fraction of time at each
integer, almost surely and from every initial measure
(`TauCeti.Probability.integerWalk_ae_tendsto_visitCount_div`).

State classification consequences (null recurrence at `p = 1 / 2` and absence of positive
recurrent states for every `p`) follow in
`TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Classification`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §§1.6, 1.7, and 1.10.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace TauCeti.Probability

/-- Return probabilities of the symmetric integer walk tend to zero, including along
odd times, when they vanish identically. -/
theorem tendsto_integerWalk_pow_real_self (p : unitInterval) (hp : (p : ℝ) = 1 / 2)
    (x : ℤ) :
    Tendsto (fun n : ℕ => ((integerWalk p ^ n) x).real {x}) atTop (𝓝 0) := by
  have heven (n : ℕ) : ((integerWalk p ^ (2 * n)) x).real {x} =
      (n.centralBinom : ℝ) / 4 ^ n := by
    rw [measureReal_def, integerWalk_pow_even_apply_self]
    have hpow : ((2 * n).choose n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) ^ n =
        (n.centralBinom : ℝ) / 4 ^ n := by
      rw [hp, mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num,
        div_pow, one_pow, mul_one_div, Nat.centralBinom_eq_two_mul_choose]
    rw [hpow, ENNReal.toReal_ofReal (by positivity)]
  have hbound (n : ℕ) : ((integerWalk p ^ n) x).real {x} ≤
      ((n / 2).centralBinom : ℝ) / 4 ^ (n / 2) := by
    have hm := Nat.mod_lt n (by omega : 0 < 2)
    rcases (by omega : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1) with h | h
    · conv_lhs => rw [h]
      rw [heven]
    · conv_lhs => rw [h]
      simp only [measureReal_def, integerWalk_pow_odd_apply_self, ENNReal.toReal_zero]
      positivity
  exact squeeze_zero (fun _ => measureReal_nonneg) hbound
    (TauCeti.tendsto_centralBinom_div_four_pow.comp (Nat.tendsto_div_const_atTop (by omega)))

private theorem tendsto_integerWalk_integral_visitCount_div (p : unitInterval)
    (hp : (p : ℝ) = 1 / 2) (x : ℤ) :
    Tendsto (fun n : ℕ => ∫ ω, (visitCount (fun k => ω (k + 1)) x n : ℝ) / n
      ∂markovChainLaw (Measure.dirac x) (integerWalk p)) atTop (𝓝 0) := by
  simp_rw [integral_div, (integerWalk p).integral_visitCount_succ_markovChainLaw_dirac]
  simpa only [div_eq_inv_mul, Function.comp_apply] using
    ((tendsto_integerWalk_pow_real_self p hp x).comp (tendsto_add_atTop_nat 1)).cesaro

/-- The extended mean first positive return time of every nearest-neighbor integer walk is
infinite, for both symmetric and biased parameters (including the deterministic endpoints). -/
-- Simplify before the endpoint rules replace `integerWalk` by a deterministic kernel.
@[simp↓]
theorem integerWalk_meanReturnTime_eq_top (p : unitInterval) (x : ℤ) :
    (integerWalk p).meanReturnTime x = ∞ := by
  by_cases hp : (p : ℝ) = 1 / 2
  · by_contra hfinite
    have hpos : 0 < ((integerWalk p).meanReturnTime x)⁻¹.toReal :=
      ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hfinite)
        (ENNReal.inv_ne_top.mpr (ne_zero_of_lt (lt_of_lt_of_le zero_lt_one
          (Kernel.one_le_meanReturnTime (κ := integerWalk p) (x := x)))))
    have hLLN := (HasLaw.id (μ := markovChainLaw (Measure.dirac x) (integerWalk p)))
      |>.tendsto_integral_visitCount_div_markovChainLaw_dirac
    exact hpos.ne' (tendsto_nhds_unique hLLN (tendsto_integerWalk_integral_visitCount_div p hp x))
  · exact ((integerWalk_isTransient_iff p x).mpr hp).meanReturnTime_eq_top

/-- **The integer walks have zero occupation frequencies.** For every `p` and every initial measure,
almost surely, for every integer `y`, the fraction of the times before `n` spent at `y` tends to
`0`. -/
theorem integerWalk_ae_tendsto_visitCount_div (p : unitInterval) (ν : Measure ℤ) :
    ∀ᵐ ω ∂markovChainLaw ν (integerWalk p), ∀ y,
      Tendsto (fun n : ℕ => (visitCount ω y n : ℝ) / n) atTop (𝓝 0) := by
  refine ae_all_iff.2 fun y => ?_
  filter_upwards [Measure.ae_tendsto_visitCount_div_markovChainLaw ν (integerWalk p) y] with ω hω
  have hshift : (shift ℤ)^[1] ω = fun k => ω (k + 1) := by
    ext k
    simp [shift_apply]
  refine (tendsto_visitCount_shift_iterate_div_iff ω y 1 0).1 ?_
  rw [hshift]
  simpa using hω

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

/-- Every realization of any nearest-neighbor integer walk has infinite extended mean first
positive return. No symmetry assumption on `p` or topology on the sample space is required. -/
theorem lintegral_integerWalk_hittingAfter_eq_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ → ℤ}
    {p : unitInterval} {x : ℤ}
    (hX : HasLaw X (markovChainLaw (Measure.dirac x) (integerWalk p)) P) :
    (∫⁻ ω, ENat.toENNReal (Function.hittingAfter (X ω) {x} 1) ∂P) = ∞ := by
  have hτ : Measurable (fun ω : ℕ → ℤ ↦ Function.hittingAfter ω {x} 1) :=
    measurable_hittingAfter_coord (measurableSet_singleton x) 1
  have hm := (measurable_of_countable (fun t : WithTop ℕ => ENat.toENNReal t)).comp hτ
  exact (hX.lintegral_comp hm.aemeasurable).trans
    (by simpa only [Kernel.meanReturnTime_def, Function.comp_apply] using
      integerWalk_meanReturnTime_eq_top p x)

end ProbabilityTheory.HasLaw
