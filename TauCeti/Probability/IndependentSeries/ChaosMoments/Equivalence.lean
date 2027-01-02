/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Tactic.TFAE
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.HasLaw
import TauCeti.Probability.IndependentSeries.ChaosMoments
import TauCeti.Probability.IndependentSeries.LevyEquivalence
import TauCeti.Probability.Process.JohnNirenberg.UnitSum
import TauCeti.Probability.RandomSums.Gaussian.ExpSquare

/-!
# Modes of convergence of sign, phase and Gaussian series

Let `aᵢ` be independent coefficients with a common law over `ℝ` or `ℂ`, which is a unit law (real
signs or uniform phases) or a standard Gaussian law, and let `xᵢ` be vectors in a normed space
over the same field. For the partial sums of `∑ i, aᵢ xᵢ` and a given random vector `S`, the
following are equivalent:

* the partial sums converge to `S` almost surely;
* they converge to `S` in probability;
* they converge to `S` in one positive finite moment;
* they converge to `S` in every positive finite moment, and `S` has all these moments.

The exponents include those below one, the space need not be complete, and no measurability of `S`
is assumed.

## Main results

In the namespace `ProbabilityTheory.iIndepFun`:

* convergence in probability implies convergence in every finite moment:
`memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw_of_tendstoInMeasure`
* convergence in one moment of positive order, finite or infinite, implies convergence in every
  finite moment:
  `memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw`
* `tfae_tendsto_partialSum_of_isUnitLaw_or_isStandardGaussianLaw`: the four equivalent conditions.
* `iSup_eLpNorm_partialSum_lt_top_of_isUnitLaw_or_isStandardGaussianLaw`: almost surely bounded
  partial sums are bounded in every finite moment, even if they do not converge.

## Implementation notes

Almost sure convergence and convergence in probability are equivalent for all independent summands
by Lévy's theorem. The remaining step is from convergence in probability to moments. It follows
from a comparison of the second moment of finite sums with each higher moment. For a unit law the
multiplier is `MeasureTheory.Measure.IsUnitLaw.momentBound_mul_div`. For a Gaussian law
`MeasureTheory.Measure.IsStandardGaussianLaw.momentBound_two_mul` gives the even moments, which
bound all others.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorems 6.4.2–6.4.4, pp. 34–37.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum aestronglyMeasurable_partialSum)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω} {ν : Measure 𝕜} {a : ℕ → Ω → 𝕜}
  {x : ℕ → E} {S : Ω → E}

/-- A unit law or a standard Gaussian law has a multiplier from the second moment to every finite
moment. -/
private theorem exists_momentBound_two [IsProbabilityMeasure ν]
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    ∃ K : ℝ≥0, TauCeti.MomentBound ν E q 2 K := by
  rcases hν with hν | hν
  · exact ⟨_, (hν.momentBound_mul_div one_le_two (le_max_left 2 q.toReal)).mono_exponent
      ((ENNReal.le_ofReal_iff_toReal_le hq (by positivity)).2 (le_max_right _ _)) (by simp)⟩
  · obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hq
    exact ⟨_, (hν.momentBound_two_mul k).mono_exponent
      (hk.le.trans (by exact_mod_cast (by omega : k ≤ 2 * k))) le_rfl⟩

/-- **Almost surely bounded partial sums are bounded in every finite moment.** Let the coefficients
`aᵢ` be independent with a common law over `ℝ` or `ℂ` that is a unit law or a standard Gaussian law.
If almost every path of the partial sums of `∑ i, aᵢ xᵢ` is bounded, then the partial sums are
bounded in `Lᵖ` for every `p < ∞`. They need not converge. -/
theorem iSup_eLpNorm_partialSum_lt_top_of_isUnitLaw_or_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw)
    (hb : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum (fun i ω ↦ a i ω • x i) n ω‖ ≤ M)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    (⨆ n, eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) p μ) < ∞ := by
  have := hi.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (ha 0).isProbabilityMeasure_iff.1 inferInstance
  -- Compare the second moment with the moment of order `p + 3`, which is larger than `2` and `p`.
  obtain ⟨K, hK⟩ := exists_momentBound_two (E := E) (q := p + 3) hν (by finiteness)
  refine (iSup_mono fun n ↦ eLpNorm_le_eLpNorm_of_exponent_le le_self_add).trans_lt
    (hi.iSup_eLpNorm_partialSum_lt_top_of_momentBound_of_ae_bounded ha ?_ hK ?_ hb)
  · exact hν.elim (·.memLp_id 2) (·.memLp_id ENNReal.ofNat_ne_top)
  · exact (by norm_num : (2 : ℝ≥0∞) < 3).trans_le le_add_self

/-- **From convergence in probability to convergence in every moment.** Let the coefficients `aᵢ`
be independent with a common law over `ℝ` or `ℂ` that is a unit law or a standard Gaussian law. If
the partial sums of `∑ i, aᵢ xᵢ` converge in probability to `S`, then for every `p < ∞` the limit
`S` belongs to `Lᵖ` and the partial sums converge to it in `Lᵖ`. -/
theorem
  memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw_of_tendstoInMeasure
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw)
    (h : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp S p μ ∧ Tendsto
      (fun n ↦ eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n - S) p μ) atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (ha 0).isProbabilityMeasure_iff.1 inferInstance
  -- Compare the second moment with the moment of order `p + 3`, which is larger than `2` and `p`.
  obtain ⟨K, hK⟩ := exists_momentBound_two (E := E) (q := p + 3) hν (by finiteness)
  obtain ⟨hS, ht⟩ := hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_momentBound_of_tendstoInMeasure
    ha (hν.elim (·.memLp_id 2) (·.memLp_id ENNReal.ofNat_ne_top)) hK two_ne_zero
    ((by norm_num : (2 : ℝ≥0∞) < 3).trans_le le_add_self) h
  exact ⟨hS.mono_exponent le_self_add,
    MeasureTheory.tendsto_eLpNorm_zero_of_exponent_le le_self_add ht⟩

/-- **From convergence in one moment to convergence in every moment.** Let the coefficients `aᵢ`
be independent with a common law over `ℝ` or `ℂ` that is a unit law or a standard Gaussian law. If
the partial sums of `∑ i, aᵢ xᵢ` converge to `S` in `Lᵖ` for some `0 < p ≤ ∞`, then for every
`q < ∞` the limit `S` belongs to `Lᵠ` and the partial sums converge to it in `Lᵠ`. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw)
    {p q : ℝ≥0∞} (hp : p ≠ 0) (h : Tendsto
      (fun n ↦ eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n - S) p μ) atTop (𝓝 0))
    (hq : q ≠ ∞) :
    MemLp S q μ ∧ Tendsto
      (fun n ↦ eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n - S) q μ) atTop (𝓝 0) :=
  memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw_of_tendstoInMeasure
    hi ha hν (tendstoInMeasure_of_tendsto_eLpNorm hp h) hq

/-- **Modes of convergence of a sign, phase or Gaussian series.** Let the coefficients `aᵢ` be
independent with a common law over `ℝ` or `ℂ` that is a unit law or a standard Gaussian law. For
the partial sums of `∑ i, aᵢ xᵢ`, the following are equivalent: convergence to `S` almost surely,
in probability, in `Lᵖ` for some `0 < p < ∞`, and in `Lᵖ` for all `0 < p < ∞`. In this case `S`
belongs to all these spaces `Lᵖ`. -/
theorem tfae_tendsto_partialSum_of_isUnitLaw_or_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (x : ℕ → E)
    (S : Ω → E) :
    List.TFAE [
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum (fun i ω ↦ a i ω • x i) n ω) atTop (𝓝 (S ω)),
      TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S,
      ∃ p : ℝ≥0∞, p ≠ 0 ∧ p ≠ ∞ ∧ Tendsto
        (fun n ↦ eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n - S) p μ) atTop (𝓝 0),
      ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ∞ → MemLp S p μ ∧ Tendsto
        (fun n ↦ eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n - S) p μ) atTop (𝓝 0)] := by
  have := hi.isProbabilityMeasure
  have hm (i : ℕ) := (ha i).aestronglyMeasurable_smul_const (x i)
  tfae_have 1 → 2 := tendstoInMeasure_of_tendsto_ae fun n ↦
    aestronglyMeasurable_partialSum fun i _ ↦ hm i
  tfae_have 2 → 1 := by
    borelize E
    exact (hi.comp (fun i z ↦ z • x i) fun i ↦ by fun_prop)
      |>.ae_tendsto_partialSum_of_tendstoInMeasure_of_aestronglyMeasurable hm
  tfae_have 2 → 4 := fun h _ _ hp ↦
  memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw_of_tendstoInMeasure
    hi ha hν h hp
  tfae_have 4 → 3 := fun h ↦ ⟨1, one_ne_zero, ENNReal.one_ne_top,
    (h 1 one_ne_zero ENNReal.one_ne_top).2⟩
  tfae_have 3 → 2 := fun ⟨_, hp, _, h⟩ ↦ tendstoInMeasure_of_tendsto_eLpNorm hp h
  tfae_finish

end ProbabilityTheory.iIndepFun
