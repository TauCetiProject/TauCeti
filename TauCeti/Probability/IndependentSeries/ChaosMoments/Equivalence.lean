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
import TauCeti.MeasureTheory.Function.LpSeminorm.BoundedFamily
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

* convergence in probability implies convergence in every positive finite moment:
`memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw_of_tendstoInMeasure`
* convergence in one moment of positive order, finite or infinite, implies convergence in every
  positive finite moment:
  `memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw`
* `tfae_tendsto_partialSum_of_isUnitLaw_or_isStandardGaussianLaw`: the four equivalent conditions.
* `iSup_eLpNorm_partialSum_lt_top_of_isStandardGaussianLaw`: for a Gaussian law, almost surely
  bounded partial sums are bounded in every finite moment, even if they do not converge.

## Implementation notes

Almost sure convergence and convergence in probability are equivalent for all independent summands
by Lévy's theorem. The remaining step is from convergence in probability to moments. It follows
from a comparison of two moments of finite sums: of the first moment with each higher moment for a
unit law, `MeasureTheory.Measure.IsUnitLaw.momentBound_mul_div`, and of the second moment with each
even moment for a Gaussian law,
`ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_two_mul_pow_le_of_isStandardGaussianLaw`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorems 6.4.2–6.4.4, pp. 34–37.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum partialSum_apply aestronglyMeasurable_partialSum
  memLp_partialSum)
open scoped ENNReal NNReal Nat Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω} {ν : Measure 𝕜} {a : ℕ → Ω → 𝕜}
  {x : ℕ → E} {S : Ω → E}

/-- The even moments of finite sums with independent standard Gaussian coefficients are controlled
by their second moments. -/
private theorem eLpNorm_finsetSum_smul_le_of_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw) (x : ℕ → E) {k : ℕ} (hk : k ≠ 0)
    (s : Finset ℕ) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, a i ω • x i) (2 * k : ℕ) μ ≤
      ((2 * k - 1 : ℕ)‼ : ℝ≥0) * eLpNorm (fun ω ↦ ∑ i ∈ s, a i ω • x i) 2 μ := by
  have h : eLpNorm (fun ω ↦ ∑ i ∈ s, a i ω • x i) (2 * k : ℕ) μ ^ (2 * k) ≤
      (2 * k - 1 : ℕ)‼ * eLpNorm (fun ω ↦ ∑ i ∈ s, a i ω • x i) 2 μ ^ (2 * k) := by
    simpa only [← Finset.sum_coe_sort s, Finset.restrict_def] using
      (hi.restrict s).eLpNorm_sum_smul_two_mul_pow_le_of_isStandardGaussianLaw
        (fun i ↦ ha i) hν (fun i ↦ x i) k
  rw [← ENNReal.pow_le_pow_left_iff (mul_ne_zero two_ne_zero hk), mul_pow]
  refine h.trans ?_
  gcongr
  have h1 : (1 : ℝ≥0∞) ≤ ((2 * k - 1 : ℕ)‼ : ℝ≥0) := by
    exact_mod_cast Nat.doubleFactorial_pos _
  simpa using le_self_pow₀ h1 (mul_ne_zero two_ne_zero hk)

/-- **Almost surely bounded Gaussian partial sums are bounded in every finite moment.** Let the
coefficients `aᵢ` be independent with a common standard Gaussian law over `ℝ` or `ℂ`. If almost
every path of the partial sums of `∑ i, aᵢ xᵢ` is bounded, then the partial sums are bounded in
`Lᵖ` for every `p < ∞`. They need not converge. -/
theorem iSup_eLpNorm_partialSum_lt_top_of_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hb : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum (fun i ω ↦ a i ω • x i) n ω‖ ≤ M)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    (⨆ n, eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) p μ) < ∞ := by
  have := hi.isProbabilityMeasure
  have hle {k : ℕ} (hk : k ≠ 0) (n : ℕ) : eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n)
      (2 * k : ℕ) μ ≤ ((2 * k - 1 : ℕ)‼ : ℝ≥0) *
        eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) 2 μ := by
    simpa only [funext (partialSum_apply (fun i ω ↦ a i ω • x i) n)] using
      hi.eLpNorm_finsetSum_smul_le_of_isStandardGaussianLaw ha hν x hk (Finset.range n)
  -- The comparison of fourth and second moments bounds the second moments.
  have h2 : (⨆ n, eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) 2 μ) < ∞ :=
    iSup_eLpNorm_lt_top_of_eLpNorm_le_mul_of_ae_bounded (q := (2 * 2 : ℕ)) (by norm_num)
      (fun n ↦ memLp_partialSum fun i _ ↦
        ((ha i).memLp (hν.memLp_id (p := 2) ENNReal.ofNat_ne_top)).smul (memLp_top_const (x i)))
      (hle two_ne_zero) hb
  -- The even moments bound all the others.
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hp
  have hpk : p ≤ (2 * (k + 1) : ℕ) := hk.le.trans (by exact_mod_cast (by omega))
  refine (iSup_le fun n ↦ ?_).trans_lt
    (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := ((2 * (k + 1) - 1 : ℕ)‼ : ℝ≥0))) h2)
  refine (eLpNorm_le_eLpNorm_of_exponent_le hpk).trans ((hle k.succ_ne_zero n).trans ?_)
  gcongr
  exact le_iSup (fun n ↦ eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) 2 μ) n

/-- **From convergence in probability to convergence in every moment.** Let the coefficients `aᵢ`
be independent with a common law over `ℝ` or `ℂ` that is a unit law or a standard Gaussian law. If
the partial sums of `∑ i, aᵢ xᵢ` converge in probability to `S`, then for every `0 < p < ∞` the
limit `S` belongs to `Lᵖ` and the partial sums converge to it in `Lᵖ`. -/
theorem
  memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw_of_tendstoInMeasure
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw)
    (h : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) {p : ℝ≥0∞}
    (hp : p ≠ 0) (hp' : p ≠ ∞) :
    MemLp S p μ ∧ Tendsto
      (fun n ↦ eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n - S) p μ) atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  -- It suffices to prove the claim for one exponent `q ≥ p`.
  suffices hq : ∃ q, p ≤ q ∧ MemLp S q μ ∧ Tendsto
      (fun n ↦ eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n - S) q μ) atTop (𝓝 0) by
    obtain ⟨q, hpq, hS, ht⟩ := hq
    exact ⟨hS.mono_exponent hpq, MeasureTheory.tendsto_eLpNorm_zero_of_exponent_le hpq ht⟩
  rcases hν with hν | hν
  · have : IsProbabilityMeasure ν := (ha 0).isProbabilityMeasure_iff.1 inferInstance
    -- Compare the first moment with a moment of order larger than both `1` and `p`.
    have hr : 1 < p.toReal + 1 := lt_add_of_pos_left 1 (ENNReal.toReal_pos hp hp')
    exact ⟨.ofReal (p.toReal + 1),
      (ENNReal.le_ofReal_iff_toReal_le hp' (zero_le_one.trans hr.le)).2
        (le_add_of_nonneg_right zero_le_one),
      hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_momentBound_of_tendstoInMeasure ha
        (hν.memLp_id _) (hν.momentBound_mul_div le_rfl hr.le)
        (ENNReal.ofReal_pos.2 one_pos).ne'
        ((ENNReal.ofReal_lt_ofReal_iff (one_pos.trans hr)).2 hr) h⟩
  · -- Compare the second moment with an even moment of order larger than both `2` and `p`.
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hp'
    exact ⟨(2 * (k + 2) : ℕ), hk.le.trans (by exact_mod_cast (by omega)),
      h.memLp_and_tendsto_eLpNorm_partialSum_sub
        (fun i ↦ ((ha i).memLp (hν.memLp_id (p := 2) ENNReal.ofNat_ne_top)).smul
          (memLp_top_const (x i)))
        two_ne_zero (by exact_mod_cast (by omega : 2 < 2 * (k + 2))) _ fun n m ↦
          hi.eLpNorm_finsetSum_smul_le_of_isStandardGaussianLaw ha hν x (by omega)
            (Finset.Ico n m)⟩

/-- **From convergence in one moment to convergence in every moment.** Let the coefficients `aᵢ`
be independent with a common law over `ℝ` or `ℂ` that is a unit law or a standard Gaussian law. If
the partial sums of `∑ i, aᵢ xᵢ` converge to `S` in `Lᵖ` for some `0 < p ≤ ∞`, then for every
`0 < q < ∞` the limit `S` belongs to `Lᵠ` and the partial sums converge to it in `Lᵠ`. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw)
    {p q : ℝ≥0∞} (hp : p ≠ 0) (h : Tendsto
      (fun n ↦ eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n - S) p μ) atTop (𝓝 0))
    (hq : q ≠ 0) (hq' : q ≠ ∞) :
    MemLp S q μ ∧ Tendsto
      (fun n ↦ eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n - S) q μ) atTop (𝓝 0) :=
  memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw_of_tendstoInMeasure
    hi ha hν (tendstoInMeasure_of_tendsto_eLpNorm hp h) hq hq'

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
  tfae_have 2 → 4 := fun h _ hp hp' ↦
  memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw_of_tendstoInMeasure
    hi ha hν h hp hp'
  tfae_have 4 → 3 := fun h ↦ ⟨1, one_ne_zero, ENNReal.one_ne_top,
    (h 1 one_ne_zero ENNReal.one_ne_top).2⟩
  tfae_have 3 → 2 := fun ⟨_, hp, _, h⟩ ↦ tendstoInMeasure_of_tendsto_eLpNorm hp h
  tfae_finish

end ProbabilityTheory.iIndepFun
