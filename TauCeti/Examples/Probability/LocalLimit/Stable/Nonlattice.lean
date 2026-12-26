/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.NormalAttraction
public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.LocalLimit.Stable.Nonlattice
public import TauCeti.Probability.LocalLimit.Stable.PassageTime
import TauCeti.Probability.CentralLimitTheorem.SlowVariation
import TauCeti.Probability.Distributions.Cauchy.CharFun
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Distributions.Levy.Support
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Examples for Stone's local limit theorem in a stable domain of attraction

* In the domain of normal attraction of a stable law with index `α`, the scale is `n ^ (1 / α)`.
* For standard Cauchy summands the scale is `n`, and `n · P(n ≤ Sₙ ≤ n + 1) → 1 / (2 π)`.
* For Pareto summands with `P(X > x) = x⁻²` for `x ≥ 1`, the variance is infinite, the limit is
  normal and the scale is `√(n log n)`.
* The nonlattice hypothesis cannot be dropped: the passage time `Tₙ` of the simple random walk to
  the level `n` is distributed as a sum of `n` independent copies of `T₁`, and `Tₙ / n²` converges
  in distribution to the Lévy law, but `Tₙ` never falls in `[n² + 1 / 4, n² + 3 / 4]`.
-/

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.LocalLimitStableNonlattice

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Normal attraction to a stable law.** If the characteristic function of a nonlattice law agrees
with that of `stableMeasure α β s m`, `s > 0`, up to `o(|t| ^ α)` at `0`, then the local limit
theorem holds with the norming constants `n ^ (1 / α)` and the centering constants of the stable
law. -/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hlattice : ¬ (P.map (X 0)).IsLatticeLaw)
    {α β m : ℝ} {s : ℝ≥0} (hs : 0 < s)
    (hφ : (fun t ↦ charFun (P.map (X 0)) t - charFun (stableMeasure α β s m) t)
      =o[𝓝 0] fun t ↦ |t| ^ α) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |(n : ℝ) ^ α⁻¹ * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * stablePDFReal α β s m ((x - stableCentering α β s m n) / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have := (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).2 inferInstance
  obtain ⟨hα, hβ⟩ := mem_Ioc_and_abs_le_one_of_isLittleO_sub_charFun_stableMeasure (by simp) hφ
  have := isProbabilityMeasure_stableMeasure hα hβ s m
  simp only [stablePDFReal_def]
  exact hindep.localLimit_stable_nonlattice hident hlattice
    ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity) (not_isDegenerate_stableMeasure hs m)
    (hindep.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure hident hφ) H

/-- **Cauchy summands.** For independent standard Cauchy variables, the probability that `Sₙ` falls
in `[n, n + 1]` is asymptotic to `1 / (2 π n)`; here `1 / (2 π)` is the standard Cauchy density at
`1`. -/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (cauchyMeasure 0 1) P) :
    Tendsto (fun n : ℕ ↦ n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc (n : ℝ) (n + 1)}) atTop
      (𝓝 (1 / (2 * Real.pi))) := by
  have := hindep.isProbabilityMeasure
  have hstable := isStableLawWithIndex_one_cauchyMeasure 0 one_ne_zero
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P := (hlaw i).identDistrib (hlaw 0)
  -- The standard Cauchy law is stable with index `1`, and it is attracted to itself.
  have hconv : TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - 0) / n) atTop
      id (fun _ ↦ P) (cauchyMeasure 0 1) := by
    have hcauchy := stableMeasure_one_zero 1 0
    have : IsProbabilityMeasure (stableMeasure 1 0 1 0) := hcauchy ▸ inferInstance
    simpa [hcauchy] using hindep.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure
      (α := 1) (β := 0) (s := 1) (m := 0) hident (by simp [(hlaw 0).map_eq, hcauchy])
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε ↦ ?_
  filter_upwards [hindep.localLimit_stable_nonlattice hident
    ((hlaw 0).map_eq ▸ hstable.isStableLaw.not_isLatticeLaw)
    ((eventually_gt_atTop 0).mono fun n hn ↦ Nat.cast_pos.2 hn) hstable.not_isDegenerate hconv 1 ε
    hε, eventually_ne_atTop 0] with n hn hn0
  have h₁ := hn n 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_zero, div_self (Nat.cast_ne_zero.2 hn0), one_mul, charFunDensity_cauchyMeasure,
    cauchyPDFReal_def'] at h₁
  rw [Metric.mem_closedBall, Real.dist_eq]
  convert h₁ using 3
  norm_num

/-- **Pareto summands of index two.** Let the `X i` be independent with `P(X i > x) = x⁻²` for
`x ≥ 1`. Their mean is `2` and their variance is infinite. The local limit theorem holds with the
standard normal density at the scale `√(n log n)`. -/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (paretoMeasure 1 2) P) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |√(n * Real.log n) * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * gaussianPDFReal 0 1 ((x - n * 2) / √(n * Real.log n))| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have := isProbabilityMeasure_paretoMeasure one_pos two_pos
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P := (hlaw i).identDistrib (hlaw 0)
  have hmean : P[X 0] = 2 := by
    rw [(hlaw 0).integral_paretoMeasure one_pos one_lt_two]
    norm_num
  -- A law with a density has no atoms, so it is not a lattice law.
  have hlattice : ¬ (paretoMeasure 1 2).IsLatticeLaw := by
    have : NullSingletonClass (paretoMeasure 1 2) := by
      rw [paretoMeasure_eq_withDensity_ofReal]
      infer_instance
    exact Measure.not_isLatticeLaw (IsProbabilityMeasure.ne_zero _)
  have htail : Tendsto (fun x : ℝ ↦ x ^ 2 * P.real {ω | x < |X 0 ω|}) atTop (𝓝 (1 : ℝ≥0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [(hlaw 0).measureReal_eq (p := fun y ↦ x < |y|)
      (isOpen_lt continuous_const continuous_abs).measurableSet,
      measureReal_paretoMeasure_lt_abs zero_le_one two_pos hx, Real.rpow_two]
    field_simp
    simp
  have hconv := hindep.tendstoInDistribution_gaussianReal_of_tendsto_sq_mul_tail hident htail
  rw [hmean] at hconv
  rw [← charFunDensity_gaussianReal]
  refine hindep.localLimit_stable_nonlattice hident ((hlaw 0).map_eq ▸ hlattice) ?_
    (isStableLawWithIndex_two_gaussianReal 0 one_ne_zero).not_isDegenerate hconv H
  filter_upwards [eventually_gt_atTop 1] with n hn
  have := Real.log_pos (Nat.one_lt_cast.2 hn)
  positivity

/-- **The nonlattice hypothesis is needed.** Let `Tₙ` be the first time at which the simple random
walk is at the level `n`. By
`TauCeti.Probability.IsSimpleRandomWalk.tendstoInDistribution_hittingAfter_div_sq`, `Tₙ / n²`
converges in distribution to the Lévy law, but the local approximation of `P(Tₙ ∈ [x, x + 1 / 2])`
fails at `x = n² + 1 / 4`: this probability is `0`, while `g(x / n²) → g(1) > 0`. The failure uses
only that `Tₙ` is an integer, so it is stated for every integer sequence `ξ` of steps. -/
example {ξ : ℕ → Ω → ℤ} :
    ¬ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |(n : ℝ) ^ 2 * P.real {ω |
          (((hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0).untopD 0 : ℕ) : ℝ) ∈ Icc x (x + 1 / 2)} -
        1 / 2 * levyPDFReal 0 1 (x / (n : ℝ) ^ 2)| ≤ ε := by
  intro H
  have hg : 0 < levyPDFReal 0 1 1 :=
    (levyPDFReal_nonneg 0 1 1).lt_of_ne' (mem_support.1 (by simp [support_levyPDFReal]))
  have hlim : Tendsto (fun n : ℕ ↦ levyPDFReal 0 1 (((n : ℝ) ^ 2 + 1 / 4) / (n : ℝ) ^ 2)) atTop
      (𝓝 (levyPDFReal 0 1 1)) := by
    refine ((continuous_levyPDFReal 0 1).tendsto 1).comp ?_
    simpa [comp_def, add_comm] using (tendsto_add_mul_div_add_mul_atTop_nhds (1 / 4 : ℝ) 0 1
      one_ne_zero).comp (tendsto_pow_atTop (α := ℕ) two_ne_zero)
  obtain ⟨n, hn, hgn⟩ :=
    ((H _ (div_pos hg four_pos)).and (hlim.eventually_const_lt (half_lt_self hg))).exists
  -- No integer lies in `[n² + 1 / 4, n² + 3 / 4]`.
  have hgap (k : ℕ) : (k : ℝ) ∉ Icc ((n : ℝ) ^ 2 + 1 / 4) ((n : ℝ) ^ 2 + 1 / 4 + 1 / 2) := by
    rintro ⟨h₁, h₂⟩
    have h₃ : ((n ^ 2 : ℕ) : ℝ) < k := by push_cast; linarith
    have h₄ : (k : ℝ) < ((n ^ 2 + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [Nat.cast_lt] at h₃ h₄
    lia
  have h₁ := hn ((n : ℝ) ^ 2 + 1 / 4)
  simp only [hgap, ofPred_false, measureReal_empty, mul_zero, zero_sub, abs_neg] at h₁
  linarith [(le_abs_self _).trans h₁]

end TauCeti.Examples.LocalLimitStableNonlattice
