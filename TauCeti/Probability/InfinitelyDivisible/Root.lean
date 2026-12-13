/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import TauCeti.Probability.Distributions.CompoundPoisson.InfinitelyDivisible
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Roots of infinitely divisible laws and the compound Poisson approximation

Let `μ` be an infinitely divisible law on `ℝ` with distinguished logarithm
`ψ = distLog (charFun μ)`. A probability `n`-th root `ν` of `μ`, `n ≥ 1`, has characteristic
function `exp (ψ / n)` (`TauCeti.IsInfinitelyDivisible.charFun_root`), so it is unique. If
`ν n` is the `n`-th root of `μ` for every `n ≥ 1`, then `n (φ_{ν n}(t) - 1) = n (e^{ψ(t)/n} - 1)`
tends to `ψ(t)`, and `exp (n (φ_{ν n}(t) - 1))` tends to `φ_μ(t)`. The latter is the
characteristic function of the compound Poisson law with rate `n` and jump law `ν n`, that is,
with jump measure `n • ν n`, and Lévy's continuity theorem makes `μ` the weak limit of these
compound Poisson laws.

## Main results

* `TauCeti.IsInfinitelyDivisible.eq_of_iidSumLaw_eq`: an infinitely divisible law on `ℝ` has at
  most one probability `n`-th root, for every `n ≥ 1`.
* `TauCeti.IsInfinitelyDivisible.tendsto_mul_charFun_root_sub_one`: for the roots `ν n` of `μ`,
  `n (φ_{ν n}(t) - 1) → distLog (charFun μ) t`.
* `TauCeti.IsInfinitelyDivisible.tendstoLocallyUniformly_mul_charFun_root_sub_one`: the same
  convergence holds locally uniformly in `t`.
* `TauCeti.IsInfinitelyDivisible.tendsto_exp_charFun_root`: for the roots `ν n` of `μ`,
  `exp (n (φ_{ν n}(t) - 1)) → φ_μ(t)`.
* `TauCeti.IsInfinitelyDivisible.tendsto_compoundPoissonMeasure_root`: an infinitely divisible
  law on `ℝ` is the weak limit of the compound Poisson laws with rate `n` and jump law its
  `n`-th root.

## References

* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Theorems 16.5 and 16.6, p. 370.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, 2021, Corollary 7.4, p. 150.

The limits are the route of `CKMA/Probability/InfinitelyDivisible/CharRoot.lean`
(`charFun_convolutionRoot`) and `CKMA/Probability/InfinitelyDivisible/Existence.lean`
(`tendsto_natCast_mul_charFun_sub_one`) of B. Braams, `lean-CKMA`,
<https://github.com/bjbraams/lean-CKMA>, which works with convolution powers and its own
logarithm of the characteristic function.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Complex

open scoped NNReal

namespace TauCeti

open Probability

/-- **Uniqueness of roots.** An infinitely divisible law on `ℝ` has at most one probability
`n`-th root for every `n ≥ 1`. -/
theorem IsInfinitelyDivisible.eq_of_iidSumLaw_eq {μ ν ν' : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] {n : ℕ}
    (hn : 0 < n) (hν : iidSumLaw ν n = μ) (hν' : iidSumLaw ν' n = μ) : ν = ν' :=
  Measure.ext_of_charFun <| funext fun t ↦ by
    rw [hμ.charFun_root hn hν, hμ.charFun_root hn hν']

/-- If the probability law `ν n` on `ℝ` is an `n`-th root of `μ` for every `n ≥ 1`, so that `μ`
is infinitely divisible, then `n (φ_{ν n}(t) - 1)` tends to the distinguished logarithm of `φ_μ`
at `t`. -/
theorem IsInfinitelyDivisible.tendsto_mul_charFun_root_sub_one {μ : Measure ℝ}
    {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, 0 < n → iidSumLaw (ν n) n = μ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ n * (charFun (ν n) t - 1)) atTop (𝓝 (distLog (charFun μ) t)) := by
  have hμ := isInfinitelyDivisible_of_forall_iidSumLaw_eq hν
  obtain ⟨z, hz⟩ : ∃ z, distLog (charFun μ) t = z := ⟨_, rfl⟩
  rw [hz]
  -- The difference quotient of `s ↦ exp (z s)` at `0`, along `s = 1 / n`.
  have hslope : Tendsto (fun s : ℂ ↦ s⁻¹ • (cexp (z * (0 + s)) - cexp (z * 0))) (𝓝[≠] 0)
      (𝓝 (cexp (z * 0) * (z * 1))) :=
    ((hasDerivAt_id (0 : ℂ)).const_mul z).cexp.tendsto_slope_zero
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat,
      (eventually_gt_atTop 0).mono fun n hn ↦ inv_ne_zero (Nat.cast_ne_zero.2 hn.ne')⟩
  have hlim := hslope.comp hinv
  rw [mul_zero, Complex.exp_zero, one_mul, mul_one] at hlim
  refine hlim.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  simp only [Function.comp_apply, zero_add, inv_inv, smul_eq_mul, hμ.charFun_root hn (hν n hn),
    hz, div_eq_mul_inv]

/-- If the probability law `ν n` on `ℝ` is an `n`-th root of `μ` for every `n ≥ 1`, then
`n (φ_{ν n} - 1)` tends to the distinguished logarithm of `φ_μ` locally uniformly. -/
theorem IsInfinitelyDivisible.tendstoLocallyUniformly_mul_charFun_root_sub_one {μ : Measure ℝ}
    {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, 0 < n → iidSumLaw (ν n) n = μ) :
    TendstoLocallyUniformly (fun (n : ℕ) (t : ℝ) ↦ n * (charFun (ν n) t - 1))
      (distLog (charFun μ)) atTop := by
  have hμ := isInfinitelyDivisible_of_forall_iidSumLaw_eq hν
  have := hμ.isProbabilityMeasure
  set ψ := distLog (charFun μ)
  have hψ : Continuous ψ :=
    continuous_distLog continuous_charFun_of_opensMeasurableSpace (by simp) hμ.charFun_ne_zero
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- With `w = ψ / n`, the error is `n ‖e^w - 1 - w‖ ≤ n ‖w‖² ≤ M² / n` once `‖w‖ ≤ 1`.
  filter_upwards [eventually_gt_atTop ⌈max M 0⌉₊, eventually_gt_atTop ⌈max M 0 ^ 2 / ε⌉₊]
    with n hn1 hn2 x hx
  have hN : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hn1
  rw [hμ.charFun_root (by exact_mod_cast hN) (hν n (by exact_mod_cast hN)), dist_eq_norm,
    show ψ x - n * (cexp (ψ x / n) - 1) = -(n * (cexp (ψ x / n) - 1 - ψ x / n)) by
      field_simp [(by exact_mod_cast hN.ne' : (n : ℂ) ≠ 0)]; ring,
    norm_neg, norm_mul, Complex.norm_natCast]
  have hψx : ‖ψ x‖ ≤ max M 0 := (hM x hx).trans (le_max_left _ _)
  have hw : ‖ψ x / n‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one hN]
    exact hψx.trans (Nat.lt_of_ceil_lt hn1).le
  calc (n : ℝ) * ‖cexp (ψ x / n) - 1 - ψ x / n‖ ≤ n * ‖ψ x / n‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (norm_exp_sub_one_sub_id_le hw) hN.le
    _ = ‖ψ x‖ ^ 2 / n := by
        rw [norm_div, Complex.norm_natCast]
        field_simp
    _ ≤ max M 0 ^ 2 / n := by gcongr
    _ < ε := by
        rw [div_lt_iff₀ hN, mul_comm]
        exact (div_lt_iff₀ hε).1 (Nat.lt_of_ceil_lt hn2)

/-- **Compound Poisson approximation.** If the probability law `ν n` on `ℝ` is an `n`-th root of
`μ` for every `n ≥ 1`, so that `μ` is infinitely divisible, then `exp (n (φ_{ν n}(t) - 1))`
tends to `φ_μ(t)`. -/
theorem IsInfinitelyDivisible.tendsto_exp_charFun_root {μ : Measure ℝ}
    {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, 0 < n → iidSumLaw (ν n) n = μ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ cexp (n * (charFun (ν n) t - 1))) atTop (𝓝 (charFun μ t)) := by
  have hμ := isInfinitelyDivisible_of_forall_iidSumLaw_eq hν
  have := hμ.isProbabilityMeasure
  rw [← cexp_distLog continuous_charFun_of_opensMeasurableSpace (by simp) hμ.charFun_ne_zero t]
  exact (tendsto_mul_charFun_root_sub_one hν t).cexp

/-- **Compound Poisson approximation of laws.** If the probability law `ν n` on `ℝ` is an `n`-th
root of `μ` for every `n ≥ 1`, so that `μ` is infinitely divisible, then `μ` is the weak limit
of the compound Poisson laws with rate `n` and jump law `ν n`, that is, with jump measure
`n • ν n`. -/
theorem IsInfinitelyDivisible.tendsto_compoundPoissonMeasure_root {μ : ProbabilityMeasure ℝ}
    {ν : ℕ → ProbabilityMeasure ℝ} (hν : ∀ n, 0 < n → iidSumLaw (ν n : Measure ℝ) n = μ) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨compoundPoissonMeasure n (ν n : Measure ℝ), inferInstance⟩) atTop (𝓝 μ) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
  simpa only [ProbabilityMeasure.coe_mk, charFun_compoundPoissonMeasure, NNReal.coe_natCast,
    ofReal_natCast] using tendsto_exp_charFun_root hν t

end TauCeti
