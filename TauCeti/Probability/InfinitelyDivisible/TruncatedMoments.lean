/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.ScaledRoot
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation

/-!
# Truncated moments of rows of independent identically distributed variables

Let the sums of `k n → ∞` independent draws from laws `ρ n` on `ℝ` converge in distribution to a law
`ν` with Lévy–Khintchine triplet `T = (b, σ², Π)`. Away from the origin, `k n • ρ n → Π`
(`MeasureTheory.TendstoInDistribution.tendstoAwayFromZero_of_iid`). This file gives the two other
limits, those of the truncated moments of the rows, when `Π` does not charge `{|x| = 1}`:

* the drift: `k n E[Y n; |Y n| ≤ 1] → b`;
* the truncated second moment: `k n Var(Y n; |Y n| ≤ 1) → σ² + ∫_{|x| ≤ 1} x² dΠ`,

where `Y n` has law `ρ n`, and `E[Y; |Y| ≤ 1]` and `Var(Y; |Y| ≤ 1)` are the mean and the variance
of `Y 1{|Y| ≤ 1}`, which is `Real.truncate 1 Y`.

Both limits are stated for truncation after a shift `δ n → 0`: the variable `Y n + δ n` is truncated
instead of `Y n`, and `δ n` is subtracted from its truncated mean. The rows `ρ n` of a limit theorem
are often the centred laws of `(X - b n / k n) / a n`. With `δ n = b n / (k n a n)`, the shifted
variable is `Y n + δ n = X / a n`, and truncating it at `1` is truncating `X` at `|a n|`. No bound
on `k n δ n` is needed. This is why the second limit is stated for a variance:
`k n E[(Y n + δ n)²; |Y n + δ n| ≤ 1]` differs from its value at `δ n = 0` by about `k n δ n ²`,
which need not tend to `0`. The raw unshifted second moment `k n E[Y n²; |Y n| ≤ 1]` is treated.

The proof compares the sums with the compound Poisson laws with jump measures `k n • ρ n`. Their
triplets have drift `k n E[Y n; |Y n| ≤ 1]`, no Gaussian part, and truncated second moment
`k n E[Y n ²; |Y n| ≤ 1]`, and their exponents converge to that of `ν`
(`MeasureTheory.TendstoInDistribution.tendsto_exponent_compoundPoisson_of_iid`), so their drifts and
truncated second moments converge to those of `T`.

## Main results

* `MeasureTheory.Measure.truncVar_compoundPoisson`: the truncated second moment of a compound
  Poisson triplet is that of its jump measure.
* `MeasureTheory.TendstoInDistribution.tendsto_natCast_mul_integral_truncate_add_sub_of_iid`,
  `MeasureTheory.TendstoInDistribution.tendsto_natCast_mul_variance_truncate_add_of_iid`: the two
  limits above.
* `MeasureTheory.TendstoInDistribution.tendsto_natCast_mul_integral_truncate_sq_of_iid`: the raw
  truncated second moment `k n E[Y n²; |Y n| ≤ 1] → T.truncVar`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 7.7, p. 152.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, Addison-Wesley, 1954, §25.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

/-- The truncated second moment of the compound Poisson triplet with jump measure `l` is
`∫_{[-1, 1]} x² dl`. -/
@[simp]
theorem truncVar_compoundPoisson (l : Measure ℝ) [IsFiniteMeasure l] :
    (LevyTriplet.compoundPoisson l).truncVar = truncSecondMoment l 1 := by
  rw [LevyTriplet.truncVar_def, LevyTriplet.compoundPoisson_gaussVar, NNReal.coe_zero, zero_add,
    ← truncSecondMoment_def, LevyTriplet.compoundPoisson_levyMeasure, ← integral_sq_truncate,
    ← integral_sq_truncate]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [mem_singleton_iff.1 (notMem_compl_iff.1 hx)]

end MeasureTheory.Measure

namespace MeasureTheory.TendstoInDistribution

open Real

variable {ρ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ρ n)] {k : ℕ → ℕ} {ν : Measure ℝ}
  [IsProbabilityMeasure ν] {T : LevyTriplet} {δ : ℕ → ℝ}

private theorem integrable_truncate_add (μ : Measure ℝ) [IsFiniteMeasure μ] (d : ℝ) :
    Integrable (fun x ↦ truncate 1 (x + d)) μ :=
  memLp_one_iff_integrable.1 ((by fun_prop : AEMeasurable (· + d) μ).memLp_truncate_comp 1 1)

/-- The errors of truncating after the shift by `δ n` are negligible, even multiplied by `k n`. -/
private theorem tendsto_natCast_mul_integral_abs_truncate_add_sub
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop) (hT : HasLevyTriplet ν T)
    (h1 : T.levyMeasure {x | |x| = 1} = 0) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ k n * ∫ x, |truncate 1 (x + δ n) - (truncate 1 x + δ n)| ∂ρ n) atTop
      (𝓝 0) := by
  have := fun n ↦ (ρ n).smul_finite (ENNReal.natCast_ne_top (k n))
  simpa only [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul] using
    (hρ.tendstoAwayFromZero_of_iid hk hT).tendsto_integral_abs_truncate_add_sub
      (fun _ ↦ measure_ne_top _ _) h1 hδ

/-- **The drift from the rows.** Let the sums of `k n → ∞` independent draws from the laws `ρ n` on
`ℝ` converge in distribution to a law with triplet `T`, whose Lévy measure does not charge
`{|x| = 1}`, and let `δ n → 0`. If `Y n` has law `ρ n`, then
`k n (E[Y n + δ n; |Y n + δ n| ≤ 1] - δ n)` converges to the drift of `T`. The case `δ n = 0` is
`k n E[Y n; |Y n| ≤ 1] → T.drift`. -/
theorem tendsto_natCast_mul_integral_truncate_add_sub_of_iid
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop) (hT : HasLevyTriplet ν T)
    (h1 : T.levyMeasure {x | |x| = 1} = 0) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ k n * (∫ x, truncate 1 (x + δ n) ∂ρ n - δ n)) atTop (𝓝 T.drift) := by
  have hdrift := LevyTriplet.tendsto_drift_of_tendsto_exponent h1
    (hρ.tendsto_exponent_compoundPoisson_of_iid hk hT)
  simp only [LevyTriplet.compoundPoisson_drift, integral_smul_nnreal_measure, NNReal.smul_def,
    NNReal.coe_natCast, smul_eq_mul] at hdrift
  have herr := squeeze_zero_norm (fun n ↦ ?_)
    (hρ.tendsto_natCast_mul_integral_abs_truncate_add_sub hk hT h1 hδ)
    (f := fun n ↦ k n * ∫ x, (truncate 1 (x + δ n) - (truncate 1 x + δ n)) ∂ρ n)
  · refine (by simpa using hdrift.add herr : Tendsto _ _ (𝓝 T.drift)).congr fun n ↦ ?_
    have hU : Integrable (truncate 1) (ρ n) := by simpa using integrable_truncate_add (ρ n) 0
    have hUδ : Integrable (fun x ↦ truncate 1 x + δ n) (ρ n) := hU.add (integrable_const _)
    have h : ∫ x, (truncate 1 (x + δ n) - (truncate 1 x + δ n)) ∂ρ n =
        ∫ x, truncate 1 (x + δ n) ∂ρ n - (∫ x, truncate 1 x ∂ρ n + δ n) := by
      rw [integral_sub (integrable_truncate_add _ _) hUδ,
        integral_add hU (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [h]
    ring
  · rw [norm_mul, Real.norm_natCast]
    gcongr
    exact abs_integral_le_integral_abs

/-- **The raw truncated second moment from the rows.** If the sums of `k n → ∞` independent draws
from `ρ n` converge in distribution to a law with triplet `T` whose Lévy measure does not charge
`{|x| = 1}`, then `k n ∫ x, truncate 1 x ^ 2 ∂ρ n` tends to `T.truncVar`. -/
theorem tendsto_natCast_mul_integral_truncate_sq_of_iid
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop) (hT : HasLevyTriplet ν T)
    (h1 : T.levyMeasure {x | |x| = 1} = 0) :
    Tendsto (fun n ↦ k n * ∫ x, truncate 1 x ^ 2 ∂ρ n) atTop (𝓝 T.truncVar) := by
  have h := LevyTriplet.tendsto_truncVar_of_tendsto_exponent h1
    (hρ.tendsto_exponent_compoundPoisson_of_iid hk hT)
  simpa only [Measure.truncVar_compoundPoisson, ← Measure.integral_sq_truncate,
    integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_natCast, smul_eq_mul] using h

/-- **The truncated variance from the rows.** Let the sums of `k n → ∞` independent draws from the
laws `ρ n` on `ℝ` converge in distribution to a law with triplet `T`, whose Lévy measure does not
charge `{|x| = 1}`, and let `δ n → 0`. If `Y n` has law `ρ n`, then `k n` times the variance of
`(Y n + δ n) 1{|Y n + δ n| ≤ 1}` converges to the truncated second moment
`σ² + ∫_{|x| ≤ 1} x² dΠ(x)` of `T`. -/
theorem tendsto_natCast_mul_variance_truncate_add_of_iid
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop) (hT : HasLevyTriplet ν T)
    (h1 : T.levyMeasure {x | |x| = 1} = 0) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ k n * Var[fun x ↦ truncate 1 (x + δ n); ρ n]) atTop (𝓝 T.truncVar) := by
  -- `W n` is the truncation of `Y n + δ n`, recentred by `δ n`; it is close to that of `Y n`.
  let W (n : ℕ) (x : ℝ) : ℝ := truncate 1 (x + δ n) - δ n
  have hW (n : ℕ) : MemLp (W n) 2 (ρ n) :=
    ((by fun_prop : AEMeasurable (· + δ n) (ρ n)).memLp_truncate_comp 1 2).sub (memLp_const _)
  have hU (n : ℕ) : MemLp (truncate 1) 2 (ρ n) := aemeasurable_id.memLp_truncate_comp 1 2
  have hmean : Tendsto (fun n ↦ k n * ∫ x, W n x ∂ρ n) atTop (𝓝 T.drift) :=
    (hρ.tendsto_natCast_mul_integral_truncate_add_sub_of_iid hk hT h1 hδ).congr fun n ↦ by
      rw [integral_sub (integrable_truncate_add _ _) (integrable_const _), integral_const,
        probReal_univ, one_smul]
  have hsqU := hρ.tendsto_natCast_mul_integral_truncate_sq_of_iid hk hT h1
  -- The second moments of the two truncations differ by a negligible amount.
  have hsq : Tendsto (fun n ↦ k n * ∫ x, (W n x ^ 2 - truncate 1 x ^ 2) ∂ρ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using
      (hρ.tendsto_natCast_mul_integral_abs_truncate_add_sub hk hT h1 hδ).const_mul 3)
    filter_upwards [hδ.abs.eventually_le_const (by simp : |(0 : ℝ)| < 1)] with n hn
    rw [norm_mul, Real.norm_natCast, mul_left_comm]
    gcongr
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((((integrable_truncate_add _ _).sub (((hU n).integrable
      one_le_two).add (integrable_const _))).abs).const_mul 3) (.of_forall fun x ↦ ?_)
    have hsum : |W n x + truncate 1 x| ≤ 3 := by
      linarith [abs_add_le (W n x) (truncate 1 x), abs_sub (truncate 1 (x + δ n)) (δ n),
        abs_truncate_le zero_le_one (x + δ n), abs_truncate_le zero_le_one x]
    rw [sq_sub_sq, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, sub_sub, add_comm (δ n)]
    gcongr
  -- The square of the mean is negligible, because `k n` times the mean converges.
  have hmean0 : Tendsto (fun n ↦ ∫ x, W n x ∂ρ n) atTop (𝓝 0) := by
    refine (hmean.div_atTop (tendsto_natCast_atTop_atTop.comp hk)).congr' ?_
    filter_upwards [hk.eventually_ne_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)
  have h := (hsqU.add hsq).sub (hmean.mul hmean0)
  rw [add_zero, mul_zero, sub_zero] at h
  refine h.congr fun n ↦ ?_
  have hvar : Var[fun x ↦ truncate 1 (x + δ n); ρ n] = Var[W n; ρ n] :=
    (variance_sub_const (integrable_truncate_add _ _).aestronglyMeasurable _).symm
  rw [hvar, variance_eq_sub (hW n), integral_sub (hW n).integrable_sq (hU n).integrable_sq]
  simp only [Pi.pow_apply]
  ring

end MeasureTheory.TendstoInDistribution
