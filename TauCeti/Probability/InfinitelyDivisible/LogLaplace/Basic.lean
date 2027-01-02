/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.InfinitelyDivisible.LaplaceExponent
public import TauCeti.Analysis.SpecialFunctions.Exp.ExpNegRemainder
import TauCeti.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.InfinitelyDivisible.Convergence
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.InfinitelyDivisible.Poisson
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Interior

/-!
# The Laplace exponent of an infinitely divisible law

The Laplace exponent of a measure `μ` on `ℝ` is `ψ_μ(s) = log ∫ e^{-s x} μ(dx)` (`logLaplace`),
Mathlib's cumulant-generating function `cgf id μ (-s)`. For a Lévy–Khintchine triplet
`T = (b, σ², ν)` define

`ψ_T(s) = -b s + σ² s² / 2 + ∫ (e^{-s x} - 1 + s x 1_{|x| ≤ 1}) ν(dx)` (`tripletLogLaplace`).

If `ν` is carried by `[0, ∞)`, so that the law `μ` with triplet `T` has no negative jumps, then for
every `s ≥ 0` the integrand is bounded by `(s² + 1) min 1 x²`, the exponential `e^{-s x}` is
`μ`-integrable, and `ψ_μ(s) = ψ_T(s)`. Formally, `ψ_T(s)` is the Lévy–Khintchine exponent of `T`
at the imaginary frequency `i s`. It is the Laplace exponent on which the fluctuation theory of
spectrally positive Lévy processes rests.

More generally, `∫ e^{-s x} μ(dx) = exp ψ_T(s)` for every real `s` and every Lévy measure for which
the integrand at `s` is integrable (`TauCeti.HasLevyTriplet.mgf_id_neg_of_integrable`). The jumps
larger than `1` split off as a compound Poisson law, whose transform is computed directly. For the
law of the remaining jumps the integrand is integrable at every rate.

If the integrand is integrable at `s` and at `2 s`, the proof approximates `T` by the triplets `T_k`
whose Lévy measures are the restrictions of `ν` to `{x | (k + 1)⁻¹ ≤ |x|}`. These are finite, so the
law with triplet `T_k` is a Gaussian law convolved with a compound Poisson law, and its Laplace
transform is `exp ψ_{T_k}` by direct computation. The laws converge weakly to `μ` by Lévy's
continuity theorem, and the transforms at `2 s` are bounded uniformly in `k`, which is enough
to pass the unbounded integrand `e^{-s x}` to the limit
(`TauCeti.tendsto_lintegral_ofReal_exp_mul_of_bound`, which rests on
`TauCeti.tendsto_lintegral_of_rpow_bound`). This limit passage adapts the one for totally skewed
stable laws in `TauCeti.Probability.tendsto_mgf_stableCompensatedPoissonMeasure_invTwoPow`.

Without the sign condition on `ν` the integrand need not be integrable: for `C` compound
Poisson with exponential jumps of mean `1`, the law of `1 - C` has `∫ e^{-s x} μ(dx) = ∞` for every
`s ≥ 1`.

## Main definitions

* `TauCeti.logLaplace μ s`: the Laplace exponent `log ∫ e^{-s x} μ(dx)`.
* `TauCeti.levyLaplaceIntegrand s x`: the integrand `e^{-s x} - 1 + s x 1_{|x| ≤ 1}`.
* `TauCeti.tripletLogLaplace T s`: the Laplace exponent `ψ_T(s)` of a triplet.

## Main results

* `TauCeti.Measure.ext_of_eqOn_logLaplace`: a nonzero measure that integrates `e^{-s x}` for every
  `s > 0` is determined by its Laplace exponent on `(0, ∞)`.
* `TauCeti.LevyTriplet.integrable_levyLaplaceIntegrand`: the integrand is `ν`-integrable for
  `s ≥ 0` when `ν` is carried by `[0, ∞)`.
* `TauCeti.LevyTriplet.integrableOn_levyLaplaceIntegrand_Icc`: the integrand is `ν`-integrable over
  `[-1, 1]` for every real `s`.
* `TauCeti.LevyTriplet.integrable_levyLaplaceIntegrand_iff`: the integrand at `s` is `ν`-integrable
  if and only if `∫_{|x| > 1} e^{-s x} dν < ∞`.
* `TauCeti.tripletLogLaplace_smul`: `ψ_{c • T} = c ψ_T`.
* `TauCeti.tripletLogLaplace_add`: `ψ_{T + S}(s) = ψ_T(s) + ψ_S(s)` if the Laplace integrand at `s`
  is integrable for both Lévy measures.
* `TauCeti.tripletLogLaplace_eq_of_integrable_exp_sub_one`: the form of `ψ_T(s)` for a Lévy measure
  that integrates `e^{-s x} - 1`, with the truncation term integrated separately.
* `TauCeti.tripletLogLaplace_eq_of_integrable_min_one`: for a Lévy measure carried by `[0, ∞)`
  that integrates `min 1 x`, `ψ_T(s) = σ² s² / 2 - Φ_T(s)` for `s ≥ 0`, where `Φ_T` is the
  subordinator Laplace exponent `TauCeti.laplaceExponent`.
* `TauCeti.HasLevyTriplet.mgf_id_neg_of_integrable`: `∫ e^{-s x} μ(dx) = exp ψ_T(s)` for every real
  `s` and every Lévy measure such that the Laplace integrand at `s` is `ν`-integrable.
* `TauCeti.HasLevyTriplet.integrable_exp_neg_mul_of_integrable`: for every real `s` and every Lévy
  measure, `e^{-s x}` is `μ`-integrable if the Laplace integrand at `s` is `ν`-integrable.
* `TauCeti.HasLevyTriplet.integrable_exp_neg_mul`: if `ν` is carried by `[0, ∞)`, then `e^{-s x}` is
  `μ`-integrable for `s ≥ 0`.
* `TauCeti.HasLevyTriplet.logLaplace_eq_of_integrable`: `ψ_μ(s) = ψ_T(s)` for every real `s` and
  every Lévy measure such that the Laplace integrand at `s` is `ν`-integrable.
* `TauCeti.HasLevyTriplet.mgf_id_neg`, `TauCeti.HasLevyTriplet.logLaplace_eq`: if `ν` is carried by
  `[0, ∞)`, then `∫ e^{-s x} μ(dx) = exp ψ_T(s)` and `ψ_μ(s) = ψ_T(s)` for `s ≥ 0`.
* `TauCeti.expNegRemainder_eq_levyLaplaceIntegrand_add`,
  `TauCeti.LevyTriplet.integral_expNegRemainder_eq`: the `Real.expNegRemainder` integral identity.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, 2nd ed., Springer, 2014,
  §8.1, (8.1)–(8.2), pp. 231–232 (for the dual process `-X`, with truncation `1_{|x| < 1}`).
* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, §VII.1.
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, Theorem 25.17.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

variable {μ : Measure ℝ} {T : LevyTriplet} {s : ℝ}

/-- The **Laplace exponent** `ψ_μ(s) = log ∫ e^{-s x} μ(dx)` of a measure `μ` on `ℝ`. It is
Mathlib's cumulant-generating function at `-s`, so it takes the junk value `0` when `e^{-s x}` is
not `μ`-integrable. The sign convention is that of a process without negative jumps: Kyprianou and
Bertoin write the same function as `log E e^{s Y}` for the dual process `Y = -X`. -/
def logLaplace (μ : Measure ℝ) (s : ℝ) : ℝ :=
  cgf id μ (-s)

/-- Unfolding `logLaplace`. -/
theorem logLaplace_def (μ : Measure ℝ) (s : ℝ) : logLaplace μ s = cgf id μ (-s) :=
  (rfl)

/-- The Laplace exponent is the logarithm of the moment-generating function at `-s`. -/
theorem logLaplace_eq_log_mgf (μ : Measure ℝ) (s : ℝ) :
    logLaplace μ s = Real.log (mgf id μ (-s)) := by
  rw [logLaplace_def, cgf]

/-- The Laplace exponent of a probability measure vanishes at `0`. -/
@[simp]
theorem logLaplace_zero (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] : logLaplace μ 0 = 0 := by
  rw [logLaplace_def, neg_zero, cgf_zero]

/-- **A measure on `ℝ` is determined by its Laplace exponent on `(0, ∞)`.** If two nonzero measures
integrate `e^{-s x}` for every `s > 0` and their Laplace exponents agree on `(0, ∞)`, then they are
equal. Neither measure is assumed finite. -/
theorem Measure.ext_of_eqOn_logLaplace {μ ν : Measure ℝ} [NeZero μ] [NeZero ν]
    (hμ : ∀ s, 0 < s → Integrable (fun x ↦ Real.exp (-s * x)) μ)
    (hν : ∀ s, 0 < s → Integrable (fun x ↦ Real.exp (-s * x)) ν)
    (h : EqOn (logLaplace μ) (logLaplace ν) (Ioi 0)) : μ = ν := by
  have hint (ρ : Measure ℝ) (hρ : ∀ s, 0 < s → Integrable (fun x ↦ Real.exp (-s * x)) ρ) {t : ℝ}
      (ht : t < 0) : Integrable (fun x ↦ Real.exp (t * id x)) ρ := by
    simpa using hρ (-t) (neg_pos.2 ht)
  refine Measure.ext_of_mgf_of_mem_interior (c := -1)
    (interior_maximal (fun _ ht ↦ hint μ hμ ht) isOpen_Iio (by norm_num)) ?_
  filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
  have hlog := h (neg_pos.2 ht)
  rw [logLaplace_eq_log_mgf, logLaplace_eq_log_mgf, neg_neg] at hlog
  exact Real.log_injOn_pos (mgf_pos' (NeZero.ne μ) (hint μ hμ ht))
    (mgf_pos' (NeZero.ne ν) (hint ν hν ht)) hlog

/-- The integrand `e^{-s x} - 1 + s x 1_{|x| ≤ 1}` of the Laplace exponent of a triplet, the
Lévy–Khintchine integrand at the imaginary frequency `i s`. -/
def levyLaplaceIntegrand (s x : ℝ) : ℝ :=
  Real.exp (-s * x) - 1 + s * Real.truncate 1 x

/-- Unfolding `levyLaplaceIntegrand`. -/
theorem levyLaplaceIntegrand_def (s x : ℝ) :
    levyLaplaceIntegrand s x = Real.exp (-s * x) - 1 + s * Real.truncate 1 x :=
  (rfl)

/-- The Laplace integrand is measurable in the jump size. -/
@[fun_prop]
theorem measurable_levyLaplaceIntegrand (s : ℝ) : Measurable (levyLaplaceIntegrand s) := by
  unfold levyLaplaceIntegrand
  have := Real.measurable_truncate 1
  fun_prop

/-- For `s ≥ 0` and a nonnegative jump size `x`, the absolute value of the Laplace integrand is at
most `(s² + 1) min 1 x²`. -/
theorem abs_levyLaplaceIntegrand_le {x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    |levyLaplaceIntegrand s x| ≤ (s ^ 2 + 1) * min 1 (x ^ 2) := by
  -- For `x ≤ 1`, `0 ≤ e^{-y} - 1 + y ≤ y²` with `y = s x`; for `x > 1` the integrand is
  -- `e^{-s x} - 1`, which lies in `[-1, 0]`.
  have hsx : 0 ≤ s * x := mul_nonneg hs hx
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [levyLaplaceIntegrand_def, Real.truncate_of_abs_le (by rwa [abs_of_nonneg hx]),
      min_eq_right (by nlinarith)]
    have hlow : 0 ≤ Real.exp (-s * x) - 1 + s * x := by
      linarith [Real.add_one_le_exp (-s * x)]
    have hup : Real.exp (-s * x) - 1 + s * x ≤ (s * x) ^ 2 := by
      rcases le_or_gt (s * x) 1 with hle | hgt
      · have h := Real.abs_exp_sub_one_sub_id_le (x := -s * x)
          (by rw [neg_mul, abs_neg, abs_of_nonneg hsx]; exact hle)
        rw [abs_le] at h
        nlinarith [h.2]
      · nlinarith [Real.exp_le_one_iff.2 (by nlinarith : -s * x ≤ 0)]
    rw [abs_of_nonneg hlow]
    nlinarith [sq_nonneg s, sq_nonneg x]
  · rw [levyLaplaceIntegrand_def, Real.truncate_of_lt_abs (by rwa [abs_of_nonneg hx]),
      min_eq_left (by nlinarith), mul_zero, add_zero, mul_one]
    have hle : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    rw [abs_le]
    constructor <;> nlinarith [Real.exp_pos (-s * x), sq_nonneg s]

/-- The Laplace integrand vanishes at the rate `0`. -/
@[simp]
theorem levyLaplaceIntegrand_zero_left (x : ℝ) : levyLaplaceIntegrand 0 x = 0 := by
  simp [levyLaplaceIntegrand_def]

/-- The Laplace integrand vanishes at jump size `0`. -/
@[simp]
theorem levyLaplaceIntegrand_zero_right (s : ℝ) : levyLaplaceIntegrand s 0 = 0 := by
  simp [levyLaplaceIntegrand_def]

namespace LevyTriplet

/-- If the Lévy measure of `T` is carried by `[0, ∞)`, then for every `s ≥ 0` the Laplace
integrand is integrable against it, being dominated by `(s² + 1) min 1 x²`. -/
theorem integrable_levyLaplaceIntegrand (T : LevyTriplet) (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x)
    (hs : 0 ≤ s) : Integrable (levyLaplaceIntegrand s) T.levyMeasure :=
  (T.integrable_min_one_sq.const_mul (s ^ 2 + 1)).mono' (by fun_prop)
    (hν.mono fun _ hx ↦ by
      rw [Real.norm_eq_abs]
      exact abs_levyLaplaceIntegrand_le hs hx)

/-- The Laplace integrand is integrable over the jumps of size at most `1`, for every real `s` and
every Lévy measure: there it is bounded by `s² e^{|s|} x² / 2`. -/
theorem integrableOn_levyLaplaceIntegrand_Icc (T : LevyTriplet) (s : ℝ) :
    IntegrableOn (levyLaplaceIntegrand s) (Icc (-1) 1) T.levyMeasure := by
  refine (((integrable_indicator_iff measurableSet_Icc).1 T.integrable_indicator_sq).const_mul
    (s ^ 2 / 2 * Real.exp |s|)).mono' (by fun_prop)
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx ↦ ?_))
  have hx1 : |x| ≤ 1 := abs_le.2 hx
  have h := TauCeti.norm_exp_sub_one_sub_id_le (-s * x)
  rw [← Real.exp_eq_exp_ℝ, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_mul, abs_neg] at h
  rw [Real.norm_eq_abs, levyLaplaceIntegrand_def, Real.truncate_of_abs_le hx1]
  calc |Real.exp (-s * x) - 1 + s * x| = |Real.exp (-s * x) - 1 - -s * x| := by ring_nf
    _ ≤ (-s * x) ^ 2 / 2 * Real.exp (|s| * |x|) := h
    _ ≤ (-s * x) ^ 2 / 2 * Real.exp |s| := by
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg s) hx1
    _ = s ^ 2 / 2 * Real.exp |s| * x ^ 2 := by ring

/-- The Laplace integrand at `s` is integrable against a Lévy measure `ν` if and only if
`∫_{|x| > 1} e^{-s x} dν < ∞`, for every real `s`. -/
theorem integrable_levyLaplaceIntegrand_iff (T : LevyTriplet) (s : ℝ) :
    Integrable (levyLaplaceIntegrand s) T.levyMeasure ↔
      IntegrableOn (fun x ↦ Real.exp (-s * x)) (Icc (-1) 1)ᶜ T.levyMeasure := by
  have := T.isFiniteMeasure_restrict_compl_Icc one_pos
  rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1), integrableOn_union,
    and_iff_right (T.integrableOn_levyLaplaceIntegrand_Icc s)]
  -- Beyond `[-1, 1]` the integrand is `e^{-s x} - 1`, and `ν` is finite there.
  refine (integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Icc.compl).trans
    (integrable_add_const_iff (c := (-1 : ℝ)))
  rw [levyLaplaceIntegrand_def, Real.truncate_of_lt_abs (mem_compl_Icc_neg_self_iff.1 hx), mul_zero,
    add_zero, sub_eq_add_neg]

end LevyTriplet

/-- The **Laplace exponent of a triplet** `T = (b, σ², ν)`,
`ψ_T(s) = -b s + σ² s² / 2 + ∫ (e^{-s x} - 1 + s x 1_{|x| ≤ 1}) ν(dx)`. It is the Laplace
exponent of the law with triplet `T` for `s ≥ 0` when `ν` is carried by `[0, ∞)`
(`TauCeti.HasLevyTriplet.logLaplace_eq`), and whenever the integrand is integrable
(`TauCeti.HasLevyTriplet.logLaplace_eq_of_integrable`); otherwise the Bochner integral takes the
value `0`. -/
def tripletLogLaplace (T : LevyTriplet) (s : ℝ) : ℝ :=
  -T.drift * s + T.gaussVar * s ^ 2 / 2 + ∫ x, levyLaplaceIntegrand s x ∂T.levyMeasure

/-- Unfolding `tripletLogLaplace`. -/
theorem tripletLogLaplace_def (T : LevyTriplet) (s : ℝ) :
    tripletLogLaplace T s =
      -T.drift * s + T.gaussVar * s ^ 2 / 2 + ∫ x, levyLaplaceIntegrand s x ∂T.levyMeasure :=
  (rfl)

/-- The Laplace exponent of a triplet vanishes at `0`. -/
@[simp]
theorem tripletLogLaplace_zero (T : LevyTriplet) : tripletLogLaplace T 0 = 0 := by
  simp [tripletLogLaplace_def]

/-- The Laplace exponent of `c • T` is `c` times that of `T`. -/
@[simp]
theorem tripletLogLaplace_smul (c : ℝ≥0) (T : LevyTriplet) (s : ℝ) :
    tripletLogLaplace (c • T) s = c * tripletLogLaplace T s := by
  simp only [tripletLogLaplace_def, LevyTriplet.smul_drift, LevyTriplet.smul_gaussVar,
    LevyTriplet.smul_levyMeasure, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_mul]
  ring

/-- If the Laplace integrand at `s` is integrable for the Lévy measures of `T` and `S`, the Laplace
exponent of `T + S` at `s` is the sum of those of `T` and `S`. -/
theorem tripletLogLaplace_add {S : LevyTriplet}
    (hT : Integrable (levyLaplaceIntegrand s) T.levyMeasure)
    (hS : Integrable (levyLaplaceIntegrand s) S.levyMeasure) :
    tripletLogLaplace (T + S) s = tripletLogLaplace T s + tripletLogLaplace S s := by
  simp only [tripletLogLaplace_def, LevyTriplet.add_drift, LevyTriplet.add_gaussVar,
    LevyTriplet.add_levyMeasure, integral_add_measure hT hS, NNReal.coe_add]
  ring

/-- Against a finite Lévy measure, `e^{-s x}` is integrable as soon as the Laplace integrand is:
they differ by a bounded function. -/
private theorem integrable_exp_neg_mul_levyMeasure [IsFiniteMeasure T.levyMeasure]
    (hint : Integrable (levyLaplaceIntegrand s) T.levyMeasure) :
    Integrable (fun x ↦ Real.exp (-s * x)) T.levyMeasure := by
  have htrunc := T.integrable_truncate_levyMeasure
  refine ((hint.sub (htrunc.const_mul s)).add (integrable_const 1)).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, levyLaplaceIntegrand_def]
  ring

/-- **Integrable jump terms.** When the Lévy measure `ν` of `T = (b, σ², ν)` integrates
`e^{-s x} - 1`, the truncation term integrates separately and
`ψ_T(s) = -(b - ∫ x 1_{|x| ≤ 1} dν) s + σ² s² / 2 + ∫ (e^{-s x} - 1) dν(x)`. The jumps can have
either sign, and `ν` can be infinite. -/
theorem tripletLogLaplace_eq_of_integrable_exp_sub_one
    (hexp : Integrable (fun x ↦ Real.exp (-s * x) - 1) T.levyMeasure) :
    tripletLogLaplace T s = -(T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure) * s +
      T.gaussVar * s ^ 2 / 2 + ∫ x, (Real.exp (-s * x) - 1) ∂T.levyMeasure := by
  -- The truncation term is integrable: on `[-1, 1]` it is a difference of integrable functions.
  have htrunc : Integrable (fun x ↦ s * Real.truncate 1 x) T.levyMeasure := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc (-1) 1)
      (((T.integrableOn_levyLaplaceIntegrand_Icc s).sub hexp.integrableOn).congr
        (ae_of_all _ fun x ↦ ?_)) fun x hx ↦ ?_
    · simp [levyLaplaceIntegrand_def]
    · rw [Real.truncate_of_lt_abs (mem_compl_Icc_neg_self_iff.1 hx), mul_zero]
  rw [tripletLogLaplace_def]
  simp only [levyLaplaceIntegrand_def]
  rw [integral_add hexp htrunc, integral_const_mul]
  ring

/-- **Lévy measures of bounded variation.** When the Lévy measure `ν` of `T = (b, σ², ν)` is
carried by `[0, ∞)` and integrates `min 1 x`, the truncation term integrates separately and, for
`s ≥ 0`, `ψ_T(s) = σ² s² / 2 - Φ_T(s)`, where
`Φ_T(s) = (b - ∫_{(0, 1]} x dν) s + ∫ (1 - e^{-s x}) dν(x)` is the subordinator Laplace exponent
`TauCeti.laplaceExponent`. Here `b - ∫_{(0, 1]} x dν` is the drift of the law once the small jumps
are no longer compensated. -/
theorem tripletLogLaplace_eq_of_integrable_min_one (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x)
    (hint : Integrable (fun x ↦ min 1 x) T.levyMeasure) (hs : 0 ≤ s) :
    tripletLogLaplace T s = T.gaussVar * s ^ 2 / 2 - laplaceExponent T s := by
  have htrunc : Real.truncate 1 =ᵐ[T.levyMeasure] (Ioc 0 1).indicator id :=
    hν.mono fun _ hx ↦ Real.truncate_eq_indicator_Ioc_of_nonneg 1 hx
  -- On `(0, 1]`, the jump size is `min 1 x`.
  have hind : Integrable ((Ioc 0 1).indicator id) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioc).2 <| hint.integrableOn.congr_fun
      (fun _ hx ↦ min_eq_right (mem_Ioc.1 hx).2) measurableSet_Ioc
  -- `e^{-s x} - 1` is the Laplace integrand minus the integrable truncation term.
  have hexp : Integrable (fun x ↦ Real.exp (-s * x) - 1) T.levyMeasure :=
    (integrable_add_iff_integrable_left' ((hind.congr htrunc.symm).const_mul s)).1
      (T.integrable_levyLaplaceIntegrand hν hs)
  rw [tripletLogLaplace_eq_of_integrable_exp_sub_one hexp, laplaceExponent_apply,
    integral_congr_ae htrunc, integral_indicator measurableSet_Ioc]
  simp only [id, neg_mul, ← neg_sub (Real.exp _) 1, integral_neg]
  ring

/-- For a finite Lévy measure, the law with triplet `T` is a Gaussian law convolved with a compound
Poisson law, and its Laplace transform is computed factor by factor. -/
private theorem mgf_id_neg_of_isFiniteMeasure (h : HasLevyTriplet μ T)
    [IsFiniteMeasure T.levyMeasure] (hint : Integrable (levyLaplaceIntegrand s) T.levyMeasure) :
    mgf id μ (-s) = Real.exp (tripletLogLaplace T s) := by
  set ν := T.levyMeasure
  have hexp := integrable_exp_neg_mul_levyMeasure hint
  have hcp : mgf id (compoundPoissonMeasure (ν univ).toNNReal (cond ν univ)) (-s) =
      Real.exp (∫ x, Real.exp (-s * x) ∂ν - ν.real univ) := by
    simpa only [AddMonoidHom.coe_id, AddMonoidHom.id_apply, Measure.restrict_univ] using
      mgf_compoundPoissonMeasure_cond (f := AddMonoidHom.id ℝ) (s := univ)
        (by simpa only [AddMonoidHom.coe_id] using measurable_id) (measure_ne_top ν univ)
        (by simpa only [AddMonoidHom.id_apply, integrableOn_univ] using hexp)
  have hsub := integral_sub hexp (integrable_const (1 : ℝ))
  rw [integral_const, smul_eq_mul, mul_one] at hsub
  rw [h.measure_eq (hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure T), mgf_id_conv,
    Pi.mul_apply, mgf_id_gaussianReal, hcp, ← Real.exp_add,
    tripletLogLaplace_eq_of_integrable_exp_sub_one (hexp.sub (integrable_const 1)), hsub]
  congr 1
  ring

/-- The finite case of the Laplace transform, as an extended integral. -/
private theorem lintegral_exp_neg_mul_of_isFiniteMeasure (h : HasLevyTriplet μ T)
    [IsFiniteMeasure T.levyMeasure] (hint : Integrable (levyLaplaceIntegrand s) T.levyMeasure) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-s * x)) ∂μ =
      ENNReal.ofReal (Real.exp (tripletLogLaplace T s)) := by
  have := h.isProbabilityMeasure
  have hmgf := mgf_id_neg_of_isFiniteMeasure h hint
  have hexp : Integrable (fun x ↦ Real.exp (-s * x)) μ := by
    simpa only [id_eq] using (mgf_pos_iff (X := id)).1 (hmgf ▸ Real.exp_pos _)
  rw [← hmgf, ofReal_mgf_eq_lintegral (X := id) hexp]
  simp only [id_eq]

/-- Restricting the Lévy measure does not raise the Laplace exponent above the bound obtained by
integrating the absolute value of the integrand. -/
private theorem tripletLogLaplace_restrict_le
    (hint : Integrable (levyLaplaceIntegrand s) T.levyMeasure) (S : Set ℝ) :
    tripletLogLaplace (T.restrict S) s ≤
      -T.drift * s + T.gaussVar * s ^ 2 / 2 + ∫ x, |levyLaplaceIntegrand s x| ∂T.levyMeasure := by
  simp only [tripletLogLaplace_def, LevyTriplet.restrict_drift, LevyTriplet.restrict_gaussVar,
    LevyTriplet.restrict_levyMeasure]
  gcongr
  exact (integral_mono hint.restrict hint.abs.restrict fun x ↦ le_abs_self _).trans
    (setIntegral_le_integral hint.abs (ae_of_all _ fun x ↦ abs_nonneg _))

/-- The Laplace exponents of the truncated triplets converge to that of `T`. -/
private theorem tendsto_tripletLogLaplace_restrict
    (hint : Integrable (levyLaplaceIntegrand s) T.levyMeasure) :
    Tendsto (fun k : ℕ ↦ tripletLogLaplace (T.restrict {x | ((k : ℝ) + 1)⁻¹ ≤ |x|}) s) atTop
      (𝓝 (tripletLogLaplace T s)) := by
  simp only [tripletLogLaplace_def, LevyTriplet.restrict_drift, LevyTriplet.restrict_gaussVar]
  exact tendsto_const_nhds.add
    (T.tendsto_integral_restrict_levyMeasure hint)

/-- **Truncated approximations.** The laws of the triplets `T_k` with Lévy measure restricted to
`{x | (k + 1)⁻¹ ≤ |x|}` converge weakly to `μ`, and at every `u` whose Laplace integrand is
integrable their Laplace transforms are `exp ψ_{T_k}(u)`. -/
private theorem exists_tendsto_lintegral_exp_neg_mul_eq (h : HasLevyTriplet μ T) :
    ∃ (M : ℕ → ProbabilityMeasure ℝ) (M₀ : ProbabilityMeasure ℝ), (M₀ : Measure ℝ) = μ ∧
      Tendsto M atTop (𝓝 M₀) ∧ ∀ k u, Integrable (levyLaplaceIntegrand u) T.levyMeasure →
        ∫⁻ x, ENNReal.ofReal (Real.exp (-u * x)) ∂(M k : Measure ℝ) = ENNReal.ofReal
          (Real.exp (tripletLogLaplace (T.restrict {x | ((k : ℝ) + 1)⁻¹ ≤ |x|}) u)) := by
  choose m _ hm using fun k : ℕ ↦ (T.restrict {x | ((k : ℝ) + 1)⁻¹ ≤ |x|}).exists_hasLevyTriplet
  refine ⟨fun k ↦ ⟨m k, (hm k).isProbabilityMeasure⟩, ⟨μ, h.isProbabilityMeasure⟩, rfl,
    tendsto_of_tendsto_exponent hm h T.tendsto_exponent_restrict, fun k u hu ↦ ?_⟩
  have : IsFiniteMeasure (T.restrict {x | ((k : ℝ) + 1)⁻¹ ≤ |x|}).levyMeasure :=
    T.isFiniteMeasure_restrict_levyMeasure (by positivity)
  refine lintegral_exp_neg_mul_of_isFiniteMeasure (hm k) ?_
  rw [LevyTriplet.restrict_levyMeasure]
  exact hu.restrict

/-- The Laplace transform as an extended integral: `∫⁻ e^{-s x} dμ = exp ψ_T(s)`. The laws of the
truncated triplets converge weakly to `μ`, their transforms at `s` converge to `exp ψ_T(s)`, and
their transforms at `2 s` are bounded, which makes `e^{-s x}` uniformly integrable along them. -/
private theorem lintegral_exp_neg_mul (h : HasLevyTriplet μ T)
    (hint : Integrable (levyLaplaceIntegrand s) T.levyMeasure)
    (hint2 : Integrable (levyLaplaceIntegrand (2 * s)) T.levyMeasure) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-s * x)) ∂μ =
      ENNReal.ofReal (Real.exp (tripletLogLaplace T s)) := by
  obtain ⟨M, M₀, rfl, hlim, hM⟩ := exists_tendsto_lintegral_exp_neg_mul_eq h
  -- The transforms at `2 s` are bounded uniformly in `k`.
  have hsq : ∀ᶠ k in atTop, ∫⁻ x, ENNReal.ofReal (Real.exp (2 * -s * x)) ∂(M k : Measure ℝ) ≤
      (Real.exp (-T.drift * (2 * s) + T.gaussVar * (2 * s) ^ 2 / 2 +
        ∫ x, |levyLaplaceIntegrand (2 * s) x| ∂T.levyMeasure)).toNNReal :=
    Eventually.of_forall fun k ↦ by
      have heq (x : ℝ) : 2 * -s * x = -(2 * s) * x := by ring
      simp only [heq]
      rw [hM k _ hint2, ENNReal.ofReal]
      exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal
        (Real.exp_le_exp.2 (tripletLogLaplace_restrict_le hint2 _)))
  -- Hence the transforms at `s` converge along the weakly convergent truncations.
  have hlin := tendsto_lintegral_ofReal_exp_mul_of_bound
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).1 hlim)
    (by simpa only [Function.comp_apply,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using hsq)
  simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    hM _ _ hint] at hlin
  exact tendsto_nhds_unique hlin ((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _
    |>.comp (tendsto_tripletLogLaplace_restrict hint))

/-- **The Laplace transform from the Lévy measure.** If the Laplace integrand
`e^{-s x} - 1 + s x 1_{|x| ≤ 1}` is integrable against the Lévy measure of `T`, then the law with
triplet `T` has `∫ e^{-s x} μ(dx) = exp ψ_T(s)`. The sign of `s` and of the jumps is arbitrary. -/
theorem HasLevyTriplet.mgf_id_neg_of_integrable (h : HasLevyTriplet μ T)
    (hint : Integrable (levyLaplaceIntegrand s) T.levyMeasure) :
    mgf id μ (-s) = Real.exp (tripletLogLaplace T s) := by
  -- Split off the compound Poisson law of the jumps larger than `1`.
  have := T.isFiniteMeasure_restrict_compl_Icc one_pos
  set T₁ := T.restrict (Icc (-1) 1)
  set T₂ := LevyTriplet.compoundPoisson (T.levyMeasure.restrict (Icc (-1) 1)ᶜ)
  have hT : T₁ + T₂ = T := T.restrict_add_compoundPoisson measurableSet_Icc subset_rfl
  have hint₁ (u : ℝ) : Integrable (levyLaplaceIntegrand u) T₁.levyMeasure := by
    rw [LevyTriplet.restrict_levyMeasure]
    exact T.integrableOn_levyLaplaceIntegrand_Icc u
  have hint₂ : Integrable (levyLaplaceIntegrand s) T₂.levyMeasure := by
    rw [LevyTriplet.compoundPoisson_levyMeasure]
    exact hint.restrict.restrict
  obtain ⟨μ₁, -, h₁⟩ := T₁.exists_hasLevyTriplet
  have := h₁.isProbabilityMeasure
  have hlint := lintegral_exp_neg_mul h₁ (hint₁ s) (hint₁ (2 * s))
  have hexp₁ : Integrable (fun x ↦ Real.exp (-s * id x)) μ₁ :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).2
      (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hmgf₁ : mgf id μ₁ (-s) = Real.exp (tripletLogLaplace T₁ s) := by
    rwa [← ENNReal.ofReal_eq_ofReal_iff mgf_nonneg (Real.exp_pos _).le,
      ofReal_mgf_eq_lintegral hexp₁]
  have h₂ : HasLevyTriplet _ T₂ := hasLevyTriplet_compoundPoissonMeasure _
  rw [h.measure_eq (hT ▸ h₁.conv h₂), mgf_id_conv, Pi.mul_apply, hmgf₁,
    mgf_id_neg_of_isFiniteMeasure h₂ hint₂, ← Real.exp_add,
    ← tripletLogLaplace_add (hint₁ s) hint₂, hT]

/-- **Exponential moments from the Lévy measure.** If the Laplace integrand
`e^{-s x} - 1 + s x 1_{|x| ≤ 1}` is integrable against the Lévy measure of `T`, then the law with
triplet `T` integrates `e^{-s x}`. The sign of `s` and of the jumps is arbitrary. -/
theorem HasLevyTriplet.integrable_exp_neg_mul_of_integrable (h : HasLevyTriplet μ T)
    (hint : Integrable (levyLaplaceIntegrand s) T.levyMeasure) :
    Integrable (fun x ↦ Real.exp (-s * x)) μ := by
  have := h.isProbabilityMeasure
  simpa only [id_eq] using
    (mgf_pos_iff (X := id)).1 (h.mgf_id_neg_of_integrable hint ▸ Real.exp_pos _)

/-- **The Laplace exponent from the Lévy measure.** If the Laplace integrand
`e^{-s x} - 1 + s x 1_{|x| ≤ 1}` is integrable against the Lévy measure of `T`, then the law with
triplet `T` has Laplace exponent `ψ_μ(s) = ψ_T(s)`. The sign of `s` and of the jumps is
arbitrary. -/
theorem HasLevyTriplet.logLaplace_eq_of_integrable (h : HasLevyTriplet μ T)
    (hint : Integrable (levyLaplaceIntegrand s) T.levyMeasure) :
    logLaplace μ s = tripletLogLaplace T s := by
  rw [logLaplace_eq_log_mgf, h.mgf_id_neg_of_integrable hint, Real.log_exp]

/-- **No negative jumps give exponential moments.** If the Lévy measure of `T` is carried by
`[0, ∞)`, then the law with triplet `T` integrates `e^{-s x}` for every `s ≥ 0`. -/
theorem HasLevyTriplet.integrable_exp_neg_mul (h : HasLevyTriplet μ T)
    (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) (hs : 0 ≤ s) :
    Integrable (fun x ↦ Real.exp (-s * x)) μ :=
  h.integrable_exp_neg_mul_of_integrable (T.integrable_levyLaplaceIntegrand hν hs)

/-- **The Laplace transform of a law without negative jumps.** If the Lévy measure of `T` is
carried by `[0, ∞)`, then the law with triplet `T` has `∫ e^{-s x} μ(dx) = exp ψ_T(s)` for every
`s ≥ 0`. -/
theorem HasLevyTriplet.mgf_id_neg (h : HasLevyTriplet μ T) (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x)
    (hs : 0 ≤ s) : mgf id μ (-s) = Real.exp (tripletLogLaplace T s) :=
  h.mgf_id_neg_of_integrable (T.integrable_levyLaplaceIntegrand hν hs)

/-- **The Laplace exponent of a law without negative jumps.** If the Lévy measure of `T` is
carried by `[0, ∞)`, then the law with triplet `T` has Laplace exponent `ψ_μ(s) = ψ_T(s)` for every
`s ≥ 0`. -/
theorem HasLevyTriplet.logLaplace_eq (h : HasLevyTriplet μ T)
    (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) (hs : 0 ≤ s) : logLaplace μ s = tripletLogLaplace T s :=
  h.logLaplace_eq_of_integrable (T.integrable_levyLaplaceIntegrand hν hs)

/-- For `r ≥ 0`, `Real.expNegRemainder y r = levyLaplaceIntegrand y r + y r 1_{r > 1}`. -/
theorem expNegRemainder_eq_levyLaplaceIntegrand_add {r : ℝ} (hr : 0 ≤ r) (y : ℝ) :
    Real.expNegRemainder y r = levyLaplaceIntegrand y r +
      y * ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r) r) := by
  have h := Real.truncate_add_indicator_Ioi_eq_self_of_nonneg 1 hr
  have hy : y * r = y * Real.truncate 1 r + y * ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r) r) := by
    calc y * r = y * (Real.truncate 1 r + (Ioi (1 : ℝ)).indicator (fun r : ℝ => r) r) := by rw [h]
      _ = _ := by ring
  rw [Real.expNegRemainder_def, levyLaplaceIntegrand_def, hy]; ring
namespace LevyTriplet
private theorem expNegRemainder_ae_eq_levyLaplaceIntegrand_add (T : LevyTriplet) (hν : ∀ᵐ r
  ∂T.levyMeasure, 0 ≤ r) (y : ℝ) : (fun r => Real.expNegRemainder y r) =ᵐ[T.levyMeasure] fun r =>
  levyLaplaceIntegrand y r + y * ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r) r) := hν.mono fun _ hr =>
  expNegRemainder_eq_levyLaplaceIntegrand_add hr y
/-- For `y ≥ 0`, the exponential remainder is integrable for `ν` on `[0, ∞)` with `∫_{>1} x < ∞`. -/
theorem integrable_expNegRemainder (T : LevyTriplet) (hν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r)
    (hint : IntegrableOn (fun r : ℝ => r) (Ioi (1 : ℝ)) T.levyMeasure) {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun r : ℝ => Real.expNegRemainder y r) T.levyMeasure := by
  have hLK : Integrable (levyLaplaceIntegrand y) T.levyMeasure :=
    T.integrable_levyLaplaceIntegrand hν hy
  have hI : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2 hint
  exact (hLK.add (hI.const_mul y)).congr
    (LevyTriplet.expNegRemainder_ae_eq_levyLaplaceIntegrand_add T hν y).symm
/-- If `ν` is carried by `[0, ∞)` with `∫_{>1} x dν < ∞`, then for `y ≥ 0`,
`∫ expNegRemainder y dν = ψ_T(y) + (b + ∫_{>1} x dν) y - σ² y² / 2`. -/
theorem integral_expNegRemainder_eq (T : LevyTriplet) (hν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r) (hint :
  IntegrableOn (fun r : ℝ => r) (Ioi (1 : ℝ)) T.levyMeasure) {y : ℝ} (hy : 0 ≤ y) : (∫ r,
  Real.expNegRemainder y r ∂T.levyMeasure) = tripletLogLaplace T y + (T.drift + ∫ r in Ioi (1 : ℝ),
  r ∂T.levyMeasure) * y - (T.gaussVar : ℝ) * y ^ 2 / 2 := by
  have hLK : Integrable (levyLaplaceIntegrand y) T.levyMeasure :=
    T.integrable_levyLaplaceIntegrand hν hy
  have hI : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2 hint
  have hae := LevyTriplet.expNegRemainder_ae_eq_levyLaplaceIntegrand_add T hν y
  rw [integral_congr_ae hae, integral_add hLK (hI.const_mul y), integral_const_mul,
    integral_indicator measurableSet_Ioi]
  rw [tripletLogLaplace_def]; ring
end LevyTriplet
end TauCeti
