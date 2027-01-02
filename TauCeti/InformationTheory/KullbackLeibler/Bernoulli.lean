/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.MeasureTheory.Integral.EReal.Basic
public import TauCeti.Probability.Distributions.Bernoulli.LikelihoodRatio

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.KLFun
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.MeasurableHull
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Moments.Bounded

/-!
# The binary Kullback–Leibler divergence

The binary divergence `klBin a b = a log (a / b) + (1 - a) log ((1 - a) / (1 - b))` is the
relative entropy of the Bernoulli law with mass `a` at one point from the Bernoulli law with
mass `b` there, for `a ∈ [0, 1]` and `b ∈ (0, 1)`, when the two atoms are measurably separated:
on `Bool` with atoms `true` and `false`, or more generally when some measurable set contains
the first atom but not the second. At `b ∈ {0, 1}` with `a ≠ b` the divergence is infinite, and
`klBin a b` takes the junk value coming from `Real.log 0 = 0` (`TauCeti.klBin_zero_right`,
`TauCeti.klBin_one_right`). Parameters outside `[0, 1]` have no Bernoulli interpretation; there
`klBin` is just the formula, with `Real.log` of a negative number equal to the logarithm of its
absolute value.

It is jointly convex on `[0, 1] × (0, 1)` together with the diagonal endpoints `(0, 0)` and
`(1, 1)`: the Bernoulli law is affine in its parameter, and relative entropy is jointly convex
(`TauCeti.klDiv_smul_add_smul_smul_add_smul_le`). Data processing to the indicator of an event
gives `ENNReal.ofReal (klBin (P.real A) (Q.real A)) ≤ klDiv P Q`; its left side is `0` when
`Q.real A ∈ {0, 1}`, even where the divergence of the two Bernoulli laws is infinite. The binary
entropy bound `h(a) ≤ log 2` gives `-a log b - log 2 ≤ klBin a b` for `a, b ∈ [0, 1]`, used in
Fano's inequality.

On the domain `([0, 1] × (0, 1)) ∪ {(0, 0), (1, 1)}` of joint convexity, `klBin` is the supremum
over `u, v > 0` of the affine functions `a log u + (1 - a) log v - (b u + (1 - b) v - 1)` of
`(a, b)`. The domain is not closed, so Jensen's inequality for functions that are convex and
continuous on a closed set does not apply to `klBin`; integrating the affine lower bounds replaces
it, and does not need `klBin (f x) (g x)` to be integrable.

## Main definitions and statements

* `TauCeti.klBin`: the binary Kullback–Leibler divergence, as a real number, with the
  simplification lemmas `TauCeti.klBin_self`, `TauCeti.klBin_zero_left`,
  `TauCeti.klBin_one_left`, `TauCeti.klBin_zero_right`, `TauCeti.klBin_one_right` and the
  symmetry `TauCeti.klBin_one_sub_one_sub`.
* `TauCeti.klBin_nonneg`, `TauCeti.klBin_eq_zero_iff`: for `a ∈ [0, 1]` and `b ∈ (0, 1)`,
  `0 ≤ klBin a b`, with equality exactly when `a = b`.
* `TauCeti.klBin_nonpos_of_eq_zero_or_one`: `klBin a b ≤ 0` for `a ∈ [0, 1]` and `b ∈ {0, 1}`.
* `TauCeti.convexOn_klBin_left`: `klBin a b` is convex in `a ∈ [0, 1]`, for every real `b`.
* `TauCeti.antitoneOn_klBin_left`, `TauCeti.monotoneOn_klBin_left`: for `b ∈ (0, 1)`, `klBin a b`
  decreases in `a` on `[0, b]` and increases on `[b, 1]`.
* `TauCeti.klBin_eq_klBin_iff_of_lt`, `TauCeti.log_div_log_add_log_mem_Ioo`: for `0 < p < q < 1`,
  the unique `r` with `klBin r p = klBin r q`, which lies strictly between `p` and `q`.
* `TauCeti.pow_mul_pow_mul_exp_mul_klBin`: the factor `exp (n klBin (k / n) b)` turns the
  Bernoulli likelihood of `k` successes in `n` trials at `b ∈ (0, 1)` into the one at `k / n`.
* `TauCeti.klDiv_bernoulliMeasure`: `klBin a b` is the divergence of `Ber(x, y, a)` from
  `Ber(x, y, b)` when some measurable set contains `x` but not `y`, for `a ∈ [0, 1]` and
  `b ∈ (0, 1)`.
* `TauCeti.erealIntegral_log_bernoulliLikelihoodRatio`: `klBin p q` is the expected logarithm of the
  likelihood ratio of `Ber(true, false, p)` and `Ber(true, false, q)` under the first law, if it is
  absolutely continuous with respect to the second one.
* `TauCeti.mem_klBin_domain_iff`: membership in the domain of joint convexity of `klBin`.
* `TauCeti.convexOn_klBin`: joint convexity on `([0, 1] × (0, 1)) ∪ {(0, 0), (1, 1)}`.
* `TauCeti.isLUB_mul_log_add_mul_log_sub_klBin`: on that domain, `klBin` is the supremum of its
  affine lower bounds `TauCeti.mul_log_add_mul_log_sub_le_klBin`.
* `TauCeti.two_mul_sq_sub_le_klBin`: Pinsker's inequality `2 (a - b)² ≤ klBin a b` on that domain.
* `MeasureTheory.Integrable.integral_mem_klBin_domain`: if `(f x, g x)` lies in that domain almost
  surely under a probability measure and `g` is integrable, then the pair of the means of `f` and
  `g` lies in it.
* `MeasureTheory.Integrable.exists_integrable_le_klBin_of_lt_klBin_integral`: Jensen's inequality
  for `klBin`, for integrable `f` and `(f x, g x)` in that domain almost surely under a probability
  measure, through integrable almost sure lower bounds of `klBin (f x) (g x)`.
* `TauCeti.neg_mul_log_sub_log_two_le_klBin`: `-a log b - log 2 ≤ klBin a b` for
  `a, b ∈ [0, 1]`.
* `TauCeti.mul_log_sub_log_two_le_klBin`: `a log M - log 2 ≤ klBin a (1 / M)` for `a ∈ [0, 1]`
  and `M : ℕ`.
* `MeasureTheory.Measure.ofReal_klBin_le_klDiv`: data processing to an event,
  `ENNReal.ofReal (klBin (P.real A) (Q.real A)) ≤ klDiv P Q` for probability measures `P`, `Q`
  and any set `A`.
* `MeasureTheory.Measure.mem_klBin_domain_of_absolutelyContinuous`: for probability measures
  `μ ≪ ν` and any set `s`, the pair `(μ.real s, ν.real s)` lies in the domain of joint
  convexity of `klBin`.
* `MeasurableSet.ofReal_klBin_le_klDiv_bernoulliMeasure`: `klBin p q` is at most the divergence of
  `Ber(x, y, p)` from `Ber(x, y, q)` when some measurable set contains `x` but not `y`, for all
  `p, q ∈ [0, 1]`.
* `TauCeti.klDiv_bernoulliMeasure_le_iff`: the Donsker–Varadhan formula for Bernoulli laws on
  `Bool`, which also holds at the endpoints: the divergence of `Ber p` from `Ber q` is the least
  upper bound of `t p - log (1 + q (exp t - 1))` over real `t`.
* `MeasureTheory.Measure.klDiv_bernoulliMeasure_le_klDiv_of_eq_integral`,
  `MeasureTheory.Measure.ofReal_klBin_integral_le_klDiv`: data processing to the mean of a function
  with values in `[0, 1]`.
* `IsGLB.klDiv_bernoulliMeasure_le`: a bound on the divergences of `Ber (a i)` from
  `Ber (b i)` passes to the greatest lower bounds of `a` and of `b`, taken separately.
* `MeasurableSet.iInf_max_klDiv_bernoulliMeasure`: for `0 < p < q < 1` and atoms `x`, `y` that some
  measurable set separates, the infimum over probability measures `ξ` of the larger of the
  divergences of `ξ` from `Ber(x, y, p)` and from `Ber(x, y, q)` is `klBin r p`, for the `r` with
  `klBin r p = klBin r q`.

## References

* R. J. Samworth and R. D. Shah, *Modern Statistical Methods for Data Science* (lecture
  notes), proof of Theorem 8.11 and (8.10), p. 235.

The definition of `klBin`, the statement of `TauCeti.klBin_nonneg`, the formula for the
divergence of two Bernoulli laws and the event bound are adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), files `CKSD/Inference/Divergence/Basic.lean`
(`bernoulliKullbackLeibler`, `bernoulliKullbackLeibler_nonneg`,
`klDiv_bernoulliMeasure_eq_bernoulliKullbackLeibler`,
`bernoulliKullbackLeibler_eq_neg_binEntropy_sub`) and
`CKSD/Nonparametric/LowerBounds/Testing.lean` (`measureReal_mul_neg_log_sub_log_two_le_klDiv`).
The proof of nonnegativity here is new, through Mathlib's `InformationTheory.klFun`. The proof of
the Bernoulli formula is also new: it specializes `TauCeti.klDiv_eq_ofReal_sum_log_singleton` to
`Bool` and transfers the result to `Ber(x, y, ·)` by Mathlib's `InformationTheory.klDiv_map_le`
in both directions.

The expected logarithm of the likelihood ratio is adapted from Statlib
(<https://github.com/stat-lib/statlib>), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2025 Rémy Degenne: file `Statlib/EValues/Bernoulli.lean` by Rémy Degenne
and Gaëtan Serré, declaration `maxUtility_bernoulli`.

The comparison of the means of a `[0, 1]`-valued function is a case, for the relative entropy, of
`fDiv_bernoulliMeasure_le_of_integral_comp_eq` in Statlib (<https://github.com/stat-lib/statlib>),
commit `8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne,
file `Statlib/Divergence/FDiv/Binary.lean` by Rémy Degenne. The proof here is different: it goes
through the Donsker–Varadhan inequality instead of a kernel to the Bernoulli laws.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Real unitInterval
open scoped ENNReal NNReal

namespace TauCeti

/-- The binary Kullback–Leibler divergence `a log (a / b) + (1 - a) log ((1 - a) / (1 - b))`.
For `a ∈ [0, 1]` and `b ∈ (0, 1)` it is the divergence of the Bernoulli law with mass `a` at
`true` from that with mass `b` at `true`, on `Bool` (or on any space whose two atoms some
measurable set separates, `TauCeti.klDiv_bernoulliMeasure`); at `b ∈ {0, 1}` with `a ≠ b` the
divergence is infinite, and `klBin a b` takes the junk value given by `Real.log 0 = 0`, which is
nonpositive for `a ∈ [0, 1]`, so a bound `exp (-(n klBin a b))` is trivial there. -/
noncomputable def klBin (a b : ℝ) : ℝ :=
  a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b))

/-- The defining formula of the binary divergence. -/
theorem klBin_def (a b : ℝ) :
    klBin a b = a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b)) := by
  rw [klBin]

/-- The binary divergence is a measurable function of its two parameters. -/
theorem measurable_klBin : Measurable fun p : ℝ × ℝ ↦ klBin p.1 p.2 := by
  simp only [klBin_def]
  fun_prop

/-- The binary divergence of a parameter from itself vanishes, for every real `a`. -/
@[simp]
theorem klBin_self (a : ℝ) : klBin a a = 0 := by
  simp [klBin_def]

/-- From the deterministic source law `a = 0`, the binary divergence is `-log (1 - b)`, for every
real `b`. -/
@[simp]
theorem klBin_zero_left (b : ℝ) : klBin 0 b = -log (1 - b) := by
  simp [klBin_def]

/-- From the deterministic source law `a = 1`, the binary divergence is `-log b`, for every
real `b`. -/
@[simp]
theorem klBin_one_left (b : ℝ) : klBin 1 b = -log b := by
  simp [klBin_def]

/-- At the reference endpoint `b = 0` the binary divergence takes the junk value
`(1 - a) log (1 - a)`, from `Real.log 0 = 0`. -/
@[simp]
theorem klBin_zero_right (a : ℝ) : klBin a 0 = (1 - a) * log (1 - a) := by
  simp [klBin_def]

/-- At the reference endpoint `b = 1` the binary divergence takes the junk value `a log a`,
from `Real.log 0 = 0`. -/
@[simp]
theorem klBin_one_right (a : ℝ) : klBin a 1 = a * log a := by
  simp [klBin_def]

/-- Exchanging the two atoms leaves the binary divergence unchanged:
`klBin (1 - a) (1 - b) = klBin a b`, for all real `a` and `b`. -/
@[simp]
theorem klBin_one_sub_one_sub (a b : ℝ) : klBin (1 - a) (1 - b) = klBin a b := by
  simp only [klBin_def, sub_sub_cancel]
  ring

/-- The binary divergence as the `klFun` form of relative entropy, weighted by the reference
masses `b` and `1 - b`. -/
theorem klBin_eq_mul_klFun_add_mul_klFun {a b : ℝ} (hb₀ : b ≠ 0) (hb₁ : b ≠ 1) :
    klBin a b = b * klFun (a / b) + (1 - b) * klFun ((1 - a) / (1 - b)) := by
  have : 1 - b ≠ 0 := sub_ne_zero.mpr hb₁.symm
  simp only [klBin, klFun]
  field_simp
  ring

/-- The binary divergence is nonnegative for `a ∈ [0, 1]` and `b ∈ (0, 1)`. -/
theorem klBin_nonneg {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Ioo 0 1) : 0 ≤ klBin a b := by
  rw [klBin_eq_mul_klFun_add_mul_klFun hb.1.ne' hb.2.ne]
  have hb' : 0 < 1 - b := sub_pos.mpr hb.2
  exact add_nonneg (mul_nonneg hb.1.le (klFun_nonneg (div_nonneg ha.1 hb.1.le)))
    (mul_nonneg hb'.le (klFun_nonneg (div_nonneg (sub_nonneg.mpr ha.2) hb'.le)))

/-- For `a ∈ [0, 1]` and `b ∈ (0, 1)`, the binary divergence vanishes exactly when `a = b`. The
interior reference is needed: `klBin 1 0 = 0` from `Real.log 0 = 0`. -/
theorem klBin_eq_zero_iff {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Ioo 0 1) :
    klBin a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, klBin_self]⟩
  rw [klBin_eq_mul_klFun_add_mul_klFun hb.1.ne' hb.2.ne] at h
  have hb' : 0 < 1 - b := sub_pos.mpr hb.2
  have hab : 0 ≤ a / b := div_nonneg ha.1 hb.1.le
  have h₁ := mul_nonneg hb.1.le (klFun_nonneg hab)
  have h₂ := mul_nonneg hb'.le (klFun_nonneg (div_nonneg (sub_nonneg.mpr ha.2) hb'.le))
  have h₀ : klFun (a / b) = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hb.1.ne'
  rwa [klFun_eq_zero_iff hab, div_eq_one_iff_eq hb.1.ne'] at h₀

/-- At a reference endpoint `b ∈ {0, 1}` the binary divergence of `a ∈ [0, 1]` is nonpositive. It is
the junk value `(1 - a) log (1 - a)` or `a log a`. -/
theorem klBin_nonpos_of_eq_zero_or_one {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b = 0 ∨ b = 1) :
    klBin a b ≤ 0 := by
  rcases hb with rfl | rfl
  · rw [klBin_zero_right]
    exact mul_log_nonpos (sub_nonneg.2 ha.2) (sub_le_self 1 ha.1)
  · rw [klBin_one_right]
    exact mul_log_nonpos ha.1 ha.2

/-- For every real `b`, the binary divergence `klBin a b` is a convex function of `a ∈ [0, 1]`. For
`b ∈ (0, 1)` this is the section at `b` of the joint convexity `TauCeti.convexOn_klBin`. -/
theorem convexOn_klBin_left (b : ℝ) : ConvexOn ℝ (Icc 0 1) fun a ↦ klBin a b := by
  have h (c : ℝ) : ConvexOn ℝ (Ici 0) fun x ↦ x * log (x / c) := by
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ))
    · refine (convexOn_mul_log.add ((LinearMap.mulRight ℝ (-log c)).convexOn
        (convex_Ici 0))).congr fun x _ ↦ ?_
      simp only [Pi.add_apply, LinearMap.mulRight_apply, mul_log_div _ hc]
      ring
  simp only [klBin_def]
  refine ((h b).subset Icc_subset_Ici_self (convex_Icc 0 1)).add ?_
  have h' := ((h (1 - b)).comp_affineMap (AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ)).subset
    (s := Icc 0 1) (fun a ha ↦ by simpa using ha.2) (convex_Icc 0 1)
  simpa [Function.comp_def] using h'

/-- For a reference `b ∈ (0, 1)`, the binary divergence `klBin a b` decreases in `a` on `[0, b]`. -/
theorem antitoneOn_klBin_left {b : ℝ} (hb : b ∈ Ioo 0 1) :
    AntitoneOn (fun a ↦ klBin a b) (Icc 0 b) := by
  intro a ha a' ha' haa'
  have hsub : Icc 0 b ⊆ Icc 0 1 := Icc_subset_Icc_right hb.2.le
  have h := (convexOn_klBin_left b).le_max_of_mem_Icc (hsub ha) (Ioo_subset_Icc_self hb)
    ⟨haa', ha'.2⟩
  simpa [klBin_nonneg (hsub ha) hb] using h

/-- For a reference `b ∈ (0, 1)`, the binary divergence `klBin a b` increases in `a` on `[b, 1]`. -/
theorem monotoneOn_klBin_left {b : ℝ} (hb : b ∈ Ioo 0 1) :
    MonotoneOn (fun a ↦ klBin a b) (Icc b 1) := by
  intro a ha a' ha' haa'
  have hsub : Icc b 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hb.1.le
  have h := (convexOn_klBin_left b).le_max_of_mem_Icc (Ioo_subset_Icc_self hb) (hsub ha')
    ⟨ha.1, haa'⟩
  simpa [klBin_nonneg (hsub ha') hb] using h

/-- The binary divergence in terms of the binary entropy, for `b ∉ {0, 1}`. -/
theorem klBin_eq_neg_binEntropy_sub {a b : ℝ} (hb₀ : b ≠ 0) (hb₁ : b ≠ 1) :
    klBin a b = -binEntropy a - a * log b - (1 - a) * log (1 - b) := by
  rw [klBin, mul_log_div _ hb₀, mul_log_div _ (sub_ne_zero.mpr hb₁.symm),
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog]
  ring

/-- For `0 < p < q < 1`, the only `r` with the same binary divergence from `p` and from `q` is
`log ((1 - p) / (1 - q)) / (log (q / p) + log ((1 - p) / (1 - q)))`. -/
theorem klBin_eq_klBin_iff_of_lt {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    klBin r p = klBin r q ↔
      r = log ((1 - p) / (1 - q)) / (log (q / p) + log ((1 - p) / (1 - q))) := by
  have hq₀ := hp.trans hpq
  have hp₁ := hpq.trans hq
  have h₁ : 0 < log (q / p) := log_div_pos hp hpq
  have h₂ : 0 < log ((1 - p) / (1 - q)) := log_div_pos (sub_pos.2 hq) (sub_lt_sub_left hpq 1)
  rw [eq_div_iff (by positivity), klBin_eq_neg_binEntropy_sub hp.ne' hp₁.ne,
    klBin_eq_neg_binEntropy_sub hq₀.ne' hq.ne, log_div hq₀.ne' hp.ne',
    log_div (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- For `0 < p < q < 1`, the point with the same binary divergence from `p` and from `q`, given by
`TauCeti.klBin_eq_klBin_iff_of_lt`, lies strictly between `p` and `q`. -/
theorem log_div_log_add_log_mem_Ioo {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    log ((1 - p) / (1 - q)) / (log (q / p) + log ((1 - p) / (1 - q))) ∈ Ioo p q := by
  have hq₀ := hp.trans hpq
  have hp₁ := hpq.trans hq
  have h₁ : 0 < log (q / p) := log_div_pos hp hpq
  have h₂ : 0 < log ((1 - p) / (1 - q)) := log_div_pos (sub_pos.2 hq) (sub_lt_sub_left hpq 1)
  -- The two inequalities are `0 < klBin p q` and `0 < klBin q p`.
  have hpos {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (hab : a ≠ b) : 0 < klBin a b :=
    (klBin_nonneg (Ioo_subset_Icc_self ha) hb).lt_of_ne' fun h ↦
      hab ((klBin_eq_zero_iff (Ioo_subset_Icc_self ha) hb).1 h)
  have hpq' := hpos ⟨hp, hp₁⟩ ⟨hq₀, hq⟩ hpq.ne
  have hqp' := hpos ⟨hq₀, hq⟩ ⟨hp, hp₁⟩ hpq.ne'
  rw [klBin_def, ← inv_div q p, log_inv] at hpq'
  rw [klBin_def, ← inv_div (1 - p) (1 - q), log_inv] at hqp'
  rw [mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

/-- **Change of parameter in a Bernoulli likelihood.** For `k ≤ n` and `b ∈ (0, 1)`, the likelihood
`b ^ k (1 - b) ^ (n - k)` of `k` successes in `n` trials, multiplied by
`exp (n klBin (k / n) b)`, is the likelihood at the observed frequency `k / n`. -/
theorem pow_mul_pow_mul_exp_mul_klBin {b : ℝ} (hb : b ∈ Ioo 0 1) {k n : ℕ} (hk : k ≤ n) :
    b ^ k * (1 - b) ^ (n - k) * exp (n * klBin (k / n) b) =
      ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.le_zero.1 hk]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h₁ : b ^ k = exp (k * log b) := by rw [exp_natCast_mul, exp_log hb.1]
  have h₂ : (1 - b) ^ (n - k) = exp ((n - k : ℕ) * log (1 - b)) := by
    rw [exp_natCast_mul, exp_log (sub_pos.2 hb.2)]
  rw [pow_mul_one_sub_pow_eq_exp_neg_mul_binEntropy hk,
    klBin_eq_neg_binEntropy_sub hb.1.ne' hb.2.ne, h₁, h₂, ← exp_add, ← exp_add, Nat.cast_sub hk]
  refine congrArg exp ?_
  field_simp
  ring

/-- The lower bound `-a log b - log 2 ≤ klBin a b` for `a, b ∈ [0, 1]`, from the binary
entropy bound `h(a) ≤ log 2`. -/
theorem neg_mul_log_sub_log_two_le_klBin {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    -(a * log b) - log 2 ≤ klBin a b := by
  have hh : -a * log a + -(1 - a) * log (1 - a) ≤ log 2 := by
    simpa [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog] using
      binEntropy_le_log_two (p := a)
  have h₀ : 0 ≤ -a * log a := negMulLog_nonneg ha.1 ha.2
  have h₁ : 0 ≤ -(1 - a) * log (1 - a) :=
    negMulLog_nonneg (sub_nonneg.mpr ha.2) (sub_le_self 1 ha.1)
  rcases hb.1.eq_or_lt with rfl | hb₀
  · simp only [klBin_zero_right, log_zero, mul_zero, neg_zero]
    linarith
  rcases hb.2.eq_or_lt with rfl | hb₁
  · simp only [klBin_one_right, log_one, mul_zero, neg_zero]
    linarith
  rw [klBin_eq_neg_binEntropy_sub hb₀.ne' hb₁.ne, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog]
  have : (1 - a) * log (1 - b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.2)
      (log_nonpos (sub_nonneg.mpr hb₁.le) (sub_le_self 1 hb₀.le))
  linarith

/-- **Fano's lower bound for `klBin`**: `a log M - log 2 ≤ klBin a (1 / M)` for `a ∈ [0, 1]`. -/
theorem mul_log_sub_log_two_le_klBin {a : ℝ} (ha : a ∈ Icc 0 1) (M : ℕ) :
    a * log M - log 2 ≤ klBin a (1 / M) := by
  have hM : (1 / M : ℝ) ∈ Icc 0 1 :=
    ⟨Nat.one_div_cast_nonneg M, by simpa only [one_div] using Nat.cast_inv_le_one (α := ℝ) M⟩
  simpa [one_div, log_inv] using neg_mul_log_sub_log_two_le_klBin ha hM

section Bernoulli

variable {X : Type*} [MeasurableSpace X]

/-- On `Bool`, the binary divergence is the divergence of the Bernoulli laws, for an interior
reference mass `b` or for `a = b`. -/
private theorem klDiv_bernoulliMeasure_bool {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : b ∈ Ioo 0 1 ∨ a = b) :
    klDiv (bernoulliMeasure true false ⟨a, ha⟩) (bernoulliMeasure true false ⟨b, hb⟩) =
      ENNReal.ofReal (klBin a b) := by
  obtain hb' | rfl := hab
  · have hν : ∀ c : Bool, bernoulliMeasure true false ⟨b, hb⟩ {c} ≠ 0 := by
      rintro (_ | _)
      · exact Probability.bernoulliMeasure_singleton_right_ne_zero (x := true) hb'.2
      · exact Probability.bernoulliMeasure_singleton_left_ne_zero (y := false) hb'.1
    rw [klDiv_eq_ofReal_sum_log_singleton
      (absolutelyContinuous_of_forall_singleton_ne_zero hν), Fintype.sum_bool]
    simp [klBin, add_comm]
  · simp

/-- **Divergence of Bernoulli laws.** If a measurable set `s` contains `x` but not `y` (for
instance `s = {x}` when `x ≠ y` and singletons are measurable), then for `a ∈ [0, 1]` and
`b ∈ (0, 1)` the divergence of `Ber(x, y, a)` from `Ber(x, y, b)` (the laws with mass `a` and
`b` at `x`) is `klBin a b`. -/
theorem klDiv_bernoulliMeasure {x y : X} {s : Set X} (hs : MeasurableSet s) (hx : x ∈ s)
    (hy : y ∉ s) {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Ioo 0 1) :
    klDiv (bernoulliMeasure x y ⟨a, ha⟩) (bernoulliMeasure x y ⟨b, Ioo_subset_Icc_self hb⟩) =
      ENNReal.ofReal (klBin a b) := by
  classical
  rw [← klDiv_bernoulliMeasure_bool ha (Ioo_subset_Icc_self hb) (.inl hb)]
  set f : Bool → X := fun c ↦ cond c x y
  set g : X → Bool := fun z ↦ decide (z ∈ s)
  have hf : Measurable f := measurable_of_countable f
  have hg : Measurable g := measurable_to_bool <| by simpa [g, Set.preimage] using hs
  have hfp (p : I) : (bernoulliMeasure true false p).map f = bernoulliMeasure x y p :=
    map_bernoulliMeasure' _ _ hf p
  have hgp (p : I) : (bernoulliMeasure x y p).map g = bernoulliMeasure true false p := by
    rw [map_bernoulliMeasure' _ _ hg p]
    simp [g, hx, hy]
  refine le_antisymm ?_ ?_
  · simpa only [hfp] using klDiv_map_le (μ := bernoulliMeasure true false ⟨a, ha⟩)
      (ν := bernoulliMeasure true false ⟨b, Ioo_subset_Icc_self hb⟩) hf
  · simpa only [hgp] using klDiv_map_le (μ := bernoulliMeasure x y ⟨a, ha⟩)
      (ν := bernoulliMeasure x y ⟨b, Ioo_subset_Icc_self hb⟩) hg

/-- The expected logarithm of the likelihood ratio of two Bernoulli laws is the binary relative
entropy. The hypotheses say that the law of parameter `p` is absolutely continuous with respect to
that of parameter `q`; they hold if `0 < q < 1`. -/
theorem erealIntegral_log_bernoulliLikelihoodRatio {p q : I} (h0 : q = 0 → p = 0)
    (h1 : q = 1 → p = 1) :
    erealIntegral Ber(true, false, p) (fun b ↦ ENNReal.log (bernoulliLikelihoodRatio p q b)) =
      (klBin p q : ℝ) := by
  have h {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : c = 0 → a = 0) :
      (a : EReal) * ENNReal.log (ENNReal.ofReal a / ENNReal.ofReal c) =
        (a * Real.log (a / c) : ℝ) := by
    rcases ha.eq_or_lt with rfl | ha
    · simp
    have hc : 0 < c := hc.lt_of_ne' fun hc ↦ ha.ne' (hac hc)
    rw [← ENNReal.ofReal_div_of_pos hc, ENNReal.log_ofReal_of_pos (by positivity), EReal.coe_mul]
  rw [Probability.erealIntegral_bernoulliMeasure, bernoulliLikelihoodRatio_true,
    bernoulliLikelihoodRatio_false,
    h (nonneg p) (nonneg q) fun hq ↦ Icc.coe_eq_zero.2 (h0 (Icc.coe_eq_zero.1 hq)),
    h (unitInterval.one_sub_nonneg p) (unitInterval.one_sub_nonneg q) fun hq ↦
      sub_eq_zero.2 (Icc.coe_eq_one.2 (h1 (Icc.coe_eq_one.1 (sub_eq_zero.1 hq).symm))).symm,
    ← EReal.coe_add, klBin_def]

/-- If some measurable set `s` contains `x` but not `y`, the binary divergence `klBin p q`, read in
`ℝ≥0∞`, is at most the divergence of `Ber(x, y, p)` from `Ber(x, y, q)`, for all `p, q ∈ [0, 1]`.
By `TauCeti.klDiv_bernoulliMeasure` this is an equality for `q ∈ (0, 1)`; for `q ∈ {0, 1}` the left
side is `0`. -/
theorem _root_.MeasurableSet.ofReal_klBin_le_klDiv_bernoulliMeasure {x y : X} {s : Set X}
    (hs : MeasurableSet s) (hx : x ∈ s) (hy : y ∉ s) (p q : I) :
    ENNReal.ofReal (klBin p q) ≤ klDiv (bernoulliMeasure x y p) (bernoulliMeasure x y q) := by
  by_cases hq : (q : ℝ) = 0 ∨ (q : ℝ) = 1
  · simp [ENNReal.ofReal_of_nonpos (klBin_nonpos_of_eq_zero_or_one p.property hq)]
  · rw [not_or] at hq
    exact (klDiv_bernoulliMeasure hs hx hy p.property
      ⟨q.property.1.lt_of_ne' hq.1, q.property.2.lt_of_ne hq.2⟩).ge

/-- **The Donsker–Varadhan inequality for a `[0, 1]`-valued function**, in terms of its means only:
`t ∫ g dμ - log (1 + (∫ g dν) (exp t - 1)) ≤ klDiv μ ν` for every real `t`. The logarithm is the
cumulant generating function of the Bernoulli law whose parameter is the mean of `g` under `ν`. -/
theorem _root_.MeasureTheory.Measure.ofReal_mul_integral_sub_log_le_klDiv {X : Type*}
    [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : X → ℝ} (hg : AEMeasurable g ν) (h01 : ∀ᵐ x ∂ν, g x ∈ Icc 0 1) (t : ℝ) :
    ENNReal.ofReal (t * ∫ x, g x ∂μ - log (1 + (∫ x, g x ∂ν) * (exp t - 1))) ≤ klDiv μ ν := by
  by_cases h : klDiv μ ν = ∞
  · simp [h]
  have hac : μ ≪ ν := (klDiv_ne_top_iff.1 h).1
  have hgμ : Integrable g μ := .of_mem_Icc 0 1 (hg.mono_ac hac) (hac.ae_le h01)
  have hexp : Integrable (fun x ↦ exp (t * g x)) ν := integrable_exp_mul_of_mem_Icc hg h01
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_integral_sub_log_integral_exp_le_klDiv (hgμ.const_mul t) hexp)
  rw [integral_const_mul]
  have hmgf : mgf g ν t ≤ 1 + (∫ x, g x ∂ν) * (exp t - 1) :=
    Probability.mgf_le_one_add_integral_mul_of_mem_Icc prob_le_one h01 t
  exact sub_le_sub_left (log_le_log (integral_exp_pos hexp) hmgf) _

/-- **The Donsker–Varadhan formula for Bernoulli laws**: the divergence of `Ber p` from `Ber q` is
the least upper bound of `t p - log (1 + q (exp t - 1))` over real `t`. There is no condition on
`p, q ∈ [0, 1]`: for `q ∈ {0, 1}` and `p ≠ q` both sides are infinite. -/
theorem klDiv_bernoulliMeasure_le_iff {p q : I} {c : ℝ≥0∞} :
    klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) ≤ c ↔
      ∀ t : ℝ, ENNReal.ofReal (t * p - log (1 + q * (exp t - 1))) ≤ c := by
  refine ⟨fun h t ↦ le_trans ?_ h, fun h ↦ ?_⟩
  · have := Measure.ofReal_mul_integral_sub_log_le_klDiv (bernoulliMeasure true false p)
      (bernoulliMeasure true false q) (g := fun b ↦ cond b 1 0)
      Measurable.of_discrete.aemeasurable (ae_of_all _ fun b ↦ by cases b <;> simp) t
    simpa [integral_bernoulliMeasure] using this
  · rw [klDiv_eq_iSup_integral_sub_log_integral_exp]
    refine iSup₂_le fun f _ ↦ iSup_le fun _ ↦ ?_
    -- The objective is unchanged when a constant is subtracted from `f`.
    have hsplit : (q : ℝ) * exp (f true) + (1 - q) * exp (f false) =
        exp (f false) * (1 + q * (exp (f true - f false) - 1)) := by
      rw [exp_sub]
      field_simp
      ring
    have hpos : 0 < 1 + (q : ℝ) * (exp (f true - f false) - 1) :=
      (convex_Ioi 0).add_smul_sub_mem (mem_Ioi.2 one_pos) (mem_Ioi.2 (exp_pos _)) q.property
    convert h (f true - f false) using 2
    simp only [integral_bernoulliMeasure, smul_eq_mul]
    rw [hsplit, log_mul (exp_pos _).ne' hpos.ne', log_exp]
    ring

/-- **Data processing to the mean of a `[0, 1]`-valued function.** If `g` has means `p` under `μ`
and `q` under `ν`, the divergence of `Ber(x, y, p)` from `Ber(x, y, q)` is at most `klDiv μ ν`. It
is enough that `g` be measurable and have values in `[0, 1]` almost everywhere for `ν`. -/
theorem _root_.MeasureTheory.Measure.klDiv_bernoulliMeasure_le_klDiv_of_eq_integral
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : X → ℝ} (hg : AEMeasurable g ν)
    (h01 : ∀ᵐ x ∂ν, g x ∈ Icc 0 1) {p q : I} (hp : (p : ℝ) = ∫ x, g x ∂μ)
    (hq : (q : ℝ) = ∫ x, g x ∂ν) (x y : Z) :
    klDiv (bernoulliMeasure x y p) (bernoulliMeasure x y q) ≤ klDiv μ ν := by
  have hf : Measurable fun b : Bool ↦ cond b x y := .of_discrete
  refine le_trans (b := klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q)) ?_
    (klDiv_bernoulliMeasure_le_iff.2 fun t ↦ ?_)
  · simpa only [map_bernoulliMeasure' _ _ hf, Bool.cond_true, Bool.cond_false] using
      klDiv_map_le (bernoulliMeasure true false p) (bernoulliMeasure true false q) hf
  · simpa only [hp, hq] using Measure.ofReal_mul_integral_sub_log_le_klDiv μ ν hg h01 t

/-- If the divergence of `Ber (a i)` from `Ber (b i)` is at most `c` for every `i`, then so is the
divergence of `Ber p` from `Ber q`, for the greatest lower bounds `p` of `a` and `q` of `b`. The two
bounds are taken separately: they need not be approached along the same indices. -/
theorem _root_.IsGLB.klDiv_bernoulliMeasure_le {ι : Sort*} {a b : ι → I} {p q : I} {c : ℝ≥0∞}
    (hp : IsGLB (range fun i ↦ (a i : ℝ)) p) (hq : IsGLB (range fun i ↦ (b i : ℝ)) q)
    (h : ∀ i, klDiv (bernoulliMeasure true false (a i)) (bernoulliMeasure true false (b i)) ≤ c) :
    klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hc
  · exact le_top
  have key (i : ι) (t : ℝ) : t * a i - log (1 + b i * (exp t - 1)) ≤ c.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hc).1 (klDiv_bernoulliMeasure_le_iff.1 (h i) t)
  refine klDiv_bernoulliMeasure_le_iff.2 fun t ↦ (ENNReal.ofReal_le_iff_le_toReal hc).2 ?_
  have hpos (r : I) : 0 < 1 + (r : ℝ) * (exp t - 1) :=
    (convex_Ioi 0).add_smul_sub_mem (mem_Ioi.2 one_pos) (mem_Ioi.2 (exp_pos t)) r.property
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · -- For `t < 0` the objective increases with `b i`, which may be replaced by `q ≤ b i`; what
    -- remains is a lower bound on every `a i`.
    have h1 : (c.toReal + log (1 + q * (exp t - 1))) / t ≤ p := hp.2 <| by
      rintro _ ⟨i, rfl⟩
      rw [div_le_iff_of_neg ht]
      have : log (1 + b i * (exp t - 1)) ≤ log (1 + q * (exp t - 1)) :=
        log_le_log (hpos _) (by nlinarith [hq.1 (mem_range_self i), exp_lt_one_iff.2 ht])
      linarith [key i t, mul_comm t (a i : ℝ)]
    rw [div_le_iff_of_neg ht] at h1
    linarith
  · simp
  · -- For `t > 0` it increases with `a i`, which may be replaced by `p ≤ a i`; what remains is a
    -- lower bound on every `b i`.
    have he : 0 < exp t - 1 := sub_pos.2 (one_lt_exp_iff.2 ht)
    have h1 : (exp (t * p - c.toReal) - 1) / (exp t - 1) ≤ q := hq.2 <| by
      rintro _ ⟨i, rfl⟩
      rw [div_le_iff₀ he, sub_le_iff_le_add', ← le_log_iff_exp_le (hpos _)]
      linarith [key i t, mul_le_mul_of_nonneg_left (hp.1 (mem_range_self i)) ht.le]
    rw [div_le_iff₀ he, sub_le_iff_le_add', ← le_log_iff_exp_le (hpos _)] at h1
    linarith

end Bernoulli

/-- The domain `([0, 1] × (0, 1)) ∪ {(0, 0), (1, 1)}` of the joint convexity of `klBin`: both
parameters lie in `[0, 1]`, and the reference mass is interior unless the two agree. -/
theorem mem_klBin_domain_iff {p : ℝ × ℝ} :
    p ∈ (Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} : Set (ℝ × ℝ)) ↔
      p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ (p.2 ∈ Ioo 0 1 ∨ p.1 = p.2) := by
  obtain ⟨a, b⟩ := p
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨ha, Ioo_subset_Icc_self hb, .inl hb⟩
    · simp
    · simp
  · rintro ⟨ha, hb, hb' | rfl⟩
    · exact .inl ⟨ha, hb'⟩
    · rcases hb.1.eq_or_lt with rfl | h₀
      · simp
      rcases hb.2.eq_or_lt with rfl | h₁
      · simp
      exact .inl ⟨ha, h₀, h₁⟩

/-- The domain `([0, 1] × (0, 1)) ∪ {(0, 0), (1, 1)}` of the joint convexity of `klBin` is
convex. -/
private theorem convex_klBin_domain :
    Convex ℝ (Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} : Set (ℝ × ℝ)) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ s t hs ht hst
  rw [mem_klBin_domain_iff] at h₁ h₂ ⊢
  obtain ⟨ha₁, hb₁, hab₁⟩ : a₁ ∈ Icc 0 1 ∧ b₁ ∈ Icc 0 1 ∧ (b₁ ∈ Ioo 0 1 ∨ a₁ = b₁) :=
    h₁
  obtain ⟨ha₂, hb₂, hab₂⟩ : a₂ ∈ Icc 0 1 ∧ b₂ ∈ Icc 0 1 ∧ (b₂ ∈ Ioo 0 1 ∨ a₂ = b₂) :=
    h₂
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine ⟨convex_Icc 0 1 ha₁ ha₂ hs ht hst, convex_Icc 0 1 hb₁ hb₂ hs ht hst, ?_⟩
  by_cases hb : s * b₁ + t * b₂ ∈ Ioo 0 1
  · exact .inl hb
  -- A positive weight on an interior reference mass would make the mixed reference interior,
  -- so every weighted point lies on the diagonal.
  have hw₁ : s * a₁ = s * b₁ := by
    obtain h | rfl := hab₁
    · obtain rfl | hs' := hs.eq_or_lt
      · simp
      refine absurd ⟨?_, ?_⟩ hb
      · nlinarith [mul_pos hs' h.1, mul_nonneg ht hb₂.1]
      · nlinarith [mul_lt_mul_of_pos_left h.2 hs', mul_le_of_le_one_right ht hb₂.2]
    · rfl
  have hw₂ : t * a₂ = t * b₂ := by
    obtain h | rfl := hab₂
    · obtain rfl | ht' := ht.eq_or_lt
      · simp
      refine absurd ⟨?_, ?_⟩ hb
      · nlinarith [mul_pos ht' h.1, mul_nonneg hs hb₁.1]
      · nlinarith [mul_lt_mul_of_pos_left h.2 ht', mul_le_of_le_one_right hs hb₁.2]
    · rfl
  exact .inr (by rw [hw₁, hw₂])

/-- **Joint convexity** of the binary divergence on `([0, 1] × (0, 1)) ∪ {(0, 0), (1, 1)}`, the
pairs of Bernoulli parameters whose divergence is finite and equal to `klBin`. The two diagonal
endpoints are the identical deterministic laws, of divergence `0`; they are included because an
average of divergences, as in Fano's inequality, may have terms with reference mass `0` or `1`.
Restrict with `ConvexOn.subset` to the rectangle `[0, 1] × (0, 1)`. -/
theorem convexOn_klBin :
    ConvexOn ℝ (Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)}) fun p : ℝ × ℝ ↦ klBin p.1 p.2 := by
  have hconv := convex_klBin_domain
  refine ⟨hconv, ?_⟩
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ s t hs ht hst
  have hm := hconv h₁ h₂ hs ht hst
  rw [mem_klBin_domain_iff] at h₁ h₂ hm
  obtain ⟨ha₁, hb₁, hab₁⟩ : a₁ ∈ Icc 0 1 ∧ b₁ ∈ Icc 0 1 ∧ (b₁ ∈ Ioo 0 1 ∨ a₁ = b₁) :=
    h₁
  obtain ⟨ha₂, hb₂, hab₂⟩ : a₂ ∈ Icc 0 1 ∧ b₂ ∈ Icc 0 1 ∧ (b₂ ∈ Ioo 0 1 ∨ a₂ = b₂) :=
    h₂
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hm ⊢
  obtain ⟨ha, hb, hab⟩ := hm
  lift s to ℝ≥0 using hs
  lift t to ℝ≥0 using ht
  have hst' : s + t = 1 := by exact_mod_cast hst
  -- The Bernoulli laws of the mixed parameters are the mixtures of the Bernoulli laws.
  have hμ := Probability.bernoulliMeasure_eq_smul_add_smul true false (p := ⟨a₁, ha₁⟩)
    (q := ⟨a₂, ha₂⟩) (r := ⟨_, ha⟩) hst' rfl
  have hν := Probability.bernoulliMeasure_eq_smul_add_smul true false (p := ⟨b₁, hb₁⟩)
    (q := ⟨b₂, hb₂⟩) (r := ⟨_, hb⟩) hst' rfl
  have key := klDiv_smul_add_smul_smul_add_smul_le
    (μ₁ := bernoulliMeasure true false ⟨a₁, ha₁⟩) (μ₂ := bernoulliMeasure true false ⟨a₂, ha₂⟩)
    (ν₁ := bernoulliMeasure true false ⟨b₁, hb₁⟩) (ν₂ := bernoulliMeasure true false ⟨b₂, hb₂⟩)
    s t
  rw [← hμ, ← hν, klDiv_bernoulliMeasure_bool ha hb hab, klDiv_bernoulliMeasure_bool ha₁ hb₁ hab₁,
    klDiv_bernoulliMeasure_bool ha₂ hb₂ hab₂] at key
  -- `key` is now the convexity inequality in `ℝ≥0∞`; move it to `ℝ`.
  have hsmul (r : ℝ≥0) (u : ℝ) :
      (r : ℝ≥0∞) * ENNReal.ofReal u = ENNReal.ofReal (r * u) := by
    rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hnn {a b : ℝ} (ha : a ∈ Icc 0 1) (hab : b ∈ Ioo 0 1 ∨ a = b) : 0 ≤ klBin a b := by
    obtain h | rfl := hab
    · exact klBin_nonneg ha h
    · simp
  have h₁ : 0 ≤ (s : ℝ) * klBin a₁ b₁ := mul_nonneg s.coe_nonneg (hnn ha₁ hab₁)
  have h₂ : 0 ≤ (t : ℝ) * klBin a₂ b₂ := mul_nonneg t.coe_nonneg (hnn ha₂ hab₂)
  rwa [hsmul s, hsmul t,
    ← ENNReal.ofReal_add h₁ h₂, ENNReal.ofReal_le_ofReal_iff (add_nonneg h₁ h₂)] at key

/-- **Affine lower bounds of the binary divergence.** For `(a, b)` in the domain of joint convexity
of `klBin` and `u, v > 0`, the function `a log u + (1 - a) log v - (b u + (1 - b) v - 1)`, affine in
`(a, b)`, is at most `klBin a b`. For `a, b ∈ (0, 1)` equality holds at `u = a / b` and
`v = (1 - a) / (1 - b)`. -/
theorem mul_log_add_mul_log_sub_le_klBin {a b u v : ℝ}
    (hab : (a, b) ∈ (Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} : Set (ℝ × ℝ)))
    (hu : 0 < u) (hv : 0 < v) :
    a * log u + (1 - a) * log v - (b * u + (1 - b) * v - 1) ≤ klBin a b := by
  -- each of the two terms of `klBin` satisfies the bound, by the Fenchel–Young inequality for
  -- `klFun`
  have key {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y = 0 → x = 0) (hw : 0 < w) :
      x * log w + x - y * w ≤ x * log (x / y) := by
    rcases hy.eq_or_lt with rfl | hy
    · simp [hxy rfl]
    have h := mul_le_mul_of_nonneg_left
      (mul_sub_exp_sub_one_le_klFun (div_nonneg hx hy.le) (log w)) hy.le
    rw [exp_log hw, mul_klFun_div hy.ne', mul_sub, ← mul_assoc, mul_div_cancel₀ _ hy.ne'] at h
    rw [mul_log_div _ hy.ne']
    linarith
  have h : 0 ≤ a ∧ 0 ≤ 1 - a ∧ 0 ≤ b ∧ 0 ≤ 1 - b ∧ (b = 0 → a = 0) ∧ (1 - b = 0 → 1 - a = 0) := by
    grind [mem_klBin_domain_iff.1 hab]
  obtain ⟨ha₀, ha₁, hb₀, hb₁, h₀, h₁⟩ := h
  rw [klBin_def]
  linarith [key ha₀ hb₀ h₀ hu, key ha₁ hb₁ h₁ hv]

/-- For `(a, b)` in the domain of joint convexity of `klBin`, the binary divergence `klBin a b` is
the supremum of its affine lower bounds `TauCeti.mul_log_add_mul_log_sub_le_klBin`. -/
theorem isLUB_mul_log_add_mul_log_sub_klBin {a b : ℝ}
    (hab : (a, b) ∈ (Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} : Set (ℝ × ℝ))) :
    IsLUB ((fun p : ℝ × ℝ ↦ a * log p.1 + (1 - a) * log p.2 - (b * p.1 + (1 - b) * p.2 - 1)) ''
      (Ioi 0 ×ˢ Ioi 0)) (klBin a b) := by
  refine ⟨forall_mem_image.2 fun p hp ↦ mul_log_add_mul_log_sub_le_klBin hab hp.1 hp.2,
    fun c hc ↦ le_of_not_gt fun hlt ↦ ?_⟩
  suffices ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
      c < a * log u + (1 - a) * log v - (b * u + (1 - b) * v - 1) by
    obtain ⟨u, v, hu, hv, huv⟩ := this
    exact huv.not_ge (hc ⟨(u, v), ⟨hu, hv⟩, rfl⟩)
  obtain ⟨ha, hb⟩ | h := hab
  swap
  · -- at the diagonal endpoints `klBin` vanishes, and so does the lower bound at `u = v = 1`
    refine ⟨1, 1, one_pos, one_pos, ?_⟩
    rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> simpa using hlt
  simp only at ha hb
  have ha' : 0 ≤ 1 - a := sub_nonneg.2 ha.2
  have hb' : 0 < 1 - b := sub_pos.2 hb.2
  set ε := (klBin a b - c) / 3 with hε_def
  have hε : 0 < ε := div_pos (sub_pos.2 hlt) three_pos
  -- increasing the numerators by `ε` keeps `u` and `v` positive for `a ∈ {0, 1}`
  have key {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x * log (x / y) ≤ x * log ((x + ε) / y) := by
    rcases hx.eq_or_lt with rfl | hx
    · simp
    · gcongr
      linarith
  refine ⟨(a + ε) / b, (1 - a + ε) / (1 - b), div_pos (add_pos_of_nonneg_of_pos ha.1 hε) hb.1,
    div_pos (add_pos_of_nonneg_of_pos ha' hε) hb', ?_⟩
  have h₁ := key ha.1 hb.1
  have h₂ := key ha' hb'
  rw [mul_div_cancel₀ _ hb.1.ne', mul_div_cancel₀ _ hb'.ne']
  rw [klBin_def] at hε_def
  linarith

/-- **Pinsker's inequality for the binary divergence**: `2 (a - b)² ≤ klBin a b` on the domain of
joint convexity of `klBin`. For `a ∈ [0, 1]` and `b ∈ {0, 1}` with `a ≠ b` it fails, since there
`klBin a b ≤ 0`. -/
theorem two_mul_sq_sub_le_klBin {a b : ℝ}
    (hab : (a, b) ∈ (Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} : Set (ℝ × ℝ))) :
    2 * (a - b) ^ 2 ≤ klBin a b := by
  obtain ⟨ha, hb⟩ | h := hab
  · have h := two_mul_sq_measureReal_sub_le_klDiv (μ := bernoulliMeasure true false ⟨a, ha⟩)
      (ν := bernoulliMeasure true false ⟨b, Ioo_subset_Icc_self hb⟩)
      (measurableSet_singleton true)
    rw [klDiv_bernoulliMeasure (measurableSet_singleton true) rfl (by simp) ha hb,
      ENNReal.ofReal_le_ofReal_iff (klBin_nonneg ha hb)] at h
    simpa using h
  · rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> simp

section Integral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsZeroOrProbabilityMeasure μ]
  {f g : α → ℝ}

/-- The domain `([0, 1] × (0, 1)) ∪ {(0, 0), (1, 1)}` of joint convexity of `klBin` is stable under
averages, although it is not closed: if `g` is integrable and `(f x, g x)` lies in it almost surely
under a probability measure, then the pair of the means of `f` and `g` lies in it. The function `f`
need not be measurable. For the zero measure the means are `(0, 0)`. -/
theorem _root_.MeasureTheory.Integrable.integral_mem_klBin_domain (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, (f x, g x) ∈ (Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} : Set (ℝ × ℝ))) :
    (∫ x, f x ∂μ, ∫ x, g x ∂μ) ∈
      (Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} : Set (ℝ × ℝ)) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  simp only [mem_klBin_domain_iff] at h ⊢
  have hfI : ∫ x, f x ∂μ ∈ Icc 0 1 :=
    ⟨integral_nonneg_of_ae (h.mono fun _ hx ↦ hx.1.1), (integral_mono_of_nonneg
      (h.mono fun _ hx ↦ hx.1.1) (integrable_const 1) (h.mono fun _ hx ↦ hx.1.2)).trans (by simp)⟩
  have hgI := (convex_Icc (0 : ℝ) 1).integral_mem isClosed_Icc (h.mono fun _ hx ↦ hx.2.1) hg
  refine ⟨hfI, hgI, ?_⟩
  -- a mean at an endpoint of `[0, 1]` forces the variable to be almost surely constant
  by_cases h01 : ∫ x, g x ∂μ = 0 ∨ ∫ x, g x ∂μ = 1
  · refine .inr (integral_congr_ae ?_)
    filter_upwards [h, hg.ae_eq_integral_of_integral_eq_zero_or_one (h.mono fun _ hx ↦ hx.2.1) h01]
      with x hx hgx
    refine hx.2.2.resolve_left fun h' ↦ ?_
    rw [hgx] at h'
    exact h01.elim h'.1.ne' h'.2.ne
  · rw [not_or] at h01
    exact .inl ⟨hgI.1.lt_of_ne' h01.1, hgI.2.lt_of_ne h01.2⟩

/-- **Jensen's inequality for the binary divergence**, through integrable lower bounds. If `f` is
integrable and `(f x, g x)` lies in the domain of joint convexity of `klBin` almost surely under a
probability measure (or the zero measure), then every `c < klBin (∫ f) (∫ g)` is less than the
integral of an integrable function that is almost surely at most `klBin (f x) (g x)`. Neither `g`
nor `klBin (f x) (g x)` need be integrable. -/
theorem _root_.MeasureTheory.Integrable.exists_integrable_le_klBin_of_lt_klBin_integral
    (hf : Integrable f μ)
    (h : ∀ᵐ x ∂μ, (f x, g x) ∈ (Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} : Set (ℝ × ℝ))) {c : ℝ}
    (hc : c < klBin (∫ x, f x ∂μ) (∫ x, g x ∂μ)) :
    ∃ φ : α → ℝ, Integrable φ μ ∧ (∀ᵐ x ∂μ, φ x ≤ klBin (f x) (g x)) ∧ c < ∫ x, φ x ∂μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact ⟨0, by simp, by simp, by simpa using hc⟩
  by_cases hg : Integrable g μ
  swap
  · -- the mean of `g` is the junk value `0`, where `klBin` is nonpositive
    have hfI : ∫ x, f x ∂μ ∈ Icc 0 1 := (convex_Icc 0 1).integral_mem isClosed_Icc
      (h.mono fun _ hx ↦ (mem_klBin_domain_iff.1 hx).1) hf
    refine ⟨0, integrable_zero _ _ _, h.mono fun x hx ↦ ?_, ?_⟩
    · simpa using mul_log_add_mul_log_sub_le_klBin hx one_pos one_pos
    · simpa using hc.trans_le (klBin_nonpos_of_eq_zero_or_one hfI (.inl (integral_undef hg)))
  obtain ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, huv⟩ :=
    (lt_isLUB_iff (isLUB_mul_log_add_mul_log_sub_klBin (hg.integral_mem_klBin_domain h))).1 hc
  have hf' : Integrable (fun x ↦ 1 - f x) μ := (integrable_const 1).sub hf
  have hg' : Integrable (fun x ↦ 1 - g x) μ := (integrable_const 1).sub hg
  have h₁ : Integrable (fun x ↦ f x * log u + (1 - f x) * log v) μ :=
    (hf.mul_const _).add (hf'.mul_const _)
  have h₂ : Integrable (fun x ↦ g x * u + (1 - g x) * v) μ :=
    (hg.mul_const _).add (hg'.mul_const _)
  have h₃ : Integrable (fun x ↦ g x * u + (1 - g x) * v - 1) μ := h₂.sub (integrable_const 1)
  refine ⟨fun x ↦ f x * log u + (1 - f x) * log v - (g x * u + (1 - g x) * v - 1), h₁.sub h₃,
    h.mono fun x hx ↦ mul_log_add_mul_log_sub_le_klBin hx hu hv, huv.trans_eq ?_⟩
  rw [integral_sub h₁ h₃, integral_sub h₂ (integrable_const 1),
    integral_add (hf.mul_const _) (hf'.mul_const _),
    integral_add (hg.mul_const _) (hg'.mul_const _)]
  simp only [integral_mul_const, integral_sub (integrable_const (1 : ℝ)) hf,
    integral_sub (integrable_const (1 : ℝ)) hg, integral_const, probReal_univ, one_smul]

end Integral

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

/-- **Data processing to an event.** For probability measures `P`, `Q` and any set `A`,
`ENNReal.ofReal (klBin (P.real A) (Q.real A)) ≤ klDiv P Q`: the binary divergence of the masses
of `A`, read in `ℝ≥0∞`, is at most the divergence of `P` from `Q`. The set need not be
measurable: its masses are those of a common measurable hull for `P + Q`. Where
`Q.real A ∈ {0, 1}`, `klBin` takes a junk value at most `0`, so the left side is `0`, even when
`P.real A` differs from `Q.real A` and the divergence of the two Bernoulli laws is infinite. -/
theorem ofReal_klBin_le_klDiv {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : Set X) :
    ENNReal.ofReal (klBin (P.real A) (Q.real A)) ≤ klDiv P Q := by
  set H := toMeasurable (P + Q) A
  have hH : MeasurableSet H := measurableSet_toMeasurable _ _
  have hfin : (P + Q) A ≠ ∞ := measure_ne_top _ _
  have hP : P.real A = P.real H := by simp [Measure.real, H, measure_toMeasurable_add_left hfin]
  have hQ : Q.real A = Q.real H := by simp [Measure.real, H, measure_toMeasurable_add_right hfin]
  rw [hP, hQ]
  have hlaw (R : Measure X) [IsProbabilityMeasure R] :=
    (hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := R) hH.nullMeasurableSet).map_eq
  have hmeas : Measurable (H.indicator (1 : X → ℝ)) := measurable_one.indicator hH
  have hle := klDiv_map_le (μ := P) (ν := Q) hmeas
  rw [hlaw P, hlaw Q] at hle
  exact ((measurableSet_singleton (1 : ℝ)).ofReal_klBin_le_klDiv_bernoulliMeasure rfl
    (by norm_num) ⟨P.real H, _⟩ ⟨Q.real H, _⟩).trans hle

/-- **Data processing to the mean of a `[0, 1]`-valued function**, for the binary divergence:
`ENNReal.ofReal (klBin (∫ g ∂P) (∫ g ∂Q)) ≤ klDiv P Q` for probability measures `P`, `Q`. It is
enough that `g` be measurable and have values in `[0, 1]` almost everywhere for `Q`. For the
indicator of an event this is `MeasureTheory.Measure.ofReal_klBin_le_klDiv`. If the mean under `P`
is in `[0, 1]`, as it is when `P ≪ Q`, the left side is `0` when the mean under `Q` is `0` or
`1`. -/
theorem ofReal_klBin_integral_le_klDiv {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {g : X → ℝ} (hg : AEMeasurable g Q)
    (h01 : ∀ᵐ x ∂Q, g x ∈ Icc 0 1) :
    ENNReal.ofReal (klBin (∫ x, g x ∂P) (∫ x, g x ∂Q)) ≤ klDiv P Q := by
  by_cases h : klDiv P Q = ∞
  · simp [h]
  have hac : P ≪ Q := (klDiv_ne_top_iff.1 h).1
  have hmem (R : Measure X) [IsProbabilityMeasure R] (hR : R ≪ Q) : ∫ x, g x ∂R ∈ I :=
    (convex_Icc (0 : ℝ) 1).integral_mem isClosed_Icc (hR.ae_le h01)
      (.of_mem_Icc 0 1 (hg.mono_ac hR) (hR.ae_le h01))
  exact ((measurableSet_singleton true).ofReal_klBin_le_klDiv_bernoulliMeasure rfl (by simp)
    ⟨_, hmem P hac⟩ ⟨_, hmem Q .rfl⟩).trans
    (P.klDiv_bernoulliMeasure_le_klDiv_of_eq_integral Q hg h01 rfl rfl true false)

/-- For probability measures `μ ≪ ν` and any set `s`, the pair of masses
`(μ.real s, ν.real s)` lies in the domain of joint convexity of `klBin` (`TauCeti.convexOn_klBin`):
absolute continuity rules out a reference mass `0` or `1` unless the two masses agree. The set
need not be measurable: its masses are those of a common measurable hull for `μ + ν`. -/
theorem mem_klBin_domain_of_absolutelyContinuous {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ ≪ ν)
    (s : Set α) : (μ.real s, ν.real s) ∈ Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} := by
  have hfin : (μ + ν) s ≠ ∞ := measure_ne_top _ _
  have hμ : μ.real s = μ.real (toMeasurable (μ + ν) s) := by
    simp [Measure.real, measure_toMeasurable_add_left hfin]
  have hν : ν.real s = ν.real (toMeasurable (μ + ν) s) := by
    simp [Measure.real, measure_toMeasurable_add_right hfin]
  rw [hμ, hν]
  have hs : MeasurableSet (toMeasurable (μ + ν) s) := measurableSet_toMeasurable _ _
  generalize toMeasurable (μ + ν) s = s at hs ⊢
  rcases (measureReal_nonneg : 0 ≤ ν.real s).eq_or_lt with hb0 | hb0
  · have h0 : μ.real s = 0 := by simp [Measure.real, h ((measureReal_eq_zero_iff).1 hb0.symm)]
    exact .inr (.inl (Prod.ext h0 hb0.symm))
  rcases (measureReal_le_one : ν.real s ≤ 1).eq_or_lt with hb1 | hb1
  · have h0 : ν sᶜ = 0 := by
      rw [← measureReal_eq_zero_iff, probReal_compl_eq_one_sub hs]
      exact sub_eq_zero.2 hb1.symm
    have h1 : μ.real sᶜ = 0 := by simp [Measure.real, h h0]
    rw [probReal_compl_eq_one_sub hs] at h1
    exact .inr (.inr (Set.mem_singleton_iff.2 (Prod.ext (by linarith) hb1)))
  exact .inl ⟨⟨measureReal_nonneg, measureReal_le_one⟩, hb0, hb1⟩

end MeasureTheory.Measure

namespace TauCeti

/-- **Bernoulli laws.** Let `0 < p < q < 1`, and let `r` be the point where the binary divergences
from `p` and from `q` agree, `r = log ((1 - p) / (1 - q)) / (log (q / p) + log ((1 - p) / (1 - q)))`
(`TauCeti.klBin_eq_klBin_iff_of_lt`). If a measurable set contains `x` but not `y`, the infimum
of `max (klDiv ξ Ber(x, y, p)) (klDiv ξ Ber(x, y, q))` over probability measures `ξ` is
`klBin r p`. -/
theorem _root_.MeasurableSet.iInf_max_klDiv_bernoulliMeasure {X : Type*} [MeasurableSpace X]
    {x y : X} {s : Set X} (hs : MeasurableSet s) (hx : x ∈ s) (hy : y ∉ s) {p q r : ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hpq : p < q) (hr : klBin r p = klBin r q) :
    ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ),
        max (klDiv ξ (bernoulliMeasure x y ⟨p, Ioo_subset_Icc_self hp⟩))
          (klDiv ξ (bernoulliMeasure x y ⟨q, Ioo_subset_Icc_self hq⟩)) =
      ENNReal.ofReal (klBin r p) := by
  have hrpq : r ∈ Ioo p q := by
    rw [(klBin_eq_klBin_iff_of_lt hp.1 hpq hq.2).1 hr]
    exact log_div_log_add_log_mem_Ioo hp.1 hpq hq.2
  have hr₀₁ : r ∈ Icc 0 1 := ⟨(hp.1.trans hrpq.1).le, (hrpq.2.trans hq.2).le⟩
  refine le_antisymm (iInf₂_le_of_le (bernoulliMeasure x y ⟨r, hr₀₁⟩) inferInstance ?_)
    (le_iInf₂ fun ξ _ ↦ ?_)
  · rw [klDiv_bernoulliMeasure hs hx hy hr₀₁ hp, klDiv_bernoulliMeasure hs hx hy hr₀₁ hq, ← hr,
      max_self]
  -- For every `ξ`, one of the two divergences of the law of the indicator of `s` is large enough.
  have hreal {c : ℝ} (hc : c ∈ Icc 0 1) : (bernoulliMeasure x y ⟨c, hc⟩).real s = c := by
    simp [bernoulliMeasure_real_apply_of_mem_of_notMem _ hs hx hy]
  rcases le_total r (ξ.real s) with h | h
  · refine le_max_of_le_left (le_trans ?_ (Measure.ofReal_klBin_le_klDiv ξ _ s))
    rw [hreal]
    exact ENNReal.ofReal_le_ofReal (monotoneOn_klBin_left hp ⟨hrpq.1.le, hr₀₁.2⟩
      ⟨hrpq.1.le.trans h, measureReal_le_one⟩ h)
  · refine le_max_of_le_right (le_trans ?_ (Measure.ofReal_klBin_le_klDiv ξ _ s))
    rw [hreal, hr]
    exact ENNReal.ofReal_le_ofReal (antitoneOn_klBin_left hq ⟨measureReal_nonneg, h.trans hrpq.2.le⟩
      ⟨hr₀₁.1, hrpq.2.le⟩ h)

end TauCeti
