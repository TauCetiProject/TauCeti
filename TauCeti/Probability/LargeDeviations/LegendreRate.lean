/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.Convex.Conjugate.Basic
public import TauCeti.Probability.LargeDeviations.Basic
import TauCeti.Analysis.Analytic.ExponentialIntegral
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.EffectiveDomain.Cover
import TauCeti.Analysis.Convex.EffectiveDomain.Infimum
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The Cramér rate: logarithmic moment generating functions and their Legendre transforms

For a measure `ν` on a real inner product space `E`, the logarithmic moment generating function
`ν.logMGF t = log ∫ exp ⟪t, x⟫ dν(x)` takes values in `EReal`: it is `⊤` where the exponential
moment is infinite, so it never takes the junk value of Mathlib's real `cgf`. The Legendre
transform `TauCeti.Probability.legendreRate Λ x = sup_t (⟪t, x⟫ - Λ t)` of `Λ : E → EReal` is
Tau Ceti's `fenchelConjugate` for the inner product pairing, truncated below at `0` into `ℝ≥0∞`;
the truncation is invisible when `Λ 0 ≤ 0`, in particular for `Λ = ν.logMGF` with `ν univ ≤ 1`.
The measure `ν.sampleMeanLaw n` is the image of the product measure `ν ^ (n + 1)` under the mean
`x ↦ (n + 1)⁻¹ ∑ i, x i`. For a probability law `ν` it is the law of the mean of `n + 1` independent
observations from `ν`.

The Legendre transform of any `Λ` is lower semicontinuous with a convex epigraph, and in finite
dimension it is a good rate function as soon as `Λ` is finite near `0`; `ν.logMGF` has a convex
epigraph by Hölder's inequality. For an integrable probability law the transform of `ν.logMGF`
vanishes at the mean, by Jensen's inequality. A bound on `⟪t, v⟫` throughout the effective
domain of `Λ` controls how much its transform can increase under translation by `v`,
subject to the truncation at zero.

## Main definitions

* `MeasureTheory.Measure.logMGF ν t`: the extended-real logarithmic moment generating function.
* `TauCeti.Probability.legendreRate Λ x`: the Legendre transform, truncated at `0`.
* `MeasureTheory.Measure.sampleMeanLaw ν n`: the image of the product of `n + 1` copies of `ν` under
  the mean, for a probability law `ν` the law of the mean of `n + 1` independent observations.

## Main results

* `TauCeti.Probability.lowerSemicontinuous_legendreRate`,
  `TauCeti.Probability.convex_epigraph_legendreRate`, `TauCeti.Probability.coe_legendreRate`:
  the Legendre transform is lower semicontinuous with a convex epigraph, and equals the
  untruncated conjugate when `Λ 0 ≤ 0`.
* `TauCeti.Probability.legendreRate_le_iff`, `TauCeti.Probability.coe_legendreRate_le_iff`,
  `TauCeti.Probability.legendreRate_eq_zero_iff`: upper bounds on the Legendre transform, and its
  zeros, through the terms `⟪t, x⟫ - Λ t`.
* `TauCeti.Probability.coe_legendreRate_add_le_of_forall_inner_le`: if `⟪t, v⟫ ≤ r` whenever
  `Λ t ≠ ⊤`, then `legendreRate Λ y + r` bounds the rate at `y + v` whenever the bound is
  nonnegative.
* `TauCeti.Probability.isGoodRateFunction_legendreRate`: in finite dimension, if `0` is an
  interior point of `{t | Λ t < ⊤}`, then `legendreRate Λ` is a good rate function.
* `MeasureTheory.Measure.convex_epigraph_logMGF`,
  `MeasureTheory.Measure.lowerSemicontinuous_logMGF`: `ν.logMGF` has a convex epigraph and is lower
  semicontinuous.
* `TauCeti.Probability.convex_epigraph_inv_mul_log_lintegral_exp`: each normalized logarithmic
  moment generating function has a convex real epigraph.
* `MeasureTheory.Measure.lowerSemicontinuous_legendreRate_logMGF`,
  `MeasureTheory.Measure.isGoodRateFunction_legendreRate_logMGF`: these facts for the Cramér rate
  `legendreRate ν.logMGF`.
* `TauCeti.Probability.biInf_Ioi_legendreRate_le`: on `ℝ`, if the Legendre transform is finite
  somewhere beyond `x`, then its infimum over `(x, ∞)` is at most its value at `x`.
* `MeasureTheory.Measure.logMGF_mono`, `MeasureTheory.Measure.logMGF_smul`,
  `MeasureTheory.Measure.sampleMeanLaw_mono`, `MeasureTheory.Measure.sampleMeanLaw_smul`: `ν.logMGF`
  and `ν.sampleMeanLaw n` for larger and for scaled measures.
* `TauCeti.Probability.coe_legendreRate_le_add_const`: adding a constant `r ≥ 0` to `Λ` lowers the
  Legendre transform by at most `r`.
* `MeasureTheory.Measure.coe_legendreRate_logMGF_le_add`: scaling a measure by `c ≥ 1` lowers its
  Cramér rate by at most `log c`.
* `MeasureTheory.Measure.coe_mul_log_lintegral_exp_div_sampleMeanLaw`: the logarithmic moment
  generating function of the sample means, normalized as in the Gärtner–Ellis theorem.
* `MeasureTheory.Measure.logMGF_lt_top_iff`, `MeasureTheory.Measure.logMGF_eq_cgf`: `ν.logMGF t < ⊤`
  exactly when `exp ⟪t, ·⟫` is integrable; for a nonzero measure it is then Mathlib's real `cgf`.
* `MeasureTheory.Measure.inner_integral_le_logMGF`,
  `MeasureTheory.Measure.legendreRate_logMGF_integral`: Jensen's inequality
  `⟪t, m⟫ ≤ ν.logMGF t` at the mean `m` of an integrable probability law, so that its Cramér
  rate vanishes at `m`.
* `MeasureTheory.Measure.logMGF_sampleMeanLaw_smul`: the logarithmic moment generating
  function of a sample mean at a scaled argument.
* `MeasureTheory.Measure.pow_measure_le_sampleMeanLaw_of_convex`: `ν.sampleMeanLaw n` gives a convex
  set `s` mass at least `ν s ^ (n + 1)`.
* `MeasureTheory.Measure.iSup_logMGF_restrict_closedBall`: the logarithmic moment generating
  functions of the restrictions to balls have that of the measure as their supremum.
* `MeasureTheory.Measure.differentiable_toReal_logMGF`: for a measure `ν` with bounded support, the
  real-valued function `t ↦ (ν.logMGF t).toReal` is differentiable.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition,
  Springer, 1998, Lemmas 2.2.5, 2.2.20 and 2.2.31, and (2.2.11)–(2.2.12).
* O. Kallenberg, *Foundations of Modern Probability*, third edition, Springer, 2021,
  Theorem 24.3.

The goodness argument follows `CKMA.isGoodRateFunction_cramerRate` in lean-CKMA
(<https://github.com/bjbraams/lean-CKMA>), file
`CKMA/Probability/LargeDeviations/Cramer.lean`, which treats the real line and random variables;
it is adapted here, with AI assistance (Claude), to laws on inner product spaces.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### The Legendre transform -/

namespace TauCeti.Probability

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Legendre transform `x ↦ sup_t (⟪t, x⟫ - Λ t)` of `Λ : E → EReal`, Tau Ceti's
`fenchelConjugate` for the inner product pairing, truncated below at `0` into `ℝ≥0∞`. The
truncation is invisible when `Λ 0 ≤ 0` (`TauCeti.Probability.coe_legendreRate`). -/
def legendreRate (Λ : E → EReal) (x : E) : ℝ≥0∞ :=
  (fenchelConjugate (innerₗ E) Λ x).toENNReal

/-- The defining formula of the Legendre transform. -/
theorem legendreRate_def (Λ : E → EReal) (x : E) :
    legendreRate Λ x = (fenchelConjugate (innerₗ E) Λ x).toENNReal :=
  (rfl)

/-- As an extended real, the Legendre transform is the positive part of the conjugate. -/
theorem coe_legendreRate_eq_max (Λ : E → EReal) (x : E) :
    (legendreRate Λ x : EReal) = max 0 (fenchelConjugate (innerₗ E) Λ x) :=
  EReal.coe_toENNReal_eq_max

/-- If `Λ 0 ≤ 0`, the conjugate of `Λ` is nonnegative, so the Legendre transform is the
untruncated conjugate. -/
theorem coe_legendreRate {Λ : E → EReal} (hΛ : Λ 0 ≤ 0) (x : E) :
    (legendreRate Λ x : EReal) = fenchelConjugate (innerₗ E) Λ x := by
  refine EReal.coe_toENNReal ((?_ : (0 : EReal) ≤ (innerₗ E 0 x : EReal) - Λ 0).trans
    (sub_le_fenchelConjugate _ _ _ _))
  rw [map_zero, LinearMap.zero_apply, EReal.coe_zero, zero_sub]
  exact EReal.le_neg.2 (by simpa using hΛ)

/-- An extended real `a` bounds the Legendre transform at `x` exactly when it is nonnegative and
bounds `⟪t, x⟫ - Λ t` for every `t`. -/
theorem coe_legendreRate_le_iff {Λ : E → EReal} {x : E} {a : EReal} :
    (legendreRate Λ x : EReal) ≤ a ↔ 0 ≤ a ∧ ∀ t, (⟪t, x⟫ : EReal) - Λ t ≤ a := by
  simp only [coe_legendreRate_eq_max, max_le_iff, fenchelConjugate_le_iff, innerₗ_apply_apply]

/-- The Legendre transform at `x` bounds `⟪t, x⟫ - Λ t` from above, for every `t`. -/
theorem sub_le_coe_legendreRate (Λ : E → EReal) (t x : E) :
    (⟪t, x⟫ : EReal) - Λ t ≤ legendreRate Λ x :=
  (coe_legendreRate_le_iff.1 le_rfl).2 t

/-- Adding a constant `r ≥ 0` to `Λ` lowers the Legendre transform by at most `r`. -/
theorem coe_legendreRate_le_add_const (Λ : E → EReal) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    (legendreRate Λ x : EReal) ≤ legendreRate (fun t ↦ Λ t + (r : EReal)) x + r := by
  rw [coe_legendreRate_eq_max, coe_legendreRate_eq_max, fenchelConjugate_add_const]
  refine max_le (add_nonneg (le_max_left _ _) (EReal.coe_nonneg.2 hr)) ?_
  calc fenchelConjugate (innerₗ E) Λ x
      = fenchelConjugate (innerₗ E) Λ x - (r : EReal) + r := EReal.sub_add_cancel.symm
    _ ≤ _ := add_le_add (le_max_right _ _) le_rfl

/-- If `⟪t, v⟫ ≤ r` throughout the effective domain of `Λ`, then `legendreRate Λ y + r`
bounds the rate at `y + v` whenever this bound is nonnegative. -/
theorem coe_legendreRate_add_le_of_forall_inner_le {Λ : E → EReal} {v : E} {r : ℝ} (y : E)
    (hr : 0 ≤ (legendreRate Λ y : EReal) + r) (h : ∀ t, Λ t ≠ ⊤ → ⟪t, v⟫ ≤ r) :
    (legendreRate Λ (y + v) : EReal) ≤ (legendreRate Λ y : EReal) + r := by
  refine coe_legendreRate_le_iff.2 ⟨hr, fun t ↦ ?_⟩
  by_cases ht : Λ t = ⊤
  · simp [ht]
  rw [inner_add_right, EReal.coe_add, sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
  exact add_le_add (sub_le_coe_legendreRate Λ t y) (EReal.coe_le_coe_iff.2 (h t ht))

/-- An extended nonnegative real `α` bounds the Legendre transform at `x` exactly when it
bounds `⟪t, x⟫ - Λ t` for every `t`. -/
theorem legendreRate_le_iff {Λ : E → EReal} {x : E} {α : ℝ≥0∞} :
    legendreRate Λ x ≤ α ↔ ∀ t, (⟪t, x⟫ : EReal) - Λ t ≤ α := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, coe_legendreRate_le_iff,
    and_iff_right (EReal.coe_ennreal_nonneg α)]

/-- The Legendre transform vanishes at `x` exactly when `⟪t, x⟫ ≤ Λ t` for every `t`. -/
theorem legendreRate_eq_zero_iff {Λ : E → EReal} {x : E} :
    legendreRate Λ x = 0 ↔ ∀ t, (⟪t, x⟫ : EReal) ≤ Λ t := by
  simp only [← nonpos_iff_eq_zero, legendreRate_le_iff, EReal.coe_ennreal_zero, EReal.sub_nonpos]

/-- The Legendre transform is lower semicontinuous. -/
theorem lowerSemicontinuous_legendreRate (Λ : E → EReal) :
    LowerSemicontinuous (legendreRate Λ) :=
  EReal.continuous_toENNReal.comp_lowerSemicontinuous
    (lowerSemicontinuous_fenchelConjugate_innerₗ Λ) fun _ _ h ↦ EReal.toENNReal_le_toENNReal h

/-- The Legendre transform has a convex real epigraph. -/
theorem convex_epigraph_legendreRate (Λ : E → EReal) :
    Convex ℝ {p : E × ℝ | (legendreRate Λ p.1 : EReal) ≤ p.2} := by
  have h : {p : E × ℝ | (legendreRate Λ p.1 : EReal) ≤ p.2} =
      {p : E × ℝ | 0 ≤ p.2} ∩ {p | fenchelConjugate (innerₗ E) Λ p.1 ≤ p.2} := by
    ext p
    simp [coe_legendreRate_eq_max]
  rw [h]
  exact (convex_halfSpace_ge (LinearMap.snd ℝ E ℝ).isLinear 0).inter
    (convex_epigraph_fenchelConjugate _ _)

/-- If `Λ t ≤ r` and the Legendre transform at `x` is at most `α < ∞`, then
`⟪t, x⟫ ≤ r + α`. -/
theorem inner_le_add_of_legendreRate_le {Λ : E → EReal} {t x : E} {r : ℝ} (hΛ : Λ t ≤ r)
    {α : ℝ≥0∞} (hα : α ≠ ∞) (hx : legendreRate Λ x ≤ α) : ⟪t, x⟫ ≤ r + α.toReal := by
  have h : ((⟪t, x⟫ - r : ℝ) : EReal) ≤ (α.toReal : EReal) :=
    calc ((⟪t, x⟫ - r : ℝ) : EReal) = (⟪t, x⟫ : EReal) - r := by rw [EReal.coe_sub]
      _ ≤ (⟪t, x⟫ : EReal) - Λ t := EReal.sub_le_sub le_rfl hΛ
      _ ≤ legendreRate Λ x := sub_le_coe_legendreRate Λ t x
      _ ≤ (α.toReal : EReal) := by
          rw [EReal.coe_ennreal_toReal hα]; exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hx
  have := EReal.coe_le_coe_iff.1 h
  linarith

end Seminormed

/-- **Goodness of the Legendre transform.** In finite dimension, if `0` is an interior point
of `{t | Λ t < ⊤}`, then `legendreRate Λ` is a good rate function. -/
theorem isGoodRateFunction_legendreRate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : E → EReal}
    (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) : IsGoodRateFunction (legendreRate Λ) := by
  refine ⟨lowerSemicontinuous_legendreRate Λ, fun α hα ↦ ?_⟩
  obtain ⟨J, _, R, w, r, hr, hcover⟩ :=
    exists_closedBall_compl_subset_iUnion_inner h0 (α.toReal + 1)
  refine (isCompact_closedBall 0 R).of_isClosed_subset
    ((lowerSemicontinuous_legendreRate Λ).isClosed_preimage α) fun x hx ↦ ?_
  by_contra hout
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover hout)
  rw [mem_ofPred_eq] at hj
  linarith [inner_le_add_of_legendreRate_le (hr j) hα hx]

/-- If a Legendre transform on `ℝ` is finite at some point beyond `x`, then its infimum over
`(x, ∞)` is at most its value at `x`, by convexity. -/
theorem biInf_Ioi_legendreRate_le {Λ : ℝ → EReal} {x y : ℝ} (hxy : x < y)
    (hy : legendreRate Λ y ≠ ∞) : ⨅ z ∈ Ioi x, legendreRate Λ z ≤ legendreRate Λ x := by
  have h := (convex_epigraph_legendreRate Λ).biInf_openSegment_le_of_convex_epigraph
    (f := fun z ↦ (legendreRate Λ z : EReal)) (x := x) (y := y) (by simpa using hy)
  rw [openSegment_eq_Ioo hxy] at h
  exact EReal.coe_ennreal_le_coe_ennreal_iff.1 (le_trans (le_iInf₂ fun z hz ↦
    EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _ hz.1)) h)

end TauCeti.Probability

/-! ### The logarithmic moment generating function -/

namespace MeasureTheory.Measure

open TauCeti TauCeti.Probability

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {ν : Measure E}

/-- The logarithmic moment generating function `t ↦ log ∫ exp ⟪t, x⟫ dν(x)` with values in
`EReal`: it is `⊤` where the exponential moment is infinite. -/
def logMGF (ν : Measure E) (t : E) : EReal :=
  ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp ⟪t, x⟫) ∂ν)

/-- The defining formula of the logarithmic moment generating function. -/
theorem logMGF_def (ν : Measure E) (t : E) :
    ν.logMGF t = ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp ⟪t, x⟫) ∂ν) :=
  (rfl)

/-- At `t = 0` the logarithmic moment generating function is the logarithm of the total mass;
it vanishes for a probability law. -/
@[simp]
theorem logMGF_zero (ν : Measure E) : ν.logMGF 0 = ENNReal.log (ν univ) := by
  simp [logMGF_def]

/-- The logarithmic moment generating function is monotone in the measure. -/
theorem logMGF_mono {ν ν' : Measure E} (h : ν ≤ ν') (t : E) : ν.logMGF t ≤ ν'.logMGF t := by
  simp only [logMGF_def]
  exact ENNReal.log_monotone (lintegral_mono' h le_rfl)

/-- Scaling the measure by `c` adds `log c` to the logarithmic moment generating function. -/
theorem logMGF_smul (c : ℝ≥0∞) (ν : Measure E) (t : E) :
    (c • ν).logMGF t = ENNReal.log c + ν.logMGF t := by
  rw [logMGF_def, lintegral_smul_measure, smul_eq_mul, ENNReal.log_mul_add, logMGF_def]

/-- The logarithmic moment generating function is at most `r` exactly when the exponential
moment is at most `exp r`. -/
theorem logMGF_le_coe_iff (t : E) (r : ℝ) :
    ν.logMGF t ≤ r ↔ ∫⁻ x, ENNReal.ofReal (Real.exp ⟪t, x⟫) ∂ν ≤ ENNReal.ofReal (Real.exp r) := by
  rw [logMGF_def, ← EReal.exp_coe, ← ENNReal.log_le_log_iff, EReal.log_exp]

/-- The logarithmic moment generating function is at least `r` exactly when the exponential
moment is at least `exp r`. -/
theorem coe_le_logMGF_iff (t : E) (r : ℝ) :
    r ≤ ν.logMGF t ↔ ENNReal.ofReal (Real.exp r) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ⟪t, x⟫) ∂ν := by
  rw [logMGF_def, ← EReal.exp_coe, ← ENNReal.log_le_log_iff, EReal.log_exp]

/-- Scaling a measure by `c ≥ 1` lowers its Cramér rate by at most `log c`. -/
theorem coe_legendreRate_logMGF_le_add {c : ℝ≥0} (hc : 1 ≤ c) (ν : Measure E) (x : E) :
    (legendreRate ν.logMGF x : EReal) ≤ legendreRate (c • ν).logMGF x + (Real.log c : EReal) := by
  have hc₀ : 0 < (c : ℝ) := zero_lt_one.trans_le hc
  have hΛ : (c • ν).logMGF = fun t ↦ ν.logMGF t + (Real.log c : EReal) := by
    funext t
    rw [← ENNReal.log_ofReal_of_pos hc₀, ENNReal.ofReal_coe_nnreal, add_comm, ← logMGF_smul,
      Measure.coe_nnreal_smul]
  rw [hΛ]
  exact coe_legendreRate_le_add_const ν.logMGF (Real.log_nonneg hc) x

variable [OpensMeasurableSpace E]

/-- For a nonzero measure the logarithmic moment generating function never takes the value
`⊥`, since the exponential moment is positive. -/
theorem logMGF_ne_bot [NeZero ν] (t : E) : ν.logMGF t ≠ ⊥ := by
  rw [logMGF_def, Ne, ENNReal.log_eq_bot_iff, lintegral_eq_zero_iff (by fun_prop)]
  intro h
  have hfalse : ∀ᵐ _ ∂ν, False := h.mono fun _ hx ↦ by
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
    exact (Real.exp_pos _).not_ge hx
  exact NeZero.ne ν (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hfalse))

/-- The logarithmic moment generating function is less than `⊤` at `t` exactly when
`exp ⟪t, ·⟫` is integrable. -/
theorem logMGF_lt_top_iff {t : E} :
    ν.logMGF t < ⊤ ↔ Integrable (fun x ↦ Real.exp ⟪t, x⟫) ν := by
  rw [Integrable, and_iff_right (by fun_prop),
    hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), lt_top_iff_ne_top,
    lt_top_iff_ne_top, logMGF_def, Ne, ENNReal.log_eq_top_iff]

/-- The logarithmic moment generating function is `⊤` at `t` exactly when `exp ⟪t, ·⟫` is not
integrable. -/
theorem logMGF_eq_top_iff {t : E} :
    ν.logMGF t = ⊤ ↔ ¬Integrable (fun x ↦ Real.exp ⟪t, x⟫) ν := by
  rw [← logMGF_lt_top_iff, lt_top_iff_ne_top, not_not]

omit [OpensMeasurableSpace E] in
/-- Where `exp ⟪t, ·⟫` is integrable for a nonzero measure, the logarithmic moment generating
function is Mathlib's real cumulant generating function of `⟪t, ·⟫` at `1`. -/
theorem logMGF_eq_cgf [NeZero ν] {t : E} (ht : Integrable (fun x ↦ Real.exp ⟪t, x⟫) ν) :
    ν.logMGF t = ProbabilityTheory.cgf (fun x ↦ ⟪t, x⟫) ν 1 := by
  have ht' : Integrable (fun x ↦ Real.exp (1 * ⟪t, x⟫)) ν := by simpa using ht
  rw [logMGF_def, ← ofReal_integral_eq_lintegral_ofReal ht
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), ProbabilityTheory.cgf,
    ← ENNReal.log_ofReal_of_pos (ProbabilityTheory.mgf_pos' (NeZero.ne ν) ht'),
    ProbabilityTheory.mgf]
  simp only [one_mul]

/-- On the real line, where `exp (t * ·)` is integrable for a nonzero measure, the logarithmic
moment generating function is Mathlib's cumulant generating function `cgf id μ t`. -/
theorem logMGF_eq_cgf_id {μ : Measure ℝ} [NeZero μ] {t : ℝ}
    (ht : Integrable (fun x ↦ Real.exp (t * x)) μ) :
    μ.logMGF t = ProbabilityTheory.cgf id μ t := by
  rw [logMGF_eq_cgf (by simpa [RCLike.inner_apply, mul_comm] using ht)]
  simp [ProbabilityTheory.cgf, ProbabilityTheory.mgf, RCLike.inner_apply, mul_comm]

variable (ν) in
/-- **The logarithmic moment generating function is lower semicontinuous**, by Fatou's lemma, for
any measure `ν`. -/
theorem lowerSemicontinuous_logMGF : LowerSemicontinuous ν.logMGF :=
  ENNReal.continuous_log.comp_lowerSemicontinuous
    (fun _ ↦ TauCeti.lowerSemicontinuousAt_lintegral (fun _ ↦ by fun_prop)
      (ae_of_all _ fun _ ↦ (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous _))
    ENNReal.log_monotone

variable (ν) in
/-- The logarithmic moment generating function has a convex real epigraph
`{p : E × ℝ | ν.logMGF p.1 ≤ p.2}` for any measure `ν`. -/
theorem convex_epigraph_logMGF :
    Convex ℝ {p : E × ℝ | ν.logMGF p.1 ≤ p.2} := by
  refine TauCeti.convex_epigraph_iff.2 fun t s r u ht hs a b ha hb hab ↦ ?_
  rw [logMGF_le_coe_iff] at ht hs ⊢
  have hpow (c : ℝ) {a : ℝ} (ha : 0 ≤ a) :
      ENNReal.ofReal (Real.exp c) ^ a = ENNReal.ofReal (Real.exp (a * c)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos c).le ha, ← Real.exp_mul, mul_comm]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp ⟪a • t + b • s, x⟫) ∂ν
      ≤ (∫⁻ x, ENNReal.ofReal (Real.exp ⟪t, x⟫) ∂ν) ^ a *
          (∫⁻ x, ENNReal.ofReal (Real.exp ⟪s, x⟫) ∂ν) ^ b := by
        simpa only [inner_add_left, real_inner_smul_left] using
          TauCeti.lintegral_ofReal_exp_mul_add_mul_le (by fun_prop) (by fun_prop) ha hb hab
    _ ≤ ENNReal.ofReal (Real.exp r) ^ a * ENNReal.ofReal (Real.exp u) ^ b := by gcongr
    _ = ENNReal.ofReal (Real.exp (a * r + b * u)) := by
        rw [hpow _ ha, hpow _ hb, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- For `c ≥ 0`, the normalized logarithmic moment generating function
`t ↦ c⁻¹ log ∫ exp (c ⟪t, x⟫) dν(x)` of any measure `ν` has a convex real epigraph. For `c = 0`
this is the zero function, since `c⁻¹ = 0`. -/
theorem _root_.TauCeti.Probability.convex_epigraph_inv_mul_log_lintegral_exp
    {c : ℝ} (hc : 0 ≤ c) (ν : Measure E) :
    Convex ℝ {p : E × ℝ | ((c⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (c * ⟪p.1, x⟫)) ∂ν) ≤ p.2} := by
  obtain rfl | hc := hc.eq_or_lt
  · simpa using (convex_halfSpace_ge (LinearMap.snd ℝ E ℝ).isLinear 0)
  -- The epigraph is the preimage of the epigraph of `ν.logMGF` under the scaling by `c`.
  convert (ν.convex_epigraph_logMGF).linear_preimage (c • LinearMap.id : E × ℝ →ₗ[ℝ] E × ℝ)
    using 1
  ext ⟨t, r⟩
  simp only [mem_ofPred_eq, mem_preimage, LinearMap.smul_apply, LinearMap.id_apply,
    Prod.smul_mk, smul_eq_mul, Measure.logMGF_def, real_inner_smul_left]
  rw [EReal.coe_mul, EReal.le_coe_mul_iff_coe_inv_mul_le hc]

variable (ν) in
/-- **The Cramér rate is a convex rate function.** For a measure of total mass at most `1`,
the Legendre transform of `ν.logMGF` is lower semicontinuous with a convex real epigraph, it
equals the untruncated Fenchel conjugate of `ν.logMGF`, and `ν.logMGF` has a convex real
epigraph. -/
theorem lowerSemicontinuous_legendreRate_logMGF (hν : ν univ ≤ 1) :
    LowerSemicontinuous (legendreRate ν.logMGF) ∧
      Convex ℝ {p : E × ℝ | (legendreRate ν.logMGF p.1 : EReal) ≤ p.2} ∧
      (∀ x, ((legendreRate ν.logMGF x : ℝ≥0∞) : EReal) =
        fenchelConjugate (innerₗ E) ν.logMGF x) ∧
      Convex ℝ {p : E × ℝ | ν.logMGF p.1 ≤ p.2} :=
  ⟨lowerSemicontinuous_legendreRate _, convex_epigraph_legendreRate _,
    coe_legendreRate (by simpa using ENNReal.log_monotone hν), convex_epigraph_logMGF ν⟩

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- **The Cramér rate is good** in finite dimension when the exponential moments are finite near
`0`. -/
theorem isGoodRateFunction_legendreRate_logMGF [FiniteDimensional ℝ E] (ν : Measure E)
    (h0 : (0 : E) ∈ interior {t | ν.logMGF t < ⊤}) :
    IsGoodRateFunction (legendreRate ν.logMGF) :=
  isGoodRateFunction_legendreRate h0

variable [CompleteSpace E] {ν : Measure E} [IsProbabilityMeasure ν]

/-- **Jensen's inequality** for the logarithmic moment generating function: for an integrable
probability law with mean `m`, `⟪t, m⟫ ≤ ν.logMGF t`. -/
theorem inner_integral_le_logMGF (hν : Integrable id ν) (t : E) :
    (⟪t, ∫ x, x ∂ν⟫ : EReal) ≤ ν.logMGF t := by
  rw [coe_le_logMGF_iff]
  by_cases htop : ∫⁻ x, ENNReal.ofReal (Real.exp ⟪t, x⟫) ∂ν = ⊤
  · simp [htop]
  -- `exp ⟪t, ·⟫` is a.e. strongly measurable since `id` is, and has finite integral.
  have hint : Integrable (fun x ↦ Real.exp ⟪t, x⟫) ν :=
    ⟨(Real.continuous_exp.comp (continuous_const.inner continuous_id)).comp_aestronglyMeasurable
      hν.1, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).2
      (lt_top_iff_ne_top.2 htop)⟩
  have hJ : Real.exp (∫ x, ⟪t, x⟫ ∂ν) ≤ ∫ x, Real.exp ⟪t, x⟫ ∂ν :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) (hν.const_inner t) hint
  have hi : ∫ x, ⟪t, x⟫ ∂ν = ⟪t, ∫ x, x ∂ν⟫ := integral_inner hν t
  rw [hi] at hJ
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal hJ

variable (ν) in
/-- **The Cramér rate vanishes at the mean** of an integrable probability law. -/
theorem legendreRate_logMGF_integral (hν : Integrable id ν) :
    legendreRate ν.logMGF (∫ x, x ∂ν) = 0 :=
  legendreRate_eq_zero_iff.2 (inner_integral_le_logMGF hν)

end Normed

section BoundedSupport

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- **The logarithmic moment generating functions of the restrictions to balls** of radius `k`
about `0` have the supremum `ν.logMGF`. -/
theorem iSup_logMGF_restrict_closedBall (ν : Measure E) (t : E) :
    ⨆ k : ℕ, (ν.restrict (Metric.closedBall 0 k)).logMGF t = ν.logMGF t := by
  have hd : Directed (· ⊆ ·) fun k : ℕ ↦ Metric.closedBall (0 : E) k :=
    directed_of_isDirected_le fun _ _ h ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.2 h)
  simp only [logMGF_def]
  rw [← setLIntegral_univ, ← Metric.iUnion_closedBall_nat (0 : E),
    setLIntegral_iUnion_of_directed _ hd]
  exact (ENNReal.logOrderIso.map_iSup _).symm

/-- The exponential moments of a finite measure with bounded support are finite. -/
theorem logMGF_lt_top_of_ae_norm_le {ν : Measure E} [IsFiniteMeasure ν] {K : ℝ}
    (hK : ∀ᵐ x ∂ν, ‖x‖ ≤ K) (t : E) :
    ν.logMGF t < ⊤ := by
  rw [logMGF_def, lt_top_iff_ne_top, Ne, ENNReal.log_eq_top_iff, ← Ne, ← lt_top_iff_ne_top]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp ⟪t, x⟫) ∂ν
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (‖t‖ * K)) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hK] with x hx
        gcongr
        exact (real_inner_le_norm t x).trans (by gcongr)
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)

end Seminormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- **For a measure `ν` with bounded support, `t ↦ (ν.logMGF t).toReal` is differentiable.** If `ν`
is finite and not zero, then `ν.logMGF` takes only real values, and this is the logarithmic moment
generating function itself. For `ν = 0` that function is identically `⊥`, and for a measure `ν` of
infinite mass it is identically `⊤`; its real value is then `0` everywhere. -/
theorem differentiable_toReal_logMGF [OpensMeasurableSpace E] [SecondCountableTopology E]
    {ν : Measure E} {K : ℝ} (hK : ∀ᵐ x ∂ν, ‖x‖ ≤ K) :
    Differentiable ℝ fun t ↦ (ν.logMGF t).toReal := by
  have h (t : E) : (ν.logMGF t).toReal = Real.log (∫ x, Real.exp ⟪t, x⟫ ∂ν) := by
    rw [logMGF_def, ENNReal.toReal_log, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (by fun_prop)]
  simp only [h]
  by_cases hν : IsFiniteMeasure ν
  swap
  · have h₀ (t : E) : ∫ x, Real.exp ⟪t, x⟫ ∂ν = 0 :=
      integral_exp_inner_eq_zero_of_not_isFiniteMeasure (T := id) hK hν t
    simp [h₀]
  rcases eq_zero_or_neZero ν with rfl | _
  · simp
  intro t
  have hd := hasFDerivAt_integral_exp_inner_smul (T := id) aestronglyMeasurable_id hK
    (integrable_const (1 : ℝ)) t
  simp only [id_eq, smul_eq_mul, mul_one] at hd
  exact hd.differentiableAt.log
    (integral_exp_pos (integrable_exp_inner aestronglyMeasurable_id hK t)).ne'

end BoundedSupport

/-! ### Sample means -/

section SampleMean

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The image of the product measure of `n + 1` copies of `ν` under the mean
`x ↦ (n + 1)⁻¹ ∑ i, x i`. For a probability law `ν` it is the law of the mean of `n + 1` independent
observations from `ν`. -/
def sampleMeanLaw (ν : Measure E) (n : ℕ) : Measure E :=
  (Measure.pi fun _ : Fin (n + 1) ↦ ν).map fun x ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, x i

/-- The defining formula of `ν.sampleMeanLaw n`. -/
theorem sampleMeanLaw_def (ν : Measure E) (n : ℕ) :
    ν.sampleMeanLaw n =
      (Measure.pi fun _ : Fin (n + 1) ↦ ν).map fun x ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, x i :=
  (rfl)

instance (ν : Measure E) (n : ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.sampleMeanLaw n) := by
  rw [sampleMeanLaw_def]
  infer_instance

instance (ν : Measure E) (n : ℕ) [IsFiniteMeasure ν] : IsFiniteMeasure (ν.sampleMeanLaw n) := by
  rw [sampleMeanLaw_def]
  infer_instance

/-- For `n = 0`, the mean of one point, `ν.sampleMeanLaw n` is `ν`. -/
@[simp]
theorem sampleMeanLaw_zero (ν : Measure E) : ν.sampleMeanLaw 0 = ν := by
  have h : (fun x : Fin (0 + 1) → E ↦ ((0 + 1 : ℕ) : ℝ)⁻¹ • ∑ i, x i) = Function.eval 0 := by
    ext x
    simp
  rw [sampleMeanLaw_def, h]
  exact (measurePreserving_funUnique ν (Fin 1)).map_eq

variable [OpensMeasurableSpace E] [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E]

omit [OpensMeasurableSpace E] in
/-- `ν.sampleMeanLaw n` is monotone in `ν`. -/
theorem sampleMeanLaw_mono {ν ν' : Measure E} (h : ν ≤ ν') (n : ℕ) :
    ν.sampleMeanLaw n ≤ ν'.sampleMeanLaw n := by
  rw [sampleMeanLaw_def, sampleMeanLaw_def]
  exact Measure.map_mono (Measure.pi_mono fun _ ↦ h) (by fun_prop)

omit [OpensMeasurableSpace E] in
/-- The total mass of `ν.sampleMeanLaw n` is the `(n + 1)`-st power of that of `ν`, for every
measure `ν`. -/
@[simp]
theorem sampleMeanLaw_univ (ν : Measure E) (n : ℕ) :
    ν.sampleMeanLaw n univ = ν univ ^ (n + 1) := by
  rw [sampleMeanLaw_def, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  by_cases hν : IsFiniteMeasure ν
  · rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- If `ν` has infinite mass, then so has the product.
  have : NeZero ν := ⟨by rintro rfl; exact hν inferInstance⟩
  have hpi : ¬ IsFiniteMeasure (Measure.pi fun _ : Fin (n + 1) ↦ ν) := fun _ ↦
    hν (Measure.isFiniteMeasure_of_pi (μ := fun _ : Fin (n + 1) ↦ ν) 0)
  rw [not_isFiniteMeasure_iff] at hν hpi
  rw [hpi, hν, ENNReal.top_pow n.succ_ne_zero]

omit [OpensMeasurableSpace E] in
/-- If `ν` has total mass at most `1`, then so has `ν.sampleMeanLaw n`. -/
theorem sampleMeanLaw_le_one {ν : Measure E} (hν : ν univ ≤ 1) (n : ℕ) (s : Set E) :
    ν.sampleMeanLaw n s ≤ 1 := by
  have : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  refine (measure_mono (subset_univ s)).trans ?_
  rw [sampleMeanLaw_univ]
  exact pow_le_one₀ zero_le hν

omit [OpensMeasurableSpace E] in
/-- Scaling `ν` by `c` scales `ν.sampleMeanLaw n` by `c ^ (n + 1)`. -/
theorem sampleMeanLaw_smul (c : ℝ≥0) (ν : Measure E) [SigmaFinite ν] (n : ℕ) :
    (c • ν).sampleMeanLaw n = c ^ (n + 1) • ν.sampleMeanLaw n := by
  rw [sampleMeanLaw_def, sampleMeanLaw_def, Measure.pi_smul (fun _ ↦ c) fun _ ↦ ν,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Measure.map_smul _ (f := fun x : Fin (n + 1) → E ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, x i)]
  fun_prop

omit [OpensMeasurableSpace E] in
/-- For a convex set `s`, not necessarily measurable, `ν.sampleMeanLaw n` gives `s` outer measure at
least `ν s ^ (n + 1)`, since the mean of `n + 1` points of `s` lies in `s`. -/
theorem pow_measure_le_sampleMeanLaw_of_convex (ν : Measure E) [SigmaFinite ν] {s : Set E}
    (hs : Convex ℝ s) (n : ℕ) : ν s ^ (n + 1) ≤ ν.sampleMeanLaw n s := by
  have h : ν s ^ (n + 1) = Measure.pi (fun _ : Fin (n + 1) ↦ ν) (univ.pi fun _ ↦ s) := by
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h, sampleMeanLaw_def]
  refine (measure_mono fun y hy ↦ ?_).trans (le_map_apply (by fun_prop) s)
  simpa using hs.inv_card_smul_sum_mem Finset.univ_nonempty fun i _ ↦ hy i (mem_univ i)

/-- The exponential moment of a sample mean at `(n + 1) • t` is the `(n + 1)`-st power
of that of one observation, including infinite exponential moments. -/
theorem lintegral_exp_inner_sampleMeanLaw_smul (ν : Measure E) [SigmaFinite ν]
    (n : ℕ) (t : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ⟪((n + 1 : ℕ) : ℝ) • t, x⟫) ∂ν.sampleMeanLaw n =
      (∫⁻ x, ENNReal.ofReal (Real.exp ⟪t, x⟫) ∂ν) ^ (n + 1) := by
  have hmeas : Measurable fun x : E ↦ ENNReal.ofReal (Real.exp ⟪t, x⟫) := by fun_prop
  rw [sampleMeanLaw_def, lintegral_map (by fun_prop) (by fun_prop)]
  have hprod (x : Fin (n + 1) → E) :
      ENNReal.ofReal (Real.exp ⟪((n + 1 : ℕ) : ℝ) • t,
        ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, x i⟫) = ∏ i, ENNReal.ofReal (Real.exp ⟪t, x i⟫) := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul, inner_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  simp_rw [hprod]
  rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ ν) fun _ ↦ hmeas]
  simp

/-- The logarithmic moment generating function of a sample mean at `(n + 1) • t` is
`n + 1` times that of one observation, including infinite exponential moments. -/
@[simp]
theorem logMGF_sampleMeanLaw_smul (ν : Measure E) [SigmaFinite ν] (n : ℕ) (t : E) :
    (ν.sampleMeanLaw n).logMGF ((n + 1 : ℝ) • t) = (n + 1 : ℕ) * ν.logMGF t := by
  rw [← Nat.cast_add_one, logMGF_def, lintegral_exp_inner_sampleMeanLaw_smul, ENNReal.log_pow,
    logMGF_def]

/-- The logarithmic moment generating function of the sample means, normalized at the inverse speed
`(n + 1)⁻¹` as in the Gärtner–Ellis theorem, is that of one observation for every `n`. -/
theorem coe_mul_log_lintegral_exp_div_sampleMeanLaw (ν : Measure E) [SigmaFinite ν] (n : ℕ)
    (t : E) : ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / (((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0)))
        ∂ν.sampleMeanLaw n) = ν.logMGF t := by
  have h := logMGF_sampleMeanLaw_smul ν n t
  simp only [logMGF_def, real_inner_smul_left] at h ⊢
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul, mul_comm _ ((n + 1 : ℕ) : ℝ)]
  rw [← Nat.cast_add_one] at h
  rw [h, ← EReal.coe_coe_eq_natCast, EReal.coe_inv_mul_cancel_left hn]

end SampleMean

end MeasureTheory.Measure
