/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Probability.LargeDeviations.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The Cramér rate: logarithmic moment generating functions and their Legendre transforms

For a measure `ν` on a real inner product space `E`, the logarithmic moment generating function
`ν.logMGF t = log ∫ exp ⟪t, x⟫ dν(x)` takes values in `EReal`: it is `⊤` where the exponential
moment is infinite, so it never takes the junk value of Mathlib's real `cgf`. The Legendre
transform `TauCeti.Probability.legendreRate Λ x = sup_t (⟪t, x⟫ - Λ t)` of `Λ : E → EReal` is
Tau Ceti's `fenchelConjugate` for the inner product pairing, truncated below at `0` into `ℝ≥0∞`;
the truncation is invisible when `Λ 0 ≤ 0`, in particular for `Λ = ν.logMGF` with `ν univ ≤ 1`.
The law of the mean of `n + 1` independent observations from `ν` is `ν.sampleMeanLaw n`.

The Legendre transform of any `Λ` is lower semicontinuous with a convex epigraph, and in finite
dimension it is a good rate function as soon as `Λ` is finite near `0`; `ν.logMGF` has a convex
epigraph by Hölder's inequality. For an integrable probability law the transform of `ν.logMGF`
vanishes at the mean, by Jensen's inequality. On the real line, the exponential Markov inequality
gives Chernoff's bound `(n+1)⁻¹ log P(M_n ≥ x) ≤ -legendreRate (logMGF ν) x` above the mean
for the mean `M_n` of `n + 1` independent observations, for every `n`.

## Main definitions

* `MeasureTheory.Measure.logMGF ν t`: the extended-real logarithmic moment generating function.
* `TauCeti.Probability.legendreRate Λ x`: the Legendre transform, truncated at `0`.
* `MeasureTheory.Measure.sampleMeanLaw ν n`: the law of the mean of `n + 1` observations.

## Main results

* `TauCeti.Probability.lowerSemicontinuous_legendreRate`,
  `TauCeti.Probability.convex_epigraph_legendreRate`, `TauCeti.Probability.coe_legendreRate`:
  the Legendre transform is lower semicontinuous with a convex epigraph, and equals the
  untruncated conjugate when `Λ 0 ≤ 0`.
* `TauCeti.Probability.isGoodRateFunction_legendreRate`: in finite dimension, if `0` is an
  interior point of `{t | Λ t < ⊤}`, then `legendreRate Λ` is a good rate function.
* `MeasureTheory.Measure.convex_epigraph_logMGF`: `ν.logMGF` has a convex epigraph.
* `MeasureTheory.Measure.lowerSemicontinuous_legendreRate_logMGF`,
  `MeasureTheory.Measure.isGoodRateFunction_legendreRate_logMGF`: these facts for the Cramér rate
  `legendreRate ν.logMGF`.
* `MeasureTheory.Measure.inner_integral_le_logMGF`,
  `MeasureTheory.Measure.legendreRate_logMGF_integral`: Jensen's inequality
  `⟪t, m⟫ ≤ ν.logMGF t` at the mean `m` of an integrable probability law, so that its Cramér
  rate vanishes at `m`.
* `MeasureTheory.Measure.sampleMeanLaw_Ici_mul_le`: the exponential Markov inequality for real
  sample means; `MeasureTheory.Measure.log_sampleMeanLaw_Ici_le`: Chernoff's bound.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition,
  Springer, 1998, Lemmas 2.2.5, 2.2.20 and 2.2.31, and (2.2.11)–(2.2.12).
* O. Kallenberg, *Foundations of Modern Probability*, third edition, Springer, 2021,
  Theorem 24.3.

The goodness and Chernoff arguments follow `CKMA.isGoodRateFunction_cramerRate` and
`CKMA.logProbabilityRate_Ici_le` in lean-CKMA (<https://github.com/bjbraams/lean-CKMA>), file
`CKMA/Probability/LargeDeviations/Cramer.lean`, which treats the real line and random variables;
they are adapted here, with AI assistance (Claude), to laws on inner product spaces.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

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
    calc ((⟪t, x⟫ - r : ℝ) : EReal) = (innerₗ E t x : EReal) - r := by
          rw [innerₗ_apply_apply, EReal.coe_sub]
      _ ≤ (innerₗ E t x : EReal) - Λ t := EReal.sub_le_sub le_rfl hΛ
      _ ≤ fenchelConjugate (innerₗ E) Λ x := sub_le_fenchelConjugate _ _ _ _
      _ ≤ legendreRate Λ x := by rw [coe_legendreRate_eq_max]; exact le_max_right _ _
      _ ≤ (α.toReal : EReal) := by
          rw [EReal.coe_ennreal_toReal hα]; exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hx
  have := EReal.coe_le_coe_iff.1 h
  linarith

end Seminormed

/-- **Goodness of the Legendre transform.** In finite dimension, if `Λ` is finite on a
neighbourhood of `0`, then its Legendre transform is a good rate function: its sublevel sets are
closed by lower semicontinuity, and bounded because `⟪±δ bᵢ, x⟫` is controlled along an
orthonormal basis `b`. -/
theorem isGoodRateFunction_legendreRate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : E → EReal}
    (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) : IsGoodRateFunction (legendreRate Λ) := by
  refine ⟨lowerSemicontinuous_legendreRate Λ, fun α hα ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  set b := stdOrthonormalBasis ℝ E
  set δ := ε / 2
  -- Real upper bounds for `Λ` at the points `±δ bᵢ` of the ball.
  have hfin (v : E) (hv : ‖v‖ = δ) : ∃ r : ℝ, Λ v ≤ r := by
    obtain ⟨r, hr, -⟩ := EReal.lt_iff_exists_real_btwn.1
      (hball (mem_ball_zero_iff.2 (by rw [hv]; exact half_lt_self hε)))
    exact ⟨r, hr.le⟩
  have hnorm (i) : ‖δ • b i‖ = δ := by
    rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_of_nonneg (by positivity)]
  choose r hr using fun i ↦ hfin _ (hnorm i)
  choose r' hr' using fun i ↦ hfin _ ((norm_neg _).trans (hnorm i))
  -- On the sublevel set, each coordinate `⟪bᵢ, x⟫` is bounded.
  have hcoord (x : E) (hx : legendreRate Λ x ≤ α) (i) :
      |⟪b i, x⟫| ≤ (|r i| + |r' i| + α.toReal) / δ := by
    have h1 := inner_le_add_of_legendreRate_le (hr i) hα hx
    have h2 := inner_le_add_of_legendreRate_le (hr' i) hα hx
    rw [real_inner_smul_left] at h1
    rw [inner_neg_left, real_inner_smul_left] at h2
    rw [le_div_iff₀ (by positivity)]
    rcases abs_cases ⟪b i, x⟫ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      nlinarith [le_abs_self (r i), le_abs_self (r' i), abs_nonneg (r i), abs_nonneg (r' i)]
  refine (isCompact_closedBall 0 (∑ i, (|r i| + |r' i| + α.toReal) / δ)).of_isClosed_subset
    ((lowerSemicontinuous_legendreRate Λ).isClosed_preimage α) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff, ← b.sum_repr' x]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
  exact hcoord x hx i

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

variable (ν) in
/-- The logarithmic moment generating function has a convex real epigraph: by Hölder's
inequality, `∫ exp ⟪a t + b s, x⟫ ≤ (∫ exp ⟪t, x⟫)^a (∫ exp ⟪s, x⟫)^b` for `a + b = 1`. -/
theorem convex_epigraph_logMGF :
    Convex ℝ {p : E × ℝ | ν.logMGF p.1 ≤ p.2} := by
  rintro ⟨t, r⟩ ht ⟨s, u⟩ hs a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, EReal.coe_add, EReal.coe_mul] at ht hs ⊢
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, logMGF_le_coe_iff] at *
  have hpow (c : ℝ) {a : ℝ} (ha : 0 ≤ a) :
      ENNReal.ofReal (Real.exp c) ^ a = ENNReal.ofReal (Real.exp (a * c)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos c).le ha, ← Real.exp_mul, mul_comm]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp ⟪a • t + b • s, x⟫) ∂ν
      = ∫⁻ x, ENNReal.ofReal (Real.exp ⟪t, x⟫) ^ a * ENNReal.ofReal (Real.exp ⟪s, x⟫) ^ b ∂ν := by
        refine lintegral_congr fun x ↦ ?_
        rw [hpow _ ha, hpow _ hb, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          inner_add_left, real_inner_smul_left, real_inner_smul_left]
    _ ≤ (∫⁻ x, ENNReal.ofReal (Real.exp ⟪t, x⟫) ∂ν) ^ a *
          (∫⁻ x, ENNReal.ofReal (Real.exp ⟪s, x⟫) ∂ν) ^ b :=
        ENNReal.lintegral_mul_norm_pow_le (by fun_prop) (by fun_prop) ha hb hab
    _ ≤ ENNReal.ofReal (Real.exp r) ^ a * ENNReal.ofReal (Real.exp u) ^ b := by gcongr
    _ = ENNReal.ofReal (Real.exp (a * r + b * u)) := by
        rw [hpow _ ha, hpow _ hb, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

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

variable [OpensMeasurableSpace E] [CompleteSpace E] {ν : Measure E} [IsProbabilityMeasure ν]

/-- **Jensen's inequality** for the logarithmic moment generating function: for an integrable
probability law with mean `m`, `⟪t, m⟫ ≤ ν.logMGF t`. -/
theorem inner_integral_le_logMGF (hν : Integrable id ν) (t : E) :
    (⟪t, ∫ x, x ∂ν⟫ : EReal) ≤ ν.logMGF t := by
  rw [coe_le_logMGF_iff]
  by_cases htop : ∫⁻ x, ENNReal.ofReal (Real.exp ⟪t, x⟫) ∂ν = ⊤
  · simp [htop]
  have hint : Integrable (fun x ↦ Real.exp ⟪t, x⟫) ν :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).2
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
    legendreRate ν.logMGF (∫ x, x ∂ν) = 0 := by
  rw [legendreRate_def, EReal.toENNReal_eq_zero_iff]
  refine fenchelConjugate_le _ fun t ↦ ?_
  rw [EReal.sub_nonpos, innerₗ_apply_apply]
  exact inner_integral_le_logMGF hν t

end Normed

/-! ### Sample means and Chernoff's bound -/

section SampleMean

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The law of the sample mean of `n + 1` independent observations from `ν`. -/
def sampleMeanLaw (ν : Measure E) (n : ℕ) : Measure E :=
  (Measure.pi fun _ : Fin (n + 1) ↦ ν).map fun x ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, x i

/-- The defining formula of the law of the sample mean. -/
theorem sampleMeanLaw_def (ν : Measure E) (n : ℕ) :
    ν.sampleMeanLaw n =
      (Measure.pi fun _ : Fin (n + 1) ↦ ν).map fun x ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, x i :=
  (rfl)

/-- The sample mean of one observation has the law of the observation. -/
@[simp]
theorem sampleMeanLaw_zero (ν : Measure E) [IsProbabilityMeasure ν] : ν.sampleMeanLaw 0 = ν := by
  have h : (fun x : Fin (0 + 1) → E ↦ ((0 + 1 : ℕ) : ℝ)⁻¹ • ∑ i, x i) = Function.eval 0 := by
    ext x
    simp
  rw [sampleMeanLaw_def, h, (measurePreserving_eval (fun _ : Fin (0 + 1) ↦ ν) 0).map_eq]

end SampleMean

/-- **The exponential Markov inequality for real sample means.** For `t ≥ 0`, the probability
that the mean of `n + 1` observations from `ν` is at least `x`, times `exp (t (n + 1) x)`, is at
most the `(n + 1)`-st power of the exponential moment `∫ exp (t y) dν(y)`. -/
theorem sampleMeanLaw_Ici_mul_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t)
    (x : ℝ) (n : ℕ) :
    ν.sampleMeanLaw n (Ici x) * ENNReal.ofReal (Real.exp (t * ((n + 1 : ℕ) * x))) ≤
      (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂ν) ^ (n + 1) := by
  set ε := ENNReal.ofReal (Real.exp (t * ((n + 1 : ℕ) * x)))
  set f : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun y ↦ ∏ i, ENNReal.ofReal (Real.exp (t * y i))
  have hmeas : Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp (t * y)) := by fun_prop
  -- On the event `x ≤ M_n`, the product `∏ exp (t yᵢ) = exp (t ∑ yᵢ)` is at least `ε`.
  have hsub : (fun y : Fin (n + 1) → ℝ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, y i) ⁻¹' Ici x ⊆
      {y | ε ≤ f y} := fun y hy ↦ by
    have hy' : ((n + 1 : ℕ) : ℝ) * x ≤ ∑ i, y i := by
      rw [mem_preimage, mem_Ici, smul_eq_mul, le_inv_mul_iff₀ (by positivity)] at hy
      exact hy
    simp only [mem_ofPred_eq, f, ε, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
      ← Real.exp_sum, ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy' ht))
  rw [sampleMeanLaw_def, Measure.map_apply (by fun_prop) measurableSet_Ici, mul_comm]
  calc ε * Measure.pi (fun _ ↦ ν) _ ≤ ε * Measure.pi (fun _ ↦ ν) {y | ε ≤ f y} := by
        gcongr
    _ ≤ ∫⁻ y, f y ∂Measure.pi fun _ ↦ ν := mul_meas_ge_le_lintegral₀ (by fun_prop) ε
    _ = ∏ i : Fin (n + 1), ∫⁻ y, ENNReal.ofReal (Real.exp (t * y i)) ∂Measure.pi fun _ ↦ ν :=
        ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun _ _
          (ProbabilityTheory.iIndepFun_pi fun _ ↦ hmeas.aemeasurable) fun _ ↦ by fun_prop
    _ = (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂ν) ^ (n + 1) := by
        simp only [fun i ↦ (measurePreserving_eval (fun _ : Fin (n + 1) ↦ ν) i).lintegral_comp
          hmeas, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Chernoff's bound.** For an integrable probability law `ν` on `ℝ` and `x` at least its mean,
the mean `M_n` of `n + 1` independent observations satisfies
`(n + 1)⁻¹ log P(M_n ≥ x) ≤ -legendreRate (logMGF ν) x` for every `n`. -/
theorem log_sampleMeanLaw_Ici_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : Integrable id ν)
    {x : ℝ} (hx : ∫ y, y ∂ν ≤ x) (n : ℕ) :
    ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanLaw ν n (Ici x)) ≤
      -(legendreRate (logMGF ν) x : EReal) := by
  have hP1 : sampleMeanLaw ν n (Ici x) ≤ 1 := by
    rw [sampleMeanLaw_def, Measure.map_apply (by fun_prop) measurableSet_Ici]
    exact prob_le_one
  rw [coe_legendreRate (by simp), EReal.le_neg]
  refine fenchelConjugate_le _ fun t ↦ ?_
  rw [EReal.le_neg, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  rcases lt_or_ge t 0 with ht | ht
  · -- Negative slopes: the left side is `≤ 0`, and `t x ≤ t m ≤ logMGF ν t` by Jensen.
    have hL : ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanLaw ν n (Ici x)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (by positivity))
        (by simpa using ENNReal.log_monotone hP1)
    refine hL.trans (EReal.le_neg.2 ?_)
    rw [neg_zero, EReal.sub_nonpos]
    refine le_trans (EReal.coe_le_coe_iff.2
      (mul_le_mul_of_nonpos_right hx ht.le : x * t ≤ (∫ y, y ∂ν) * t)) ?_
    simpa [RCLike.inner_apply] using inner_integral_le_logMGF hν t
  · -- Nonnegative slopes: the exponential Markov inequality.
    rcases eq_top_or_lt_top (ν.logMGF t) with htop | hlt
    · rw [htop, EReal.sub_top, EReal.neg_bot]
      exact le_top
    set r := (ν.logMGF t).toReal
    have hr : ν.logMGF t = r := (EReal.coe_toReal hlt.ne (logMGF_ne_bot t)).symm
    have hM : ∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂ν ≤ ENNReal.ofReal (Real.exp r) := by
      simpa [RCLike.inner_apply, mul_comm] using (logMGF_le_coe_iff t r).1 hr.le
    -- Chernoff: `P(M_n ≥ x) ≤ exp ((n + 1) r - t (n + 1) x)`.
    have hP : sampleMeanLaw ν n (Ici x) ≤
        ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * r - t * (((n + 1 : ℕ) : ℝ) * x))) := by
      rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos _),
        ENNReal.le_div_iff_mul_le (by simp [Real.exp_pos]) (by simp)]
      refine (sampleMeanLaw_Ici_mul_le ν ht x n).trans ?_
      calc (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂ν) ^ (n + 1)
          ≤ ENNReal.ofReal (Real.exp r) ^ (n + 1) := by gcongr
        _ = ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * r)) := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    have hlog : ENNReal.log (sampleMeanLaw ν n (Ici x)) ≤
        ((((n + 1 : ℕ) : ℝ) * r - t * (((n + 1 : ℕ) : ℝ) * x) : ℝ) : EReal) :=
      (ENNReal.log_monotone hP).trans_eq (by
        rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp])
    rw [hr, ← EReal.coe_sub, ← EReal.coe_neg, neg_sub]
    calc ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanLaw ν n (Ici x))
        ≤ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
            ((((n + 1 : ℕ) : ℝ) * r - t * (((n + 1 : ℕ) : ℝ) * x) : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 (by positivity))
      _ = ((r - x * t : ℝ) : EReal) := by
          rw [← EReal.coe_mul]
          congr 1
          field_simp

end MeasureTheory.Measure
