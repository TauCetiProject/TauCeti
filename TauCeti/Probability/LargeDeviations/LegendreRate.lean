/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Probability.LargeDeviations.Basic
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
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
vanishes at the mean, by Jensen's inequality.

## Main definitions

* `MeasureTheory.Measure.logMGF ν t`: the extended-real logarithmic moment generating function.
* `TauCeti.Probability.legendreRate Λ x`: the Legendre transform, truncated at `0`.
* `MeasureTheory.Measure.sampleMeanLaw ν n`: the law of the mean of `n + 1` observations.

## Main results

* `TauCeti.Probability.lowerSemicontinuous_legendreRate`,
  `TauCeti.Probability.convex_epigraph_legendreRate`, `TauCeti.Probability.coe_legendreRate`:
  the Legendre transform is lower semicontinuous with a convex epigraph, and equals the
  untruncated conjugate when `Λ 0 ≤ 0`.
* `TauCeti.Probability.legendreRate_le_iff`, `TauCeti.Probability.coe_legendreRate_le_iff`,
  `TauCeti.Probability.legendreRate_eq_zero_iff`: upper bounds on the Legendre transform, and its
  zeros, through the terms `⟪t, x⟫ - Λ t`.
* `TauCeti.Probability.isGoodRateFunction_legendreRate`: in finite dimension, if `0` is an
  interior point of `{t | Λ t < ⊤}`, then `legendreRate Λ` is a good rate function.
* `MeasureTheory.Measure.convex_epigraph_logMGF`: `ν.logMGF` has a convex epigraph.
* `MeasureTheory.Measure.lowerSemicontinuous_legendreRate_logMGF`,
  `MeasureTheory.Measure.isGoodRateFunction_legendreRate_logMGF`: these facts for the Cramér rate
  `legendreRate ν.logMGF`.
* `MeasureTheory.Measure.logMGF_lt_top_iff`, `MeasureTheory.Measure.logMGF_eq_cgf`: `ν.logMGF t < ⊤`
  exactly when `exp ⟪t, ·⟫` is integrable; for a nonzero measure it is then Mathlib's real `cgf`.
* `MeasureTheory.Measure.inner_integral_le_logMGF`,
  `MeasureTheory.Measure.legendreRate_logMGF_integral`: Jensen's inequality
  `⟪t, m⟫ ≤ ν.logMGF t` at the mean `m` of an integrable probability law, so that its Cramér
  rate vanishes at `m`.
* `MeasureTheory.Measure.logMGF_sampleMeanLaw_smul`: the logarithmic moment generating
  function of a sample mean at a scaled argument.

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

/-- An extended real `a` bounds the Legendre transform at `x` exactly when it is nonnegative and
bounds `⟪t, x⟫ - Λ t` for every `t`. -/
theorem coe_legendreRate_le_iff {Λ : E → EReal} {x : E} {a : EReal} :
    (legendreRate Λ x : EReal) ≤ a ↔ 0 ≤ a ∧ ∀ t, (⟪t, x⟫ : EReal) - Λ t ≤ a := by
  simp only [coe_legendreRate_eq_max, max_le_iff, fenchelConjugate_le_iff, innerₗ_apply_apply]

/-- The Legendre transform at `x` bounds `⟪t, x⟫ - Λ t` from above, for every `t`. -/
theorem sub_le_coe_legendreRate (Λ : E → EReal) (t x : E) :
    (⟪t, x⟫ : EReal) - Λ t ≤ legendreRate Λ x :=
  (coe_legendreRate_le_iff.1 le_rfl).2 t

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

/-- If `Λ t < ⊤` for all `t` near zero, then for every `L` the exterior of
some closed ball is covered by finitely many half-spaces `⟪wⱼ, x⟫ ≥ rⱼ + L` with `Λ wⱼ ≤ rⱼ`. -/
theorem exists_closedBall_compl_subset_iUnion_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : E → EReal}
    (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) (L : ℝ) :
    ∃ (R : ℝ) (w : Fin (Module.finrank ℝ E) × Bool → E)
      (r : Fin (Module.finrank ℝ E) × Bool → ℝ), (∀ j, Λ (w j) ≤ r j) ∧
        (Metric.closedBall (0 : E) R)ᶜ ⊆ ⋃ j, {x | r j + L ≤ ⟪w j, x⟫} := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  set b := stdOrthonormalBasis ℝ E
  set δ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  -- The `2 d` test vectors `± δ bᵢ` lie in the ball, where `Λ` avoids `⊤`.
  set w : Fin (Module.finrank ℝ E) × Bool → E := fun j ↦ if j.2 then δ • b j.1 else -(δ • b j.1)
  have hw (j) : Λ (w j) ≠ ⊤ := by
    refine (hball (mem_ball_zero_iff.2 ?_)).ne
    have : ‖w j‖ = δ := by
      simp only [w]
      split_ifs <;> simp [norm_smul, b.orthonormal.1 j.1, abs_of_pos hδ]
    rw [this]
    exact half_lt_self hρ
  set r : Fin (Module.finrank ℝ E) × Bool → ℝ := fun j ↦ (Λ (w j)).toReal
  set R := (|L| + ∑ j, |r j|) / δ
  refine ⟨Fintype.card (Fin (Module.finrank ℝ E)) * R, w, r,
    fun j ↦ EReal.le_coe_toReal (hw j), ?_⟩
  intro x hx
  by_contra hnot
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
  have hbound (j) : ⟪w j, x⟫ < δ * R := by
    rw [show δ * R = |L| + ∑ j, |r j| from mul_div_cancel₀ _ hδ.ne']
    exact (hnot j).trans_le (by
      rw [add_comm]
      exact add_le_add (le_abs_self L) ((le_abs_self _).trans
        (Finset.single_le_sum (fun i _ ↦ abs_nonneg (r i)) (Finset.mem_univ j))))
  apply hx
  rw [mem_closedBall_zero_iff]
  have hi (i) : ‖⟪b i, x⟫‖ ≤ R := by
    have h1 := hbound (i, true)
    have h2 := hbound (i, false)
    simp only [w, ite_true, Bool.false_eq_true, ite_false, real_inner_smul_left,
      inner_neg_left] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  refine (b.norm_le_sum_norm_inner x).trans ((Finset.sum_le_sum fun i _ ↦ hi i).trans_eq ?_)
  simp

/-- **Goodness of the Legendre transform.** In finite dimension, if `0` is an interior point
of `{t | Λ t < ⊤}`, then `legendreRate Λ` is a good rate function. -/
theorem isGoodRateFunction_legendreRate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : E → EReal}
    (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) : IsGoodRateFunction (legendreRate Λ) := by
  refine ⟨lowerSemicontinuous_legendreRate Λ, fun α hα ↦ ?_⟩
  obtain ⟨R, w, r, hr, hcover⟩ := exists_closedBall_compl_subset_iUnion_inner h0 (α.toReal + 1)
  refine (isCompact_closedBall 0 R).of_isClosed_subset
    ((lowerSemicontinuous_legendreRate Λ).isClosed_preimage α) fun x hx ↦ ?_
  by_contra hout
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover hout)
  change r j + (α.toReal + 1) ≤ ⟪w j, x⟫ at hj
  linarith [inner_le_add_of_legendreRate_le (hr j) hα hx]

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

/-! ### Sample means -/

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

instance (ν : Measure E) (n : ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.sampleMeanLaw n) := by
  rw [sampleMeanLaw_def]
  infer_instance

/-- The sample mean of one observation has the law of the observation. -/
@[simp]
theorem sampleMeanLaw_zero (ν : Measure E) : ν.sampleMeanLaw 0 = ν := by
  have h : (fun x : Fin (0 + 1) → E ↦ ((0 + 1 : ℕ) : ℝ)⁻¹ • ∑ i, x i) = Function.eval 0 := by
    ext x
    simp
  rw [sampleMeanLaw_def, h]
  exact (measurePreserving_funUnique ν (Fin 1)).map_eq

variable [OpensMeasurableSpace E] [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E]

/-- The exponential moment of a sample mean at `(n + 1) • t` is the `(n + 1)`-st power
of that of one observation, including infinite exponential moments. -/
theorem lintegral_exp_inner_sampleMeanLaw_smul (ν : Measure E) [IsProbabilityMeasure ν]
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
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun _ _
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ hmeas.aemeasurable) (fun _ ↦ by fun_prop)]
  simp only [fun i ↦ (measurePreserving_eval (fun _ : Fin (n + 1) ↦ ν) i).lintegral_comp
    hmeas, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The logarithmic moment generating function of a sample mean at `(n + 1) • t` is
`n + 1` times that of one observation, including infinite exponential moments. -/
@[simp]
theorem logMGF_sampleMeanLaw_smul (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) (t : E) :
    (ν.sampleMeanLaw n).logMGF ((n + 1 : ℝ) • t) = (n + 1 : ℕ) * ν.logMGF t := by
  rw [← Nat.cast_add_one, logMGF_def, lintegral_exp_inner_sampleMeanLaw_smul, ENNReal.log_pow,
    logMGF_def]

end SampleMean

end MeasureTheory.Measure
