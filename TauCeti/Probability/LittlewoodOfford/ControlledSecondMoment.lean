/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Measure.Restrict.Exhaustion
import TauCeti.Probability.Moments.Complex

/-!
# Controlled second moments of complex random variables

Tao and Vu prove their polynomial lower bound for the least singular value of `M + N`, with `M`
deterministic of polynomial norm and `N` a matrix of i.i.d. copies of a complex random variable
`x`, under a quantitative form of "finite nonzero variance". For `κ ≥ 1`, the variable `x` has
*`κ`-controlled second moment* if `E|x|² ≤ κ` and

  `E[Re(z x - w)² 1_{|x| ≤ κ}] ≥ Re(z)² / κ` for all complex `z` and `w`.

The lower bound asks for variance in the real direction inside the event `|x| ≤ κ`, uniformly
over affine maps `x ↦ z x - w`. This is the standing hypothesis of their inverse
Littlewood–Offord theorem.

The condition is not invariant under rotation: a variable supported on the imaginary axis has no
variance in the real direction. Up to a phase, however, it holds for every variable of finite
nonzero variance (`TauCeti.Probability.exists_hasControlledSecondMoment_map_mul`). Since
multiplying all entries by the same phase does not change the singular values, this reduces the
least singular value bound to variables with controlled second moment.

Tao and Vu also truncate the entries at a large level `T`, replacing the law of `x` by its
conditioning on the disc `|x| ≤ T`. The conditioned law keeps a controlled second moment
(`TauCeti.Probability.HasControlledSecondMoment.cond`), with constant `2 κ` once `κ ≤ T`
(`TauCeti.Probability.HasControlledSecondMoment.cond_closedBall`). The constant does
not depend on `T`, so results proved for laws with controlled second moment and bounded support
apply to the truncated entries uniformly in the truncation level, while Chebyshev's inequality
`P(|x| > T) ≤ κ / T²` bounds the cost of the truncation.

## Main definitions

* `TauCeti.Probability.HasControlledSecondMoment ν κ`: the law `ν` on `ℂ` has `κ`-controlled
  second moment.

## Main results

* `TauCeti.Probability.exists_hasControlledSecondMoment_map_mul`: if a probability measure `ν`
  on `ℂ` has finite second moment and is not a point mass, then for some `θ : ℝ` and some `κ`,
  the law of `exp(i θ) x` has `κ`-controlled second moment.
* `TauCeti.Probability.setIntegral_closedBall_re_mul_sub_sq_mono`: the truncated integral
  `E[Re(z x - w)² 1_{|x| ≤ r}]` grows with the radius `r`.
* `TauCeti.Probability.HasControlledSecondMoment.inv_pow_three_le_measureReal_closedBall`: a
  law with `κ`-controlled second moment gives the disc `|x| ≤ κ` mass at least `κ⁻³`.
* `TauCeti.Probability.HasControlledSecondMoment.isFiniteMeasure`: a law with controlled second
  moment is a finite measure.
* `TauCeti.Probability.HasControlledSecondMoment.mono`: a law with `κ`-controlled second moment
  has `κ'`-controlled second moment for every `κ' ≥ κ`.
* `TauCeti.Probability.HasControlledSecondMoment.measure_compl_closedBall_le`: Chebyshev's
  inequality `P(|x| > T) ≤ κ / T²` for `T > 0`.
* `TauCeti.Probability.HasControlledSecondMoment.cond`: conditioning a probability law with
  `κ`-controlled second moment on a set `S` containing the disc `|x| ≤ κ` gives a law with
  `κ / P(S)`-controlled second moment.
* `TauCeti.Probability.HasControlledSecondMoment.cond_closedBall`: conditioning on the disc
  `|x| ≤ T` with `κ ≤ T` gives a law with `2 κ`-controlled second moment.
* `TauCeti.Probability.HasControlledSecondMoment.isProbabilityMeasure_cond_closedBall`: for
  `κ ≤ T` the disc `|x| ≤ T` has positive mass, so the conditioned law is a probability law.

## Implementation notes

Tao and Vu rotate by a phase after replacing the variable by its conditioning on `|x| ≤ κ`. Here
the radius is fixed first: on a closed disc where `ν` is not almost surely constant, with centred
second moments `S = ∫ ‖x - m‖²` and `T = ∫ (x - m)²`, the phase `exp(i θ)` with
`exp(2 i θ) T = ‖T‖` gives `E[Re(z exp(i θ) x - w)² 1_{|x| ≤ r}] ≥ Re(z)² S / 2`, because
`‖T‖ ≤ S`. The truncated integral only grows with the radius, so any
`κ ≥ max(1, E|x|², r, 2 / S)` works.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, Definition 2.2, Lemma 2.4 and the truncations opening §10 and §11,
  https://arxiv.org/abs/0708.2895.
-/

public section

open Complex MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

/-- A law `ν` on `ℂ` has **`κ`-controlled second moment** (Tao–Vu, Definition 2.2) if `κ ≥ 1`,
`E|x|² ≤ κ`, and `E[Re(z x - w)² 1_{|x| ≤ κ}] ≥ Re(z)² / κ` for all `z w : ℂ`. -/
structure HasControlledSecondMoment (ν : Measure ℂ) (κ : ℝ) : Prop where
  /-- The constant is at least `1`. -/
  one_le : 1 ≤ κ
  /-- The second moment `E|x|²` is at most `κ`. -/
  lintegral_enorm_sq_le : ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal κ
  /-- The variance in the real direction inside the disc `|x| ≤ κ`, uniformly over affine
  maps `x ↦ z x - w`. -/
  sq_re_div_le_setIntegral (z w : ℂ) :
    z.re ^ 2 / κ ≤ ∫ x in closedBall 0 κ, (z * x - w).re ^ 2 ∂ν

/-- The truncated integral `E[Re(z x - w)² 1_{|x| ≤ r}]` of Definition 2.2 grows with the radius
`r`. -/
theorem setIntegral_closedBall_re_mul_sub_sq_mono {ν : Measure ℂ} [IsFiniteMeasureOnCompacts ν]
    (z w : ℂ) {r r' : ℝ} (hr : r ≤ r') :
    ∫ x in closedBall 0 r, (z * x - w).re ^ 2 ∂ν ≤ ∫ x in closedBall 0 r', (z * x - w).re ^ 2 ∂ν :=
  setIntegral_mono_set
    ((Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_closedBall 0 r'))
    (ae_of_all _ fun _ ↦ sq_nonneg _) (closedBall_subset_closedBall hr).eventuallySubset

namespace HasControlledSecondMoment

variable {ν : Measure ℂ} {κ : ℝ}

/-- The constant of a controlled second moment is positive. -/
theorem pos (h : HasControlledSecondMoment ν κ) : 0 < κ :=
  zero_lt_one.trans_le h.one_le

/-- A law with controlled second moment is a finite measure. -/
theorem isFiniteMeasure (h : HasControlledSecondMoment ν κ) : IsFiniteMeasure ν := by
  have hκ := h.pos
  set B := closedBall (0 : ℂ) κ
  -- Off the disc `|x| ≤ κ`, `1 ≤ ‖x‖²`, so its mass is at most `E|x|² ≤ κ`.
  have hout : ν Bᶜ < ∞ := by
    refine lt_of_le_of_lt ?_ (h.lintegral_enorm_sq_le.trans_lt ENNReal.ofReal_lt_top)
    calc ν Bᶜ = ∫⁻ _ in Bᶜ, 1 ∂ν := (setLIntegral_one _).symm
      _ ≤ ∫⁻ x in Bᶜ, ‖x‖ₑ ^ 2 ∂ν := setLIntegral_mono (by fun_prop) fun x hx ↦ by
          rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x), ENNReal.one_le_ofReal]
          nlinarith [h.one_le]
      _ ≤ ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν := setLIntegral_le_lintegral _ _
  -- On the disc `Re(x - 2 κ)² ≥ κ²`, and the lower bound at `z = 1`, `w = 2 κ` is positive, so
  -- this function is integrable there.
  have hin : ν B < ∞ := by
    have hint : IntegrableOn (fun x : ℂ ↦ (1 * x - ↑(2 * κ)).re ^ 2) B ν :=
      Integrable.of_integral_ne_zero ((div_pos (by simp) hκ).trans_le
        (h.sq_re_div_le_setIntegral 1 ↑(2 * κ))).ne'
    have hge := hint.measure_norm_ge_lt_top (pow_pos hκ 2)
    rw [Measure.restrict_apply' measurableSet_closedBall] at hge
    refine (measure_mono fun x hx ↦ ?_).trans_lt hge
    refine ⟨?_, hx⟩
    have hre := (re_le_norm x).trans (mem_closedBall_zero_iff.1 hx)
    simp only [mem_ofPred_eq, one_mul, sub_re, ofReal_re, norm_pow, Real.norm_eq_abs, sq_abs]
    nlinarith
  exact ⟨(measure_univ_le_add_compl B).trans_lt (ENNReal.add_lt_top.2 ⟨hin, hout⟩)⟩

/-- A larger constant also controls the second moment. -/
theorem mono (h : HasControlledSecondMoment ν κ) {κ' : ℝ} (hκ : κ ≤ κ') :
    HasControlledSecondMoment ν κ' :=
  have := h.isFiniteMeasure
  { one_le := h.one_le.trans hκ
    lintegral_enorm_sq_le := h.lintegral_enorm_sq_le.trans (ENNReal.ofReal_le_ofReal hκ)
    sq_re_div_le_setIntegral z w :=
      calc z.re ^ 2 / κ' ≤ z.re ^ 2 / κ := div_le_div_of_nonneg_left (sq_nonneg _) h.pos hκ
        _ ≤ ∫ x in closedBall 0 κ, (z * x - w).re ^ 2 ∂ν := h.sq_re_div_le_setIntegral z w
        _ ≤ ∫ x in closedBall 0 κ', (z * x - w).re ^ 2 ∂ν :=
          setIntegral_closedBall_re_mul_sub_sq_mono z w hκ }

/-- A law with `κ`-controlled second moment gives the disc `|x| ≤ κ` mass at least `κ⁻³`. -/
theorem inv_pow_three_le_measureReal_closedBall (h : HasControlledSecondMoment ν κ) :
    (κ ^ 3)⁻¹ ≤ ν.real (closedBall 0 κ) := by
  have hκ := h.pos
  have := h.isFiniteMeasure
  have h1 := h.sq_re_div_le_setIntegral 1 0
  simp only [one_re, one_pow, one_mul, sub_zero] at h1
  -- On the disc, `Re(x)² ≤ ‖x‖² ≤ κ²`.
  have h2 : ∫ x in closedBall 0 κ, x.re ^ 2 ∂ν ≤ ∫ _ in closedBall (0 : ℂ) κ, κ ^ 2 ∂ν :=
    setIntegral_mono_on
      ((Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_closedBall 0 κ))
      integrableOn_const measurableSet_closedBall fun x hx ↦ by
        rw [mem_closedBall_zero_iff] at hx
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_re_le_norm x).trans hx) 2
  rw [setIntegral_const, smul_eq_mul] at h2
  calc (κ ^ 3)⁻¹ = 1 / κ / κ ^ 2 := by field_simp
    _ ≤ ν.real (closedBall 0 κ) * κ ^ 2 / κ ^ 2 := by gcongr; exact h1.trans h2
    _ = ν.real (closedBall 0 κ) := by field_simp

/-- **Chebyshev's inequality** for a law with `κ`-controlled second moment: for `T > 0`, the
complement of the disc `|x| ≤ T` has mass at most `κ / T²`. -/
theorem measure_compl_closedBall_le (h : HasControlledSecondMoment ν κ) {T : ℝ} (hT : 0 < T) :
    ν (closedBall 0 T)ᶜ ≤ ENNReal.ofReal (κ / T ^ 2) := by
  have hsub : (closedBall (0 : ℂ) T)ᶜ ⊆ {x | ENNReal.ofReal (T ^ 2) ≤ ‖x‖ₑ ^ 2} := fun x hx ↦ by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
    rw [mem_ofPred_eq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hT.le hx.le 2)
  calc ν (closedBall 0 T)ᶜ ≤ ν {x | ENNReal.ofReal (T ^ 2) ≤ ‖x‖ₑ ^ 2} := measure_mono hsub
    _ ≤ (∫⁻ x, ‖x‖ₑ ^ 2 ∂ν) / ENNReal.ofReal (T ^ 2) :=
        meas_ge_le_lintegral_div (by fun_prop) (by simp [hT.ne']) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal κ / ENNReal.ofReal (T ^ 2) := by gcongr; exact h.lintegral_enorm_sq_le
    _ = ENNReal.ofReal (κ / T ^ 2) := (ENNReal.ofReal_div_of_pos (by positivity)).symm

/-- A set containing the disc `|x| ≤ κ` has positive mass under a law with `κ`-controlled second
moment. -/
private theorem measureReal_pos_of_closedBall_subset (h : HasControlledSecondMoment ν κ)
    {S : Set ℂ} (hS : closedBall 0 κ ⊆ S) : 0 < ν.real S :=
  have := h.isFiniteMeasure
  (inv_pos.2 (pow_pos h.pos 3)).trans_le
    (h.inv_pow_three_le_measureReal_closedBall.trans (measureReal_mono hS))

/-- Conditioning on a set `S` containing the disc `|x| ≤ κ` keeps the lower bound of
Definition 2.2 on every larger disc `|x| ≤ κ'`, with constant `κ'`: on the disc `|x| ≤ κ` the
conditional law is `P(S)⁻¹ ν`, and `P(S)⁻¹ ≥ 1`. -/
private theorem sq_re_div_le_setIntegral_cond [IsProbabilityMeasure ν]
    (h : HasControlledSecondMoment ν κ) {S : Set ℂ} (hS : closedBall 0 κ ⊆ S) {κ' : ℝ}
    (hκ' : κ ≤ κ') (z w : ℂ) :
    z.re ^ 2 / κ' ≤ ∫ x in closedBall 0 κ', (z * x - w).re ^ 2 ∂ν[|S] := by
  have hpos := h.measureReal_pos_of_closedBall_subset hS
  calc z.re ^ 2 / κ' ≤ z.re ^ 2 / κ := div_le_div_of_nonneg_left (sq_nonneg _) h.pos hκ'
    _ ≤ ∫ x in closedBall 0 κ, (z * x - w).re ^ 2 ∂ν[|S] := by
        rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
          Measure.restrict_restrict measurableSet_closedBall, inter_eq_left.2 hS, smul_eq_mul,
          ENNReal.toReal_inv, ← measureReal_def]
        exact (h.sq_re_div_le_setIntegral z w).trans (le_mul_of_one_le_left
          (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _)
          ((one_le_inv₀ hpos).2 measureReal_le_one))
    _ ≤ ∫ x in closedBall 0 κ', (z * x - w).re ^ 2 ∂ν[|S] :=
        setIntegral_closedBall_re_mul_sub_sq_mono z w hκ'

/-- **Conditioning keeps a controlled second moment.** If a probability law `ν` has `κ`-controlled
second moment, then its conditioning `ν[|S]` on any set `S` containing the disc `|x| ≤ κ` has
`κ / P(S)`-controlled second moment. -/
theorem cond [IsProbabilityMeasure ν] (h : HasControlledSecondMoment ν κ) {S : Set ℂ}
    (hS : closedBall 0 κ ⊆ S) : HasControlledSecondMoment ν[|S] (κ / ν.real S) := by
  have hκ := h.pos
  have hpos := h.measureReal_pos_of_closedBall_subset hS
  have hκS : κ ≤ κ / ν.real S := le_div_self hκ.le hpos measureReal_le_one
  have hinv : (ν S)⁻¹ = ENNReal.ofReal (ν.real S)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hpos, ofReal_measureReal]
  refine ⟨h.one_le.trans hκS, ?_, h.sq_re_div_le_setIntegral_cond hS hκS⟩
  -- `E[|x|² | S] = P(S)⁻¹ E[|x|² 1_S] ≤ κ / P(S)`.
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, hinv]
  calc ENNReal.ofReal (ν.real S)⁻¹ * ∫⁻ x in S, ‖x‖ₑ ^ 2 ∂ν
      ≤ ENNReal.ofReal (ν.real S)⁻¹ * ENNReal.ofReal κ := by
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans h.lintegral_enorm_sq_le
    _ = ENNReal.ofReal (κ / ν.real S) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), inv_mul_eq_div]

/-- **Truncation keeps a controlled second moment, uniformly in the truncation level.** If a
probability law `ν` has `κ`-controlled second moment and `κ ≤ T`, then its conditioning
`ν[|closedBall 0 T]` on the disc `|x| ≤ T` has `2 κ`-controlled second moment. -/
theorem cond_closedBall [IsProbabilityMeasure ν] (h : HasControlledSecondMoment ν κ) {T : ℝ}
    (hκT : κ ≤ T) : HasControlledSecondMoment ν[|closedBall 0 T] (2 * κ) := by
  have hκ := h.pos
  have hT0 : 0 < T := hκ.trans_le hκT
  have hB : closedBall (0 : ℂ) κ ⊆ closedBall 0 T := closedBall_subset_closedBall hκT
  refine ⟨by linarith [h.one_le], ?_, h.sq_re_div_le_setIntegral_cond hB (by linarith)⟩
  rcases le_or_gt (T ^ 2) (2 * κ) with hT | hT
  · -- The conditional law lives on the disc `|x| ≤ T`, so its second moment is at most
    -- `T² ≤ 2 κ`.
    calc ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν[|closedBall 0 T]
        ≤ ∫⁻ _, ENNReal.ofReal (T ^ 2) ∂ν[|closedBall 0 T] := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_cond_mem measurableSet_closedBall] with x hx
          rw [mem_closedBall_zero_iff] at hx
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg x) hx 2)
      _ ≤ ENNReal.ofReal (T ^ 2) := by
          rw [lintegral_const]
          exact mul_le_of_le_one_right' prob_le_one
      _ ≤ ENNReal.ofReal (2 * κ) := ENNReal.ofReal_le_ofReal hT
  · -- Otherwise Chebyshev gives `P(|x| > T) ≤ κ / T² ≤ 1 / 2`, so conditioning on the disc
    -- multiplies the second moment by at most `2`.
    have hcompl : ν.real (closedBall 0 T)ᶜ ≤ κ / T ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (h.measure_compl_closedBall_le hT0)
    rw [probReal_compl_eq_one_sub measurableSet_closedBall] at hcompl
    have hhalf : κ / T ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    refine (h.cond hB).lintegral_enorm_sq_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- A law with `κ`-controlled second moment gives positive mass to the disc `|x| ≤ T` once
`κ ≤ T`, so its conditioning `ν[|closedBall 0 T]` on that disc is a probability law. -/
theorem isProbabilityMeasure_cond_closedBall (h : HasControlledSecondMoment ν κ) {T : ℝ}
    (hκT : κ ≤ T) : IsProbabilityMeasure ν[|closedBall 0 T] := by
  have := h.isFiniteMeasure
  refine cond_isProbabilityMeasure fun h0 ↦ ?_
  -- The disc `|x| ≤ κ` inside it has mass at least `κ⁻³ > 0`.
  have h3 := h.inv_pow_three_le_measureReal_closedBall
  rw [measureReal_def, measure_mono_null (closedBall_subset_closedBall hκT) h0,
    ENNReal.toReal_zero] at h3
  exact (inv_pos.2 (pow_pos h.pos 3)).not_ge h3

end HasControlledSecondMoment

/-- **Controlled second moment up to a phase** (Tao–Vu, Lemma 2.4). If a probability measure `ν`
on `ℂ` has finite second moment and is not a point mass, then for some phase `θ` and some `κ`,
the law of `exp(i θ) x` under `x ∼ ν` has `κ`-controlled second moment. -/
theorem exists_hasControlledSecondMoment_map_mul {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν2 : MemLp id 2 ν) (hν : ∀ c, ν ≠ Measure.dirac c) :
    ∃ θ : ℝ, ∃ κ, HasControlledSecondMoment (ν.map (cexp (θ * I) * ·)) κ := by
  -- Fix a disc `|x| ≤ r` on which `ν` is not almost surely constant. The centred second moment
  -- `S` of `ν` restricted to it is positive.
  obtain ⟨n, hr⟩ := exists_forall_not_ae_eq_restrict_of_directed
    (Monotone.directed_le fun _ _ h ↦ closedBall_subset_closedBall (Nat.cast_le.2 h))
    (iUnion_closedBall_nat 0)
    fun c hc ↦ hν c (by simpa using (hasLaw_dirac_of_ae_eq (X := id) hc).map_eq)
  set r : ℝ := (n : ℝ)
  set ρ := ν.restrict (closedBall 0 r)
  have hρ2 : MemLp id 2 ρ := hν2.restrict _
  set m := ⨍ y, y ∂ρ
  set S := ∫ x, ‖x - m‖ ^ 2 ∂ρ
  have hS : 0 < S := by
    refine (integral_nonneg fun x ↦ sq_nonneg _).lt_of_ne fun hS0 ↦ hr m ?_
    have h2 : Integrable (fun x : ℂ ↦ ‖x - m‖ ^ 2) ρ :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 (hρ2.sub (memLp_const m))
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) h2).1 hS0.symm]
      with x hx
    simpa [sub_eq_zero] using hx
  -- A phase gives `Re(z)² S / 2 ≤ E[Re(z exp(i θ) x - w)² 1_{|x| ≤ r}]`. Truncated integrals
  -- grow with the radius, so any `κ ≥ max(1, E|x|², r, 2 / S)` works.
  obtain ⟨θ, hθ⟩ := exists_forall_sq_re_mul_le_integral ρ
  set u := cexp (θ * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  have hM : Integrable (fun x : ℂ ↦ ‖x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 hν2
  set κ := max (max 1 (∫ x, ‖x‖ ^ 2 ∂ν)) (max r (2 / S))
  have hκM : ∫ x, ‖x‖ ^ 2 ∂ν ≤ κ := le_max_of_le_left (le_max_right _ _)
  have hκr : r ≤ κ := le_max_of_le_right (le_max_left _ _)
  have hκS : 2 ≤ κ * S := (div_le_iff₀ hS).1 (le_max_of_le_right (le_max_right _ _))
  have hmeas : Measurable fun x : ℂ ↦ u * x := measurable_const_mul u
  refine ⟨θ, κ, le_max_of_le_left (le_max_left _ _), ?_, fun z w ↦ ?_⟩
  · rw [lintegral_map (by fun_prop) hmeas]
    simp only [← ofReal_norm, norm_mul, hu, one_mul]
    rw [← lintegral_congr fun x ↦ ENNReal.ofReal_pow (norm_nonneg x) 2,
      ← ofReal_integral_eq_lintegral_ofReal hM (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hκM
  · have hpre : (fun x ↦ u * x) ⁻¹' closedBall 0 κ = closedBall 0 κ := by
      ext x
      simp [hu]
    rw [setIntegral_map measurableSet_closedBall (by fun_prop) hmeas.aemeasurable, hpre]
    calc z.re ^ 2 / κ ≤ z.re ^ 2 * S / 2 := by
          rw [div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [sq_nonneg z.re]
      _ ≤ ∫ x in closedBall 0 r, (z * (u * x) - w).re ^ 2 ∂ν := hθ z w
      _ ≤ ∫ x in closedBall 0 κ, (z * (u * x) - w).re ^ 2 ∂ν := by
          simpa only [mul_assoc] using setIntegral_closedBall_re_mul_sub_sq_mono (z * u) w hκr

end TauCeti.Probability
