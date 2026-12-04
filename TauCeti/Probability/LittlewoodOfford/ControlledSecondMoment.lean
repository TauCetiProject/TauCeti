/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Probability.HasLaw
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
* `TauCeti.Probability.HasControlledSecondMoment.mono`: a law that is finite on compact sets and
  has `κ`-controlled second moment has `κ'`-controlled second moment for every `κ' ≥ κ`.

## Implementation notes

Tao and Vu rotate by a phase after replacing the variable by its conditioning on `|x| ≤ κ`. Here
the radius is fixed first: on a closed disc where `ν` is not almost surely constant, with centred
second moments `S = ∫ ‖x - m‖²` and `T = ∫ (x - m)²`, the phase `exp(i θ)` with
`exp(2 i θ) T = ‖T‖` gives `E[Re(z exp(i θ) x - w)² 1_{|x| ≤ r}] ≥ Re(z)² S / 2`, because
`‖T‖ ≤ S`. The truncated integral only grows with the radius, so any
`κ ≥ max(1, E|x|², r, 2 / S)` works.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, Definition 2.2 and Lemma 2.4, https://arxiv.org/abs/0708.2895.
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

/-- A larger constant also controls the second moment. -/
theorem mono [IsFiniteMeasureOnCompacts ν] (h : HasControlledSecondMoment ν κ) {κ' : ℝ}
    (hκ : κ ≤ κ') : HasControlledSecondMoment ν κ' where
  one_le := h.one_le.trans hκ
  lintegral_enorm_sq_le := h.lintegral_enorm_sq_le.trans (ENNReal.ofReal_le_ofReal hκ)
  sq_re_div_le_setIntegral z w :=
    calc z.re ^ 2 / κ' ≤ z.re ^ 2 / κ := div_le_div_of_nonneg_left (sq_nonneg _) h.pos hκ
      _ ≤ ∫ x in closedBall 0 κ, (z * x - w).re ^ 2 ∂ν := h.sq_re_div_le_setIntegral z w
      _ ≤ ∫ x in closedBall 0 κ', (z * x - w).re ^ 2 ∂ν :=
        setIntegral_closedBall_re_mul_sub_sq_mono z w hκ

/-- A law with `κ`-controlled second moment gives the disc `|x| ≤ κ` mass at least `κ⁻³`. -/
theorem inv_pow_three_le_measureReal_closedBall [IsFiniteMeasure ν]
    (h : HasControlledSecondMoment ν κ) : (κ ^ 3)⁻¹ ≤ ν.real (closedBall 0 κ) := by
  have hκ := h.pos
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

end HasControlledSecondMoment

/-- A probability measure on `ℂ` that is not a point mass is not almost surely constant on some
closed disc about `0`. -/
private theorem exists_forall_not_ae_eq_restrict_closedBall {ν : Measure ℂ}
    [IsProbabilityMeasure ν] (hν : ∀ c, ν ≠ Measure.dirac c) :
    ∃ r : ℝ, ∀ c : ℂ, ¬∀ᵐ x ∂ν.restrict (closedBall 0 r), x = c := by
  by_contra! h
  choose c hc using fun n : ℕ ↦ h n
  -- Some disc `|x| ≤ N` has positive mass.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ν.restrict (closedBall 0 N) ≠ 0 := by
    by_contra! h0
    have : ν (⋃ n : ℕ, closedBall (0 : ℂ) n) = 0 :=
      measure_iUnion_null fun n ↦ by simpa using congrArg (· univ) (h0 n)
    simp [iUnion_closedBall_nat] at this
  -- The constants on the larger discs all agree with the one on that disc.
  have hcN : ∀ n : ℕ, c (n + N) = c N := fun n ↦ by
    have := ae_neBot.2 hN
    have h1 : ∀ᵐ x ∂ν.restrict (closedBall 0 N), x = c (n + N) :=
      ae_restrict_of_ae_restrict_of_subset
        (closedBall_subset_closedBall (by simp)) (hc (n + N))
    obtain ⟨x, hx1, hx2⟩ := (h1.and (hc N)).exists
    exact hx1.symm.trans hx2
  have hunion : ⋃ n : ℕ, closedBall (0 : ℂ) ↑(n + N) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨⌈‖x‖⌉₊, by
      rw [mem_closedBall_zero_iff]
      exact (Nat.le_ceil _).trans (by simp)⟩
  have hae : ∀ᵐ x ∂ν, x = c N := by
    rw [← Measure.restrict_univ (μ := ν), ← hunion, ae_restrict_iUnion_iff]
    exact fun n ↦ hcN n ▸ hc (n + N)
  exact hν (c N) (by simpa using (hasLaw_dirac_of_ae_eq (X := id) hae).map_eq)

/-- At a fixed truncation, a phase turns the real direction into one carrying at least half of
the variance: for a finite measure `ρ` on `ℂ` with finite second moment, mean `m` and centred
second moment `S = ∫ ‖x - m‖² dρ`, some `θ` gives `Re(z)² S / 2 ≤ ∫ Re(z exp(i θ) x - w)² dρ` for
all `z w : ℂ`. -/
private theorem exists_forall_sq_re_mul_le_integral {ρ : Measure ℂ} [IsFiniteMeasure ρ]
    (hρ : MemLp id 2 ρ) :
    ∃ θ : ℝ, ∀ z w : ℂ, z.re ^ 2 * (∫ x, ‖x - ⨍ y, y ∂ρ‖ ^ 2 ∂ρ) / 2 ≤
      ∫ x, (z * (cexp (θ * I) * x) - w).re ^ 2 ∂ρ := by
  set m := ⨍ y, y ∂ρ
  set S := ∫ x, ‖x - m‖ ^ 2 ∂ρ
  set T := ∫ x, (x - m) ^ 2 ∂ρ
  have hTS : ‖T‖ ≤ S := (norm_integral_le_integral_norm _).trans_eq (by simp [S, norm_pow])
  -- The phase `θ = -arg T / 2` turns `exp(2 i θ) T` into the nonnegative real `‖T‖`.
  set θ := -(arg T / 2)
  set u := cexp (θ * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  have hθ : u ^ 2 * T = ‖T‖ := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I T]
    rw [sq, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
    have : (θ : ℂ) * I + θ * I + arg T * I = 0 := by push_cast [θ]; ring
    rw [this, Complex.exp_zero, mul_one]
  refine ⟨θ, fun z w ↦ ?_⟩
  -- With `z = a + b i`, the centred part of `∫ Re(z u x - w)²` is
  -- `((a² + b²) S + (a² - b²) ‖T‖) / 2 ≥ a² S / 2`, as `‖T‖ ≤ S`.
  have e1 : ‖z * u‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [norm_mul, hu, mul_one, Complex.sq_norm, normSq_apply]
    ring
  have e2 : ((z * u) ^ 2 * T).re = (z.re ^ 2 - z.im ^ 2) * ‖T‖ := by
    rw [mul_pow, mul_assoc, hθ, re_mul_ofReal, sq, mul_re, sq, sq]
  calc z.re ^ 2 * S / 2 ≤ (‖z * u‖ ^ 2 * S + ((z * u) ^ 2 * T).re) / 2 := by
        rw [e1, e2]
        nlinarith [sq_nonneg z.im, sq_nonneg z.re, norm_nonneg T]
    _ ≤ ∫ x, (z * u * x - w).re ^ 2 ∂ρ := by
        rw [integral_re_mul_sub_sq hρ]
        exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg _))
    _ = ∫ x, (z * (u * x) - w).re ^ 2 ∂ρ := by simp only [mul_assoc]

/-- **Controlled second moment up to a phase** (Tao–Vu, Lemma 2.4). If a probability measure `ν`
on `ℂ` has finite second moment and is not a point mass, then for some phase `θ` and some `κ`,
the law of `exp(i θ) x` under `x ∼ ν` has `κ`-controlled second moment. -/
theorem exists_hasControlledSecondMoment_map_mul {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν2 : MemLp id 2 ν) (hν : ∀ c, ν ≠ Measure.dirac c) :
    ∃ θ : ℝ, ∃ κ, HasControlledSecondMoment (ν.map (cexp (θ * I) * ·)) κ := by
  -- Fix a disc `|x| ≤ r` on which `ν` is not almost surely constant. The centred second moment
  -- `S` of `ν` restricted to it is positive.
  obtain ⟨r, hr⟩ := exists_forall_not_ae_eq_restrict_closedBall hν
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
  obtain ⟨θ, hθ⟩ := exists_forall_sq_re_mul_le_integral hρ2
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
