/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Moments.Basic

/-!
# Bennett's inequality

Let `X₁, …, Xₙ` be independent square-integrable real random variables with `Xᵢ ≤ b` almost
surely for some `b > 0`, and let `v` bound the sum of the (uncentred) second moments
`∑ᵢ E Xᵢ²`. Bennett's inequality bounds the moment generating function of the centred sum
`S = ∑ᵢ (Xᵢ - E Xᵢ)` by `E exp (t S) ≤ exp ((v / b²) φ (b t))` for `t ≥ 0`, where
`φ (u) = exp u - u - 1`, and its upper tail by `P(S ≥ ε) ≤ exp (-(v / b²) h (b ε / v))`, where
`h (u) = (1 + u) log (1 + u) - u` is *Bennett's function*, the Legendre transform of `φ`.

Since `h (u) ≥ u² / (2 (1 + u / 3))` for `u ≥ 0` (`TauCeti.sq_div_le_bennettH`), the tail bound
implies Bernstein's `exp (-ε² / (2 (v + b ε / 3)))`
(`ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_of_ae_le`); for large `ε` it is sharper,
decaying like `exp (-(ε / b) log (b ε / v))`, the Poisson rate.

## Main definitions

* `TauCeti.bennettH`: Bennett's function `h (u) = (1 + u) log (1 + u) - u`. With Mathlib's
  `Real.log 0 = 0` it takes the value `1` at `u = -1`, its limit there.

## Main results

* `TauCeti.bennettH_eq_klFun`: `h (u)` is the Kullback–Leibler integrand
  `InformationTheory.klFun` at `1 + u`;
* `TauCeti.isGreatest_bennettH`: for `u > -1`, `h (u)` is the largest value of
  `t u - φ (t)` over real `t`, attained at `t = log (1 + u)`;
* `TauCeti.sq_div_le_bennettH`: `u² / (2 (1 + u / 3)) ≤ h (u)` for `u ≥ 0`;
* `MeasureTheory.MemLp.mgf_sub_integral_le_bennett`: Bennett's bound on the moment generating
  function of one centred variable bounded above;
* `ProbabilityTheory.iIndepFun.mgf_sum_sub_le_bennett`: **Bennett's inequality** for the moment
  generating function of a centred independent sum;
* `ProbabilityTheory.iIndepFun.measureReal_sum_sub_ge_le_bennett`: **Bennett's inequality** for
  the upper tail of a centred independent sum.

## References

* G. Bennett, *Probability inequalities for the sum of independent random variables*,
  J. Amer. Statist. Assoc. 57 (1962), 33–45.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.7, Theorem 2.9 (p. 35).
-/

public section

open MeasureTheory ProbabilityTheory Real InformationTheory

namespace TauCeti

/-- **Bennett's function** `h (u) = (1 + u) log (1 + u) - u`, the Legendre transform of
`φ (t) = exp t - t - 1` on `[-1, ∞)` (`TauCeti.isGreatest_bennettH`). With Mathlib's
`Real.log 0 = 0` its value at `u = -1` is `1`, the limit from the right. -/
noncomputable def bennettH (u : ℝ) : ℝ := (1 + u) * log (1 + u) - u

theorem bennettH_def (u : ℝ) : bennettH u = (1 + u) * log (1 + u) - u := (rfl)

/-- Bennett's function is the Kullback–Leibler integrand `x log x + 1 - x` at `x = 1 + u`. -/
theorem bennettH_eq_klFun (u : ℝ) : bennettH u = klFun (1 + u) := by
  rw [bennettH, klFun_apply]
  ring

@[simp]
theorem bennettH_zero : bennettH 0 = 0 := by simp [bennettH]

@[simp]
theorem bennettH_neg_one : bennettH (-1) = 1 := by simp [bennettH]

/-- Bennett's function is nonnegative on `[-1, ∞)`. -/
theorem bennettH_nonneg {u : ℝ} (hu : -1 ≤ u) : 0 ≤ bennettH u := by
  rw [bennettH_eq_klFun]
  exact klFun_nonneg (by linarith)

/-- **Fenchel–Young inequality for Bennett's function.** For `u ≥ -1` and every real `t`,
`t u - (exp t - t - 1) ≤ h (u)`. -/
theorem mul_sub_le_bennettH {u : ℝ} (hu : -1 ≤ u) (t : ℝ) :
    t * u - (exp t - t - 1) ≤ bennettH u := by
  rw [bennettH]
  rcases hu.eq_or_lt with rfl | hu
  · simp only [add_neg_cancel, log_zero, mul_zero, zero_sub, neg_neg]
    linarith [exp_pos t]
  -- With `y = 1 + u > 0` and `s = t - log y`, the gap is `y (exp s - 1 - s) ≥ 0`.
  have hy : 0 < 1 + u := by linarith
  have hexp : exp t = (1 + u) * exp (t - log (1 + u)) := by
    rw [exp_sub, exp_log hy, mul_div_cancel₀ _ hy.ne']
  have hs := add_one_le_exp (t - log (1 + u))
  rw [hexp]
  nlinarith [mul_le_mul_of_nonneg_left hs hy.le]

/-- **Bennett's function is the Legendre transform of `exp t - t - 1`.** For `u > -1`, `h (u)` is
the greatest value of `t u - (exp t - t - 1)` over real `t`, attained at `t = log (1 + u)`. -/
theorem isGreatest_bennettH {u : ℝ} (hu : -1 < u) :
    IsGreatest (Set.range fun t ↦ t * u - (exp t - t - 1)) (bennettH u) := by
  refine ⟨⟨log (1 + u), ?_⟩, ?_⟩
  · dsimp only
    rw [exp_log (by linarith), bennettH]
    ring
  · rintro _ ⟨t, rfl⟩
    exact mul_sub_le_bennettH hu.le t

/-- **Bennett's function dominates Bernstein's.** For `u ≥ 0`,
`u ^ 2 / (2 * (1 + u / 3)) ≤ h (u)`. This turns Bennett's tail bound into Bernstein's. -/
theorem sq_div_le_bennettH {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / (2 * (1 + u / 3)) ≤ bennettH u := by
  -- Evaluate the Fenchel–Young inequality at Bernstein's choice `t = 3 u / (3 + u) ∈ [0, 3)`,
  -- where Bernstein's bound `exp t - t - 1 ≤ t ^ 2 / (2 (1 - t / 3))` applies.
  have h3u : 0 < 3 + u := by linarith
  set t := 3 * u / (3 + u) with ht_def
  have ht0 : 0 ≤ t := by positivity
  have ht3 : t < 3 := by rw [ht_def, div_lt_iff₀ h3u]; linarith
  have hφ := exp_le_one_add_add_sq_div_of_le le_rfl ht0 ht3
  have hval : t ^ 2 / (2 * (1 - t / 3)) = 3 * u ^ 2 / (2 * (3 + u)) := by
    rw [ht_def]
    field_simp
    ring
  have hlhs : u ^ 2 / (2 * (1 + u / 3)) = t * u - 3 * u ^ 2 / (2 * (3 + u)) := by
    rw [ht_def]
    field_simp
    ring
  rw [hlhs]
  refine le_trans ?_ (mul_sub_le_bennettH (by linarith) t)
  linarith

end TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

namespace MeasureTheory.MemLp

/-- **Bennett's bound for one variable.** If `X` is square integrable and `X ≤ b` almost surely
with `b > 0`, then for `t ≥ 0` the moment generating function of `X - E X` satisfies
`E exp (t (X - E X)) ≤ exp (E X² / b² * (exp (b t) - b t - 1))`. -/
theorem mgf_sub_integral_le_bennett [IsProbabilityMeasure μ] {X : Ω → ℝ} {b t : ℝ}
    (hX : MemLp X 2 μ) (hb : 0 < b) (hle : ∀ᵐ ω ∂μ, X ω ≤ b) (ht : 0 ≤ t) :
    mgf (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) μ t ≤
      exp ((∫ ω, X ω ^ 2 ∂μ) / b ^ 2 * (exp (b * t) - b * t - 1)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  set m := ∫ ω, X ω ∂μ
  set k := (exp (b * t) - b * t - 1) / b ^ 2
  -- Pointwise, `exp (t X) ≤ 1 + t X + k X²`, by the comparison of exponential remainders at
  -- `t X ≤ t b`.
  have hpt : ∀ᵐ ω ∂μ, exp (t * X ω) ≤ 1 + t * X ω + k * X ω ^ 2 := by
    filter_upwards [hle] with ω hω
    have h := sq_mul_exp_sub_one_sub_le_of_le (mul_le_mul_of_nonneg_left hω ht.le)
      (mul_nonneg ht.le hb.le)
    have htb : 0 < (t * b) ^ 2 := by positivity
    have hk : k * X ω ^ 2 = (t * X ω) ^ 2 * (exp (t * b) - 1 - t * b) / (t * b) ^ 2 := by
      simp only [k]
      rw [mul_comm b t]
      field_simp
      ring
    have h' : exp (t * X ω) - 1 - t * X ω ≤ k * X ω ^ 2 := by
      rw [hk, le_div_iff₀ htb]
      linarith
    linarith
  have hint₁ : Integrable (fun ω ↦ 1 + t * X ω) μ := (integrable_const 1).add (hXi.const_mul t)
  have hint : Integrable (fun ω ↦ 1 + t * X ω + k * X ω ^ 2) μ := hint₁.add (hX2.const_mul k)
  have hmgf : mgf X μ t ≤ exp (t * m + k * ∫ ω, X ω ^ 2 ∂μ) :=
    calc mgf X μ t ≤ ∫ ω, (1 + t * X ω + k * X ω ^ 2) ∂μ :=
          integral_mono_ae (integrable_exp_mul_of_le t b ht.le hXi.aemeasurable hle) hint hpt
      _ = 1 + (t * m + k * ∫ ω, X ω ^ 2 ∂μ) := by
          rw [integral_add hint₁ (hX2.const_mul k),
            integral_add (integrable_const 1) (hXi.const_mul t), integral_const_mul,
            integral_const_mul]
          simp [m, add_assoc]
      _ ≤ exp (t * m + k * ∫ ω, X ω ^ 2 ∂μ) := by
          linarith [add_one_le_exp (t * m + k * ∫ ω, X ω ^ 2 ∂μ)]
  simp_rw [sub_eq_add_neg _ m]
  rw [mgf_add_const]
  calc mgf X μ t * exp (t * -m) ≤ exp (t * m + k * ∫ ω, X ω ^ 2 ∂μ) * exp (t * -m) := by gcongr
    _ = exp ((∫ ω, X ω ^ 2 ∂μ) / b ^ 2 * (exp (b * t) - b * t - 1)) := by
        rw [← exp_add]
        congr 1
        simp only [k]
        ring

end MeasureTheory.MemLp

namespace ProbabilityTheory.iIndepFun

variable {ι : Type*} {X : ι → Ω → ℝ} {s : Finset ι} {b v : ℝ}

/-- **Bennett's inequality for the moment generating function.** Let the `Xᵢ`, `i ∈ s`, be
independent and square integrable with `Xᵢ ≤ b` almost surely for some `b > 0`, and let
`∑ i ∈ s, E Xᵢ² ≤ v`. Then for `t ≥ 0` the centred sum `S = ∑ i ∈ s, (Xᵢ - E Xᵢ)` satisfies
`E exp (t S) ≤ exp (v / b² * (exp (b t) - b t - 1))`. -/
theorem mgf_sum_sub_le_bennett (h_indep : iIndepFun X μ) (hb : 0 < b)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hle : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)) μ t ≤
      exp (v / b ^ 2 * (exp (b * t) - b * t - 1)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hcent : iIndepFun (fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ :=
    h_indep.comp (fun i z ↦ z - ∫ ω', X i ω' ∂μ) fun _ ↦ by fun_prop
  have hφ : 0 ≤ exp (b * t) - b * t - 1 := by linarith [add_one_le_exp (b * t)]
  rw [hcent.mgf_sum_of_aemeasurable fun i hi ↦
    (hX i hi).aestronglyMeasurable.aemeasurable.sub_const _]
  calc ∏ i ∈ s, mgf (fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ t
      ≤ ∏ i ∈ s, exp ((∫ ω, X i ω ^ 2 ∂μ) / b ^ 2 * (exp (b * t) - b * t - 1)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ mgf_nonneg)
          fun i hi ↦ (hX i hi).mgf_sub_integral_le_bennett hb (hle i hi) ht
    _ = exp ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) / b ^ 2 * (exp (b * t) - b * t - 1)) := by
        rw [← exp_sum, Finset.sum_div, Finset.sum_mul]
    _ ≤ exp (v / b ^ 2 * (exp (b * t) - b * t - 1)) := by gcongr

/-- **Bennett's inequality.** Let the `Xᵢ`, `i ∈ s`, be independent and square integrable with
`Xᵢ ≤ b` almost surely for some `b > 0`, and let `∑ i ∈ s, E Xᵢ² ≤ v`. Then for `ε ≥ 0` the
centred sum `S = ∑ i ∈ s, (Xᵢ - E Xᵢ)` satisfies `P(S ≥ ε) ≤ exp (-(v / b²) h (b ε / v))`, where
`h = TauCeti.bennettH`. For `v = 0` the bound reads `1`. -/
theorem measureReal_sum_sub_ge_le_bennett (h_indep : iIndepFun X μ) (hb : 0 < b)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hle : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)} ≤
      exp (-(v / b ^ 2 * TauCeti.bennettH (b * ε / v))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hv0 : 0 ≤ v :=
    (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω)).trans hv
  -- For `v = 0` or `ε = 0` the bound is `1`.
  rcases hv0.eq_or_lt with rfl | hv0
  · simp
  rcases hε.eq_or_lt with rfl | hε
  · simp
  -- Otherwise apply Chernoff's bound at `t = log (1 + u) / b` with `u = b ε / v`.
  set S := fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)
  set u := b * ε / v with hu_def
  have hu : 0 < u := by positivity
  set t := log (1 + u) / b with ht_def
  have ht : 0 ≤ t := div_nonneg (log_nonneg (by linarith)) hb.le
  have hS_le : ∀ᵐ ω ∂μ, S ω ≤ ∑ i ∈ s, (b - ∫ ω', X i ω' ∂μ) := by
    filter_upwards [(Filter.eventually_all_finset s).2 hle] with ω hω
    exact Finset.sum_le_sum fun i hi ↦ by linarith [hω i hi]
  have hS_meas : AEMeasurable S μ := Finset.aemeasurable_fun_sum s fun i hi ↦
    (hX i hi).aestronglyMeasurable.aemeasurable.sub_const _
  have hbt : b * t = log (1 + u) := by rw [ht_def]; field_simp
  calc μ.real {ω | ε ≤ S ω}
      ≤ exp (-t * ε) * mgf S μ t :=
        measure_ge_le_exp_mul_mgf ε ht (integrable_exp_mul_of_le t _ ht hS_meas hS_le)
    _ ≤ exp (-t * ε) * exp (v / b ^ 2 * (exp (b * t) - b * t - 1)) := by
        gcongr
        exact h_indep.mgf_sum_sub_le_bennett hb hX hle hv ht
    _ = exp (-(v / b ^ 2 * TauCeti.bennettH u)) := by
        rw [← exp_add, hbt, exp_log (by linarith), TauCeti.bennettH_def]
        congr 1
        rw [ht_def, hu_def]
        field_simp
        ring

end ProbabilityTheory.iIndepFun
