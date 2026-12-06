/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Knopp's inequality

For `f > 0` integrable on `(0, ∞)`, with `log f` integrable on each `(0, x]`,

`∫₀^∞ exp ((1/x) ∫₀ˣ log f) dx < e ∫₀^∞ f`,

the integral form of Carleman's inequality, and the constant `e` is best possible.

## Main results

* `TauCeti.knopp_lt`: Knopp's inequality.
* `TauCeti.knopp_sharp`: for every `c < e` some `f` has `c ∫₀^∞ f < ∫₀^∞ exp ((1/x) ∫₀ˣ log f)`.

## Proof route

The integral analogue of Pólya's proof of Carleman's inequality (Hardy–Littlewood–Pólya,
Theorem 335). For `x > 0`, the strict Jensen inequality for `exp` and the uniform probability on
`(0, x]` (`StrictConvexOn.ae_eq_const_or_map_average_lt`), applied to `log (t f t)`, together with
`(1/x) ∫₀ˣ log t = log x - 1`, gives `exp ((1/x) ∫₀ˣ log f) < e x⁻² ∫₀ˣ t f t`. Equality in Jensen
would make `t f t` constant, so `f = c/t`, which is not integrable on `(0, x]`. Tonelli's theorem
and `∫_t^∞ x⁻² = t⁻¹` give `∫₀^∞ x⁻² ∫₀ˣ t f t = ∫₀^∞ f`, and `lintegral_strict_mono` makes the
inequality strict.

Best constant: for `f t = max t 1 ^ (-1 - ε)`, `∫₀^∞ f = 1 + 1/ε`, and for `x > M ≥ 1` the geometric
mean is at least `exp (1 - 1/M) x^(-1-ε)`, whose integral over `(M, ∞)` is
`exp (1 - 1/M) M^(-ε)/ε`. Choose `M`, then `ε`, so that `c (1 + ε) < exp (1 - 1/M) M^(-ε)`.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952, Theorem 335, p. 250.
-/

public section

open Set MeasureTheory Filter Real
open scoped ENNReal

namespace TauCeti

/-- `t f t` is integrable on `(0, x]` when `f` is integrable on `(0, ∞)`. -/
private theorem integrableOn_mul_Ioc {f : ℝ → ℝ} (hfi : IntegrableOn f (Ioi 0)) (x : ℝ) :
    IntegrableOn (fun t ↦ t * f t) (Ioc 0 x) := by
  have := ((integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2
    (hfi.mono_set Ioc_subset_Ioi_self)).mul_continuousOn continuousOn_id
      (isCompact_Icc (a := 0) (b := x))
  simpa only [mul_comm, id] using this.mono_set Ioc_subset_Icc_self

/-- The pointwise step, by the strict Jensen inequality: the geometric mean of `f` on `(0, x]`
is less than `e x⁻² ∫₀ˣ t f t`. -/
private theorem exp_average_log_lt {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x)
    (hfi : IntegrableOn f (Ioi 0))
    (hlog : ∀ x, 0 < x → IntegrableOn (fun t ↦ Real.log (f t)) (Ioc 0 x)) {x : ℝ} (hx : 0 < x) :
    exp (x⁻¹ * ∫ t in Ioc 0 x, Real.log (f t)) <
      exp 1 * (x ^ 2)⁻¹ * ∫ t in Ioc 0 x, t * f t := by
  set μ := volume.restrict (Ioc 0 x)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hμ : μ.real univ = x := by simp [μ, hx.le]
  have hfx : IntegrableOn f (Ioc 0 x) := hfi.mono_set Ioc_subset_Ioi_self
  have hlogt : IntegrableOn Real.log (Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1 intervalIntegral.intervalIntegrable_log'
  have htf := integrableOn_mul_Ioc hfi x
  set g : ℝ → ℝ := fun t ↦ Real.log t + Real.log (f t)
  have hgi : Integrable g μ := hlogt.add (hlog x hx)
  have hexpg : (fun t ↦ exp (g t)) =ᵐ[μ] fun t ↦ t * f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [g, exp_add, exp_log ht.1, exp_log (hf t ht.1)]
  have hexpgi : Integrable (exp ∘ g) μ := htf.congr hexpg.symm
  have hI : ∫ t in Ioc 0 x, Real.log t = x * Real.log x - x := by
    rw [← intervalIntegral.integral_of_le hx.le, integral_log]; simp
  rcases strictConvexOn_exp.ae_eq_const_or_map_average_lt continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun _ ↦ trivial) hgi hexpgi with hc | hlt
  · exfalso
    set c := ⨍ t, g t ∂μ
    -- `t f t` is a.e. the constant `exp c`, so `t⁻¹ = exp (-c) f t` would be integrable.
    have hinv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 x) := by
      refine (hfx.const_mul (exp (-c))).congr ?_
      filter_upwards [hc, hexpg, ae_restrict_mem measurableSet_Ioc] with t hct het ht
      have h1 : t * f t = exp c := by rw [← het, hct, Function.const_apply]
      have h2 : exp (-c) * exp c = 1 := by rw [← exp_add]; simp
      rw [show f t = exp c / t by rw [eq_div_iff ht.1.ne', mul_comm, h1], ← mul_div_assoc, h2,
        one_div]
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2 hinv
    rw [intervalIntegrable_inv_iff] at this
    rcases this with h | h
    · exact hx.ne h
    · exact h left_mem_uIcc
  · rw [average_eq, average_eq, hμ, smul_eq_mul, smul_eq_mul, integral_add hlogt (hlog x hx),
      hI, integral_congr_ae hexpg] at hlt
    have hexp : exp (x⁻¹ * (x * Real.log x - x + ∫ t in Ioc 0 x, Real.log (f t))) =
        x * exp (-1) * exp (x⁻¹ * ∫ t in Ioc 0 x, Real.log (f t)) := by
      rw [← exp_log hx, ← exp_add, ← exp_add, exp_log hx]
      congr 1
      field_simp
      ring
    rw [hexp] at hlt
    have h1 : exp 1 * exp (-1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    set E := exp (x⁻¹ * ∫ t in Ioc 0 x, Real.log (f t))
    calc E = exp 1 * exp (-1) * (x⁻¹ * x) * E := by
          rw [h1, inv_mul_cancel₀ hx.ne', one_mul, one_mul]
      _ = exp 1 * x⁻¹ * (x * exp (-1) * E) := by ring
      _ < exp 1 * x⁻¹ * (x⁻¹ * ∫ t in Ioc 0 x, t * f t) := by gcongr
      _ = _ := by ring

/-- `∫⁻_{[t, ∞)} x⁻² = t⁻¹` for `t > 0`. -/
private theorem lintegral_Ici_inv_sq {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in Ici t, ENNReal.ofReal ((x ^ 2)⁻¹) = ENNReal.ofReal t⁻¹ := by
  have hrpow : ∀ x ∈ Ioi t, ENNReal.ofReal ((x ^ 2)⁻¹) = ENNReal.ofReal (x ^ (-2 : ℝ)) :=
    fun x hx ↦ by rw [Real.rpow_neg (ht.trans (mem_Ioi.1 hx)).le, Real.rpow_two]
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, setLIntegral_congr_fun measurableSet_Ioi hrpow,
    TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by norm_num) ht]
  norm_num [Real.rpow_neg_one]

/-- By Tonelli's theorem and `∫_t^∞ x⁻² dx = t⁻¹`, `∫₀^∞ x⁻² ∫₀ˣ t f t dt dx = ∫₀^∞ f`. -/
private theorem lintegral_inv_sq_mul_lintegral_Ioc {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal ((x ^ 2)⁻¹) * ∫⁻ t in Ioc 0 x, ENNReal.ofReal (t * f t) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (f t) := by
  set F : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t * f t)
  have hF : AEMeasurable F (volume.restrict (Ioi 0)) :=
    (measurable_id.aemeasurable.mul hf).ennreal_ofReal
  set K : ℝ → ℝ → ℝ≥0∞ := fun x t ↦ (Iic x).indicator (fun t ↦ ENNReal.ofReal ((x ^ 2)⁻¹) * F t) t
  have hK : AEMeasurable (Function.uncurry K)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have : Function.uncurry K = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
        fun p ↦ ENNReal.ofReal ((p.1 ^ 2)⁻¹) * F p.2 := by
      ext ⟨x, t⟩; simp [K, indicator]
    rw [this]
    exact ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 ^ 2)⁻¹)).aemeasurable.mul
      hF.comp_snd).indicator (measurableSet_le measurable_snd measurable_fst)
  have hin : ∀ x, ∫⁻ t in Ioi 0, K x t = ENNReal.ofReal ((x ^ 2)⁻¹) * ∫⁻ t in Ioc 0 x, F t := by
    intro x
    simp only [K]
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hout : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ x in Ioi 0, K x t = ENNReal.ofReal (f t) := by
    intro t ht
    have ht : 0 < t := mem_Ioi.1 ht
    have hK' : (fun x ↦ K x t) = (Ici t).indicator fun x ↦ ENNReal.ofReal ((x ^ 2)⁻¹) * F t := by
      ext x; simp [K, indicator, mem_Ici]
    rw [hK', lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.2 (Ici_subset_Ioi.2 ht), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ici_inv_sq ht, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
    congr 1; exact inv_mul_cancel_left₀ ht.ne' _
  calc _ = ∫⁻ x in Ioi 0, ∫⁻ t in Ioi 0, K x t := by simp only [hin]
    _ = ∫⁻ t in Ioi 0, ∫⁻ x in Ioi 0, K x t := lintegral_lintegral_swap hK
    _ = _ := setLIntegral_congr_fun measurableSet_Ioi hout

/-- **Knopp's inequality**, the integral form of Carleman's inequality. If `f > 0` on `(0, ∞)`
is integrable there and `log f` is integrable on each `(0, x]`, then
`∫₀^∞ exp ((1/x) ∫₀ˣ log f) dx < e ∫₀^∞ f`. -/
theorem knopp_lt {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x) (hfi : IntegrableOn f (Ioi 0))
    (hlog : ∀ x, 0 < x → IntegrableOn (fun t ↦ Real.log (f t)) (Ioc 0 x)) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp (x⁻¹ * ∫ t in Ioc 0 x, Real.log (f t))) <
      ENNReal.ofReal (Real.exp 1) * ∫⁻ x in Ioi 0, ENNReal.ofReal (f x) := by
  set G : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((x ^ 2)⁻¹) *
    ∫⁻ t in Ioc 0 x, ENNReal.ofReal (t * f t)
  have hlt : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (x⁻¹ * ∫ t in Ioc 0 x, Real.log (f t))) <
      ENNReal.ofReal (Real.exp 1) * G x := by
    intro x hx
    have hx : 0 < x := mem_Ioi.1 hx
    have hJ : ENNReal.ofReal (∫ t in Ioc 0 x, t * f t) =
        ∫⁻ t in Ioc 0 x, ENNReal.ofReal (t * f t) :=
      ofReal_integral_eq_lintegral_ofReal (integrableOn_mul_Ioc hfi x)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          (mul_pos ht.1 (hf t ht.1)).le)
    have h := exp_average_log_lt hf hfi hlog hx
    rw [mul_assoc] at h
    simp only [G, ← hJ, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (x ^ 2)⁻¹),
      ← ENNReal.ofReal_mul (exp_pos 1).le]
    exact (ENNReal.ofReal_lt_ofReal_iff ((exp_pos _).trans h)).2 h
  have hRHS : ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp 1) * G x =
      ENNReal.ofReal (Real.exp 1) * ∫⁻ x in Ioi 0, ENNReal.ofReal (f x) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_inv_sq_mul_lintegral_Ioc hfi.aemeasurable]
  have hfin : ENNReal.ofReal (Real.exp 1) * ∫⁻ x in Ioi 0, ENNReal.ofReal (f x) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfi.lintegral_lt_top.ne
  -- `x ↦ ∫⁻ t in Ioc 0 x, t f t` is monotone, hence measurable.
  have hmono : Monotone fun x : ℝ ↦ ∫⁻ t in Ioc 0 x, ENNReal.ofReal (t * f t) :=
    fun a b hab ↦ lintegral_mono_set (Ioc_subset_Ioc_right hab)
  have hG : Measurable fun x ↦ ENNReal.ofReal (Real.exp 1) * G x :=
    ((by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal ((x ^ 2)⁻¹)).mul
      hmono.measurable).const_mul _
  rw [← hRHS]
  refine lintegral_strict_mono (by simp [Measure.restrict_eq_zero]) hG.aemeasurable ?_
    (ae_restrict_of_forall_mem measurableSet_Ioi hlt)
  exact ne_top_of_le_ne_top (hRHS ▸ hfin)
    (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hlt x hx).le))

/-- The extremal family `f t = max t 1 ^ (-1 - ε)` has `∫₀^∞ f = 1 + ε⁻¹` for `ε > 0`. -/
private theorem lintegral_max_rpow {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (max t 1 ^ (-1 - ε)) = ENNReal.ofReal (1 + ε⁻¹) := by
  have hIoc : ∫⁻ t in Ioc 0 1, ENNReal.ofReal (max t 1 ^ (-1 - ε)) = 1 := by
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 1)
      fun t ht ↦ by simp [max_eq_right ht.2]]
    simp
  have hIoi : ∫⁻ t in Ioi 1, ENNReal.ofReal (max t 1 ^ (-1 - ε)) = ENNReal.ofReal ε⁻¹ := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ ENNReal.ofReal (t ^ (-1 - ε)))
      fun t ht ↦ by simp [max_eq_left (mem_Ioi.1 ht).le],
      TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) one_pos]
    rw [Real.one_rpow, show -1 - ε + 1 = -ε by ring, neg_div_neg_eq, one_div]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), hIoc, hIoi,
    ENNReal.ofReal_add zero_le_one (inv_nonneg.2 hε.le), ENNReal.ofReal_one]

/-- `∫₀ˣ log (max t 1) dt = x log x - x + 1` for `x ≥ 1`. -/
private theorem integral_log_max {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in Ioc 0 x, Real.log (max t 1) = x * Real.log x - x + 1 := by
  have hc : Continuous fun t : ℝ ↦ Real.log (max t 1) :=
    Real.continuousOn_log.comp_continuous (by fun_prop) fun t ↦ by
      simp only [mem_compl_iff, mem_singleton_iff]; exact (lt_max_of_lt_right one_pos).ne'
  have h01 : ∫ t in (0 : ℝ)..1, Real.log (max t 1) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_]
    · simp
    · rw [uIcc_of_le zero_le_one] at ht; simp [max_eq_right ht.2]
  have h1x : ∫ t in (1 : ℝ)..x, Real.log (max t 1) = ∫ t in (1 : ℝ)..x, Real.log t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht; simp [max_eq_left ht.1]
  rw [← intervalIntegral.integral_of_le (zero_le_one.trans hx),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), h01, h1x, integral_log]
  simp

/-- For `x > M ≥ 1`, the geometric mean of `max t 1 ^ (-1 - ε)` on `(0, x]` is at least
`exp (1 - M⁻¹) x^(-1-ε)`. -/
private theorem le_exp_integral_log_max {ε M x : ℝ} (hε : 0 < ε) (hM : 1 ≤ M) (hx : M < x) :
    exp (1 - M⁻¹) * x ^ (-1 - ε) ≤
      exp (x⁻¹ * ∫ t in Ioc 0 x, Real.log (max t 1 ^ (-1 - ε))) := by
  have hx0 : 0 < x := by linarith
  have hlog : ∀ t, Real.log (max t 1 ^ (-1 - ε)) = (-1 - ε) * Real.log (max t 1) := fun t ↦
    Real.log_rpow (lt_max_of_lt_right one_pos) _
  simp only [hlog]
  rw [integral_const_mul, integral_log_max (by linarith),
    show x⁻¹ * ((-1 - ε) * (x * Real.log x - x + 1)) =
      Real.log x * (-1 - ε) + (1 + ε) * (1 - x⁻¹) by field_simp; ring,
    exp_add, ← Real.rpow_def_of_pos hx0, mul_comm (exp _)]
  have hxM : x⁻¹ ≤ M⁻¹ := inv_anti₀ (by linarith) hx.le
  have h1x : 0 ≤ 1 - x⁻¹ := by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by linarith)
  gcongr
  nlinarith

/-- The constant `e` in Knopp's inequality is best possible: for every `c < e` there is an `f`
satisfying the hypotheses of `knopp_lt` with `c ∫₀^∞ f < ∫₀^∞ exp ((1/x) ∫₀ˣ log f) dx`. -/
theorem knopp_sharp {c : ℝ≥0∞} (hc : c < ENNReal.ofReal (Real.exp 1)) :
    ∃ f : ℝ → ℝ, (∀ x, 0 < x → 0 < f x) ∧ IntegrableOn f (Ioi 0) ∧
      (∀ x, 0 < x → IntegrableOn (fun t ↦ Real.log (f t)) (Ioc 0 x)) ∧
      c * ∫⁻ x in Ioi 0, ENNReal.ofReal (f x) <
        ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp (x⁻¹ * ∫ t in Ioc 0 x, Real.log (f t))) := by
  obtain ⟨c, hc0, rfl⟩ : ∃ c' : ℝ, 0 ≤ c' ∧ c = ENNReal.ofReal c' :=
    ⟨c.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hc.ne_top).symm⟩
  have hce : c < exp 1 := (ENNReal.ofReal_lt_ofReal_iff (exp_pos 1)).1 hc
  -- Choose `M ≥ 1` with `c < exp (1 - M⁻¹)`, then `ε > 0` with `c (1 + ε) < exp (1 - M⁻¹) M^(-ε)`.
  obtain ⟨M, hM, hcM⟩ : ∃ M : ℝ, 1 ≤ M ∧ c < exp (1 - M⁻¹) := by
    have : Tendsto (fun M : ℝ ↦ exp (1 - M⁻¹)) atTop (nhds (exp (1 - 0))) :=
      (continuous_exp.tendsto _).comp (tendsto_const_nhds.sub tendsto_inv_atTop_zero)
    rw [sub_zero] at this
    exact ((eventually_ge_atTop 1).and (this.eventually (lt_mem_nhds hce))).exists
  obtain ⟨ε, hε, hcε⟩ : ∃ ε : ℝ, 0 < ε ∧ c * (1 + ε) < exp (1 - M⁻¹) * M ^ (-ε) := by
    have hcont : Continuous fun ε : ℝ ↦ exp (1 - M⁻¹) * M ^ (-ε) - c * (1 + ε) := by
      have : Continuous fun ε : ℝ ↦ M ^ (-ε) :=
        continuous_const.rpow continuous_neg fun _ ↦ Or.inl (by linarith)
      fun_prop
    have h0 : 0 < exp (1 - M⁻¹) * M ^ (-(0 : ℝ)) - c * (1 + 0) := by simp; linarith
    obtain ⟨ε, hε0, hε⟩ := ((hcont.tendsto 0).eventually (lt_mem_nhds h0)).exists_gt
    exact ⟨ε, hε0, by linarith⟩
  set f : ℝ → ℝ := fun t ↦ max t 1 ^ (-1 - ε)
  have hpos : ∀ t, 0 < f t := fun t ↦ Real.rpow_pos_of_pos (lt_max_of_lt_right one_pos) _
  have hcf : Continuous f :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦
      Or.inl (lt_max_of_lt_right one_pos).ne'
  have hint : ∫⁻ t in Ioi 0, ENNReal.ofReal (f t) = ENNReal.ofReal (1 + ε⁻¹) :=
    lintegral_max_rpow hε
  have hfi : IntegrableOn f (Ioi 0) :=
    (lintegral_ofReal_ne_top_iff_integrable hcf.aestronglyMeasurable
      (ae_of_all _ fun t ↦ (hpos t).le)).1 (hint ▸ ENNReal.ofReal_ne_top)
  have hlogc : Continuous fun t ↦ Real.log (f t) := hcf.log fun t ↦ (hpos t).ne'
  refine ⟨f, fun t _ ↦ hpos t, hfi,
    fun x _ ↦ hlogc.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  have hM0 : 0 < M := by linarith
  have hreal : c * (1 + ε⁻¹) < exp (1 - M⁻¹) * (M ^ (-ε) / ε) := by
    rw [show c * (1 + ε⁻¹) = c * (1 + ε) / ε by field_simp; ring, mul_div_assoc']
    exact div_lt_div_of_pos_right hcε hε
  calc ENNReal.ofReal c * ∫⁻ t in Ioi 0, ENNReal.ofReal (f t)
      = ENNReal.ofReal (c * (1 + ε⁻¹)) := by rw [hint, ← ENNReal.ofReal_mul hc0]
    _ < ENNReal.ofReal (exp (1 - M⁻¹) * (M ^ (-ε) / ε)) :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hreal)).2 hreal
    _ = ∫⁻ x in Ioi M, ENNReal.ofReal (exp (1 - M⁻¹) * x ^ (-1 - ε)) := by
      rw [setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
          ENNReal.ofReal_mul (exp_pos _).le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hM0,
        ← ENNReal.ofReal_mul (exp_pos _).le, show -1 - ε + 1 = -ε by ring, neg_div_neg_eq]
    _ ≤ ∫⁻ x in Ioi M, ENNReal.ofReal (exp (x⁻¹ * ∫ t in Ioc 0 x, Real.log (f t))) :=
      lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        ENNReal.ofReal_le_ofReal (le_exp_integral_log_max hε hM (mem_Ioi.1 hx)))
    _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi hM0.le)

end TauCeti
