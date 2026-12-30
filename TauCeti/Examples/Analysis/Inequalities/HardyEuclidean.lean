/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Deriv.PositivePart
import TauCeti.Analysis.Inequalities.Hardy.Euclidean.Equality
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.HaarToSphere.FinThree
import TauCeti.MeasureTheory.Integral.Lebesgue.Rpow.RayBound
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.NormRpow.Divergence

/-!
# Hardy's inequality with power weights: its hypotheses, and an explicit function

For a `C¹` function `u` on a finite-dimensional real normed space of dimension `n`, Hardy's
inequality with power weights (`TauCeti.hardy_fderiv_rpow_weight_le`) is

`∫ ‖u‖^p ‖x‖^(s - p) ≤ (p / |n + s - p|)^p ∫ ‖Du‖^p ‖x‖^s`,

for `p ≥ 1` and `u` compactly supported when `p < n + s`, or with `u 0 = 0` when `p > n + s`. If
`p > 1` and `n ≥ 1` it is strict for nonzero compactly supported `u`, which for `p > n + s` must
also vanish near the origin (`TauCeti.hardy_fderiv_rpow_weight_lt`).

* **The hypotheses on `u`.** Let `n ≥ 1`. For a nonzero constant the left side is infinite and the
  right side is zero, so for `p < n + s` compact support is needed. For `p > n + s` a bump function
  that is constant near the origin has an infinite left side and a finite right side, so `u 0 = 0`
  is needed.
* **The hypotheses for strictness.** On an inner product space with `n + s > 1`, the two sides are
  equal for `u(x) = (1 - ‖x‖²)₊³` and `p = 1`. In dimension zero both sides can vanish. On the line,
  for `p = 2` and `s = 0`, both sides are infinite for a function that vanishes near the origin and
  is equal to `x` for large `|x|`, so compact support is needed for the strict inequality when
  `p > n + s` as well.
* **Explicit integrals.** For `u(x) = (1 - ‖x‖²)₊³` in `ℝ³`, `∫ u² / ‖x‖² = 4096 π / 3003` and
  `∫ ‖Du‖² = 6144 π / 5005`. Their quotient is `10 / 9`, below the constant `4` of the case `p = 2`,
  `s = 0`. For `p = 1` and `s = 0` both sides are `π / 2`.
-/

public section

open MeasureTheory Module Set Metric Filter
open scoped ContDiff ENNReal Real Topology

namespace TauCeti.Examples.HardyEuclidean

section Hypotheses

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-! ### The hypotheses on the function -/

/-- In dimension `n ≥ 1`, for a nonzero constant function the left side of Hardy's inequality is
infinite and the right side is zero. -/
example [Nontrivial E] {p : ℝ} (hp : 0 < p) (s : ℝ) {c : F} (hc : c ≠ 0) :
    ∫⁻ x : E, ‖c‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ (s - p)) ∂μ = ⊤ ∧
      ∫⁻ x : E, ‖fderiv ℝ (fun _ : E ↦ c) x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ s) ∂μ = 0 := by
  refine ⟨?_, (lintegral_congr fun x ↦ ?_).trans lintegral_zero⟩
  swap
  · rw [← ofReal_norm, fderiv_const_apply, norm_zero, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos hp, zero_mul]
  have hcp : ‖c‖ₑ ^ p ≠ 0 := (ENNReal.rpow_pos (eNorm_pos.2 hc) eNorm_ne_top).ne'
  have htop : ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (s - p)) ∂μ = ⊤ := by
    by_contra h
    refine μ.not_integrable_norm_sub_rpow (s - p) (0 : E) ?_
    simpa only [sub_zero] using (lintegral_ofReal_ne_top_iff_integrable
      (by fun_prop : Measurable fun x : E ↦ ‖x‖ ^ (s - p)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by positivity)).1 h
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top), htop,
    ENNReal.mul_top hcp]

/-- In dimension `n ≥ 1`, for `p > n + s` there is a smooth compactly supported function for which
the left side of Hardy's inequality is infinite and the right side is finite. -/
example [Nontrivial E] {p s : ℝ} (hp : 0 < p) (hps : finrank ℝ E + s < p) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      ∫⁻ x, ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ (s - p)) ∂μ = ⊤ ∧
      ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ s) ∂μ ≠ ⊤ := by
  let u : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hu : ContDiff ℝ ∞ u := u.contDiff
  refine ⟨u, hu, u.hasCompactSupport, ?_, ?_⟩
  · simpa only [sub_zero] using μ.lintegral_enorm_rpow_mul_ofReal_norm_sub_rpow_eq_top p
      (by linarith : s - p ≤ -(finrank ℝ E : ℝ)) (hu.continuous.continuousAt (x := 0))
      (by simp [u.eventuallyEq_one.eq_of_nhds])
  · have hu' : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
    have h0 : (0 : E) ∉ tsupport (fderiv ℝ u) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [u.eventuallyEq_one.fderiv (𝕜 := ℝ)] with x hx
      simpa using hx
    obtain ⟨K, hK, hb⟩ := exists_forall_lintegral_Ioi_enorm_smul_rpow_le
      (a := (finrank ℝ E : ℝ) - 1 + s) hp hu' (u.hasCompactSupport.fderiv (𝕜 := ℝ)) (.inr h0)
    rw [lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi
      (hu'.eNorm.measurable.pow_const p)]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hb)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top hK (measure_ne_top _ _)

/-! ### The hypotheses for strictness -/

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- In dimension zero, for `0 < p < s`, both sides of Hardy's inequality vanish. -/
example [Subsingleton E] {p s : ℝ} (hp : 0 < p) (hps : p < s) (u : E → F) :
    ∫⁻ x, ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ (s - p)) ∂μ = 0 ∧
      ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ s) ∂μ = 0 := by
  have h {a : ℝ} (ha : 0 < a) (x : E) : ‖x‖ ^ a = 0 := by
    rw [Subsingleton.elim x 0, norm_zero, Real.zero_rpow ha.ne']
  simp [h (sub_pos.2 hps), h (hp.trans hps)]

/-- On the line, for `p = 2` and `s = 0`, there is a smooth function that vanishes near the origin
for which both sides of Hardy's inequality are infinite. -/
example : ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (0 : ℝ) ∉ tsupport u ∧
    ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ ((0 : ℝ) - 2)) = ⊤ ∧
    ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (0 : ℝ)) = ⊤ := by
  have hu (x : ℝ) (hx : x ∈ Ioi (2 : ℝ)) : Real.smoothTransition (x ^ 2 - 1) * x = x := by
    rw [Real.smoothTransition.one_of_one_le (by nlinarith [mem_Ioi.1 hx]), one_mul]
  -- both integrands are equal to `1` on `(2, ∞)`
  have htop {f : ℝ → ℝ≥0∞} (hf : ∀ x ∈ Ioi (2 : ℝ), f x = 1) : ∫⁻ x, f x = ⊤ := by
    refine top_unique (le_of_eq_of_le ?_ (setLIntegral_le_lintegral (Ioi (2 : ℝ)) f))
    rw [setLIntegral_congr_fun measurableSet_Ioi hf, setLIntegral_one, Real.volume_Ioi]
  refine ⟨fun x ↦ Real.smoothTransition (x ^ 2 - 1) * x, ?_, ?_, htop fun x hx ↦ ?_,
    htop fun x hx ↦ ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_id
  · rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with x hx
    have hx1 : x ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, ← Real.norm_eq_abs]
      exact (mem_ball_zero_iff.1 hx).le
    simp [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx1)]
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (two_pos.trans hx).ne'
    dsimp only
    rw [hu x hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hx0,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hx0]
    simp
  · have hx1 : fderiv ℝ (fun x ↦ Real.smoothTransition (x ^ 2 - 1) * x) x = fderiv ℝ id x :=
      Filter.EventuallyEq.fderiv_eq (eventually_of_mem (Ioi_mem_nhds hx) hu)
    simp [hx1, ← ofReal_norm]

end Hypotheses

/-! ### The function `(1 - ‖x‖²)₊³` -/

section Cap

variable {E : Type*} [NormedAddCommGroup E]

/-- The function `x ↦ (1 - ‖x‖²)₊³`, supported in the closed unit ball. -/
def cap (x : E) : ℝ := max (1 - ‖x‖ ^ 2) 0 ^ 3

theorem cap_def (x : E) : cap x = max (1 - ‖x‖ ^ 2) 0 ^ 3 := (rfl)

private theorem cap_eq_comp :
    (cap : E → ℝ) = (fun y : ℝ ↦ max y 0 ^ 3) ∘ fun x ↦ 1 - ‖x‖ ^ 2 :=
  funext cap_def

@[simp]
theorem cap_zero : cap (0 : E) = 1 := by simp [cap_def]

@[simp]
theorem cap_eq_zero {x : E} (hx : 1 ≤ ‖x‖) : cap x = 0 := by
  rw [cap_def, max_eq_right (by nlinarith), zero_pow three_ne_zero]

theorem cap_le_cap {x y : E} (h : ‖x‖ ≤ ‖y‖) : cap y ≤ cap x := by
  rw [cap_def, cap_def]
  gcongr

theorem hasCompactSupport_cap [ProperSpace E] : HasCompactSupport (cap : E → ℝ) :=
  .intro (isCompact_closedBall 0 1) fun x hx ↦
    cap_eq_zero (le_of_lt (by simpa using hx))

variable [InnerProductSpace ℝ E]

theorem contDiff_cap : ContDiff ℝ 2 (cap : E → ℝ) := by
  rw [cap_eq_comp]
  exact (contDiff_max_zero_pow (m := 2) (n := 3) (by norm_num)).comp
    (contDiff_const.sub (contDiff_id.norm_sq ℝ))

theorem norm_fderiv_cap (x : E) :
    ‖fderiv ℝ cap x‖ = 6 * ‖x‖ * max (1 - ‖x‖ ^ 2) 0 ^ 2 := by
  have h := (hasDerivAt_max_zero_pow (n := 3) (by norm_num) (1 - ‖x‖ ^ 2)).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1)
  rw [cap_eq_comp, h.fderiv, norm_smul, norm_neg, two_nsmul, ← two_smul ℝ, norm_smul,
    innerSL_apply_norm, Real.norm_of_nonneg (by positivity)]
  norm_num
  ring

/-- For `p = 1` and `n + s > 1` Hardy's inequality is an equality at `(1 - ‖x‖²)₊³`, so the strict
inequality needs `p > 1`. -/
example [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : ℝ} (hs : 1 < finrank ℝ E + s) :
    (cap : E → ℝ) ≠ 0 ∧
      ∫⁻ x : E, ‖cap x‖ₑ ^ (1 : ℝ) * ENNReal.ofReal (‖x‖ ^ (s - 1)) ∂μ =
        ENNReal.ofReal ((1 / |finrank ℝ E + s - 1|) ^ (1 : ℝ)) *
          ∫⁻ x : E, ‖fderiv ℝ cap x‖ₑ ^ (1 : ℝ) * ENNReal.ofReal (‖x‖ ^ s) ∂μ := by
  refine ⟨fun h ↦ by simpa using congrFun h 0, ?_⟩
  simpa [abs_of_pos (sub_pos.2 hs)] using hardy_fderiv_rpow_weight_one_eq_of_antitone_norm (μ := μ)
    hs (contDiff_cap.differentiable two_ne_zero) hasCompactSupport_cap.is_zero_at_infty
    fun _ _ ↦ cap_le_cap

end Cap

section Integrals

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Inside the unit ball, `cap` is `(1 - r²)³` as an extended nonnegative real. -/
private theorem enorm_max_pow_three {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ‖max (1 - r ^ 2) 0 ^ 3‖ₑ = ENNReal.ofReal ((1 - r ^ 2) ^ 3) := by
  have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [max_eq_left h0, Real.eNorm_of_nonneg (by positivity)]

/-- In `ℝ³`, `∫ u² / ‖x‖² = 4096 π / 3003` for `u(x) = (1 - ‖x‖²)₊³`. -/
theorem lintegral_cap_sq_div_norm_sq :
    ∫⁻ x : ℝ³, ‖cap x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ ((0 : ℝ) - 2)) =
      ENNReal.ofReal (4096 * π / 3003) := by
  have hI : ∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ 6 = 1024 / 3003 := by
    have h (r : ℝ) : (1 - r ^ 2) ^ 6 = 1 - 6 * r ^ 2 + 15 * r ^ 4 - 20 * r ^ 6 + 15 * r ^ 8 -
        6 * r ^ 10 + r ^ 12 := by ring
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only [h,
      intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
    norm_num
  have h := lintegral_fun_norm_fin_three_of_forall_lt_eq_zero
    (g := fun r ↦ ‖max (1 - r ^ 2) 0 ^ 3‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (r ^ ((0 : ℝ) - 2)))
    (q := fun r ↦ (1 - r ^ 2) ^ 6) zero_le_one (fun r hr ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r _ ↦ by positivity) (fun r hr ↦ ?_)
  · simp only [cap_def]
    rw [h, hI]
    congr 1
    ring
  · simp [max_eq_right (by nlinarith : 1 - r ^ 2 ≤ 0)]
  · have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hq : r ^ 2 * (((1 - r ^ 2) ^ 3) ^ 2 * r ^ ((0 : ℝ) - 2)) = (1 - r ^ 2) ^ 6 := by
      rw [zero_sub, Real.rpow_neg hr.1.le, Real.rpow_two]
      field_simp [hr.1.ne']
    simp only [enorm_max_pow_three hr, ← hq]
    simp (disch := positivity) only [ENNReal.rpow_two, ENNReal.ofReal_mul, ENNReal.ofReal_pow]

/-- In `ℝ³`, `∫ ‖Du‖² = 6144 π / 5005` for `u(x) = (1 - ‖x‖²)₊³`. -/
theorem lintegral_norm_fderiv_cap_sq :
    ∫⁻ x : ℝ³, ‖fderiv ℝ cap x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (0 : ℝ)) =
      ENNReal.ofReal (6144 * π / 5005) := by
  have hI : ∫ r in (0 : ℝ)..1, 36 * r ^ 4 * (1 - r ^ 2) ^ 4 = 1536 / 5005 := by
    have h (r : ℝ) : 36 * r ^ 4 * (1 - r ^ 2) ^ 4 = 36 * r ^ 4 - 144 * r ^ 6 + 216 * r ^ 8 -
        144 * r ^ 10 + 36 * r ^ 12 := by ring
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only [h,
      intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have h := lintegral_fun_norm_fin_three_of_forall_lt_eq_zero
    (g := fun r ↦ ENNReal.ofReal (6 * r * max (1 - r ^ 2) 0 ^ 2) ^ 2)
    (q := fun r ↦ 36 * r ^ 4 * (1 - r ^ 2) ^ 4) zero_le_one (fun r hr ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r _ ↦ by positivity) (fun r hr ↦ ?_)
  · simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one, ENNReal.rpow_two, ← ofReal_norm,
      norm_fderiv_cap]
    rw [h, hI]
    congr 1
    ring
  · simp [max_eq_right (by nlinarith : 1 - r ^ 2 ≤ 0)]
  · have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hr0 := hr.1.le
    have hq : r ^ 2 * (6 * r * (1 - r ^ 2) ^ 2) ^ 2 = 36 * r ^ 4 * (1 - r ^ 2) ^ 4 := by ring
    simp only [max_eq_left h0, ← hq]
    simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow]

/-- In `ℝ³`, for `p = 2`, `s = 0` and `u(x) = (1 - ‖x‖²)₊³`, the quotient `10 / 9` of the two
integrals in Hardy's inequality is smaller than the constant `(p / |n + s - p|)^p = 4`. -/
example :
    ∫⁻ x : ℝ³, ‖cap x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ ((0 : ℝ) - 2)) =
        ENNReal.ofReal (10 / 9) *
          ∫⁻ x : ℝ³, ‖fderiv ℝ cap x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (0 : ℝ)) ∧
      (10 / 9 : ℝ) < (2 / |(finrank ℝ ℝ³ : ℝ) + 0 - 2|) ^ (2 : ℝ) := by
  constructor
  · rw [lintegral_cap_sq_div_norm_sq, lintegral_norm_fderiv_cap_sq,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · norm_num

/-- In `ℝ³`, `∫ u / ‖x‖ = π / 2` for `u(x) = (1 - ‖x‖²)₊³`. -/
theorem lintegral_cap_div_norm :
    ∫⁻ x : ℝ³, ‖cap x‖ₑ * ENNReal.ofReal (‖x‖ ^ ((0 : ℝ) - 1)) = ENNReal.ofReal (π / 2) := by
  have hI : ∫ r in (0 : ℝ)..1, r * (1 - r ^ 2) ^ 3 = 1 / 8 := by
    have h (r : ℝ) : r * (1 - r ^ 2) ^ 3 = r ^ 1 - 3 * r ^ 3 + 3 * r ^ 5 - r ^ 7 := by ring
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only [h,
      intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have h := lintegral_fun_norm_fin_three_of_forall_lt_eq_zero
    (g := fun r ↦ ‖max (1 - r ^ 2) 0 ^ 3‖ₑ * ENNReal.ofReal (r ^ ((0 : ℝ) - 1)))
    (q := fun r ↦ r * (1 - r ^ 2) ^ 3) zero_le_one (fun r hr ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · simp only [cap_def]
    rw [h, hI]
    congr 1
    ring
  · simp [max_eq_right (by nlinarith : 1 - r ^ 2 ≤ 0)]
  · have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hr0 := hr.1.le
    positivity
  · have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hq : r ^ 2 * ((1 - r ^ 2) ^ 3 * r ^ ((0 : ℝ) - 1)) = r * (1 - r ^ 2) ^ 3 := by
      rw [zero_sub, Real.rpow_neg_one]
      field_simp [hr.1.ne']
    simp only [enorm_max_pow_three hr, ← hq]
    simp (disch := positivity) only [ENNReal.ofReal_mul]

/-- In `ℝ³`, `(n - 1)⁻¹ ∫ ‖Du‖ = π / 2` for `u(x) = (1 - ‖x‖²)₊³`: this is the right side of Hardy's
inequality for `p = 1` and `s = 0`, equal to the left side `∫ u / ‖x‖`. -/
example :
    ENNReal.ofReal ((finrank ℝ ℝ³ : ℝ) + 0 - 1)⁻¹ *
      ∫⁻ x : ℝ³, ‖fderiv ℝ cap x‖ₑ * ENNReal.ofReal (‖x‖ ^ (0 : ℝ)) = ENNReal.ofReal (π / 2) := by
  rw [← lintegral_cap_div_norm]
  exact (hardy_fderiv_rpow_weight_one_eq_of_antitone_norm (E := ℝ³) (s := 0) (by norm_num)
    (contDiff_cap.differentiable two_ne_zero) hasCompactSupport_cap.is_zero_at_infty
    fun _ _ ↦ cap_le_cap).symm

end Integrals

end TauCeti.Examples.HardyEuclidean
