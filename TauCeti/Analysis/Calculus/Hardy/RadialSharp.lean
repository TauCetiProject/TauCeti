/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Hardy.Radial
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Sharpness of the radial Hardy constant

The substitution r = exp x converts the critical radial profile, multiplied by a compactly
supported function of log r, into a compactly supported function on the line. Its Hardy
remainder becomes ordinary Dirichlet energy on that line. Dilating the logarithmic cutoff
makes the remainder arbitrarily small relative to its mass.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace TauCeti

private def radialLogProfile (a : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then r ^ (-a) * g (Real.log r) else 0

private theorem radialLogProfile_eventuallyEq (a : ℝ) (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radialLogProfile a g =ᶠ[𝓝 r] fun x ↦ x ^ (-a) * g (Real.log x) := by
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact ite_eq_left hx

private theorem radialLogProfile_regular {k : ℕ∞ω} {a : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ k g)
    (hgc : HasCompactSupport g) :
    ContDiff ℝ k (radialLogProfile a g) ∧ HasCompactSupport (radialLogProfile a g) ∧
      ∃ ε > 0, EqOn (radialLogProfile a g) 0 (Iio ε) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hgc.isCompact.isBounded
  have hz {r : ℝ} (hr : 0 < r) (hout : Real.log r ∉ Metric.closedBall (0 : ℝ) R) :
      radialLogProfile a g r = 0 := by
    have h := notMem_support.mp (fun hs ↦ hout (hR (subset_tsupport _ hs)))
    simp [radialLogProfile, hr, h]
  have hlo {r : ℝ} (hr : r < Real.exp (-R - 1)) : radialLogProfile a g r = 0 := by
    by_cases hp : 0 < r
    · apply hz hp
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have h := Real.log_lt_log hp hr
      rw [Real.log_exp] at h
      exact fun hh ↦ by linarith [neg_le_abs (Real.log r)]
    · simp [radialLogProfile, hp]
  have hhi {r : ℝ} (hr : Real.exp (R + 1) < r) : radialLogProfile a g r = 0 := by
    have hp := (Real.exp_pos _).trans hr
    apply hz hp
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    have h := Real.log_lt_log (Real.exp_pos _) hr
    rw [Real.log_exp] at h
    exact fun hh ↦ by linarith [le_abs_self (Real.log r)]
  refine ⟨contDiff_iff_contDiffAt.mpr fun r ↦ ?_, ?_,
    ⟨Real.exp (-R - 1), Real.exp_pos _, fun _ h ↦ hlo h⟩⟩
  · by_cases hp : 0 < r
    · exact ((Real.contDiffAt_rpow_const_of_ne hp.ne').mul
        (hg.contDiffAt.comp r (Real.contDiffAt_log.mpr hp.ne'))).congr_of_eventuallyEq
          (radialLogProfile_eventuallyEq a g hp)
    · have hr := (not_lt.mp hp).trans_lt (Real.exp_pos (-R - 1))
      have hz₀ : ContDiffAt ℝ k (fun _ : ℝ ↦ (0 : ℝ)) r := contDiffAt_const
      apply hz₀.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hr] with x hx
      exact hlo hx
  · refine (isCompact_Icc (a := Real.exp (-R - 1)) (b := Real.exp (R + 1))).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_ isClosed_Icc)
    intro r hr
    exact ⟨le_of_not_gt (fun h ↦ hr (hlo h)), le_of_not_gt (fun h ↦ hr (hhi h))⟩

private theorem radialLogProfile_deriv_add {a : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr : 0 < r) :
    r * deriv (radialLogProfile a g) r + a * radialLogProfile a g r =
      r ^ (-a) * deriv g (Real.log r) := by
  have h := ((Real.hasDerivAt_rpow_const (p := -a) (Or.inl hr.ne')).mul
    ((hg.differentiable one_ne_zero (Real.log r)).hasDerivAt.comp r
      (Real.hasDerivAt_log hr.ne'))).congr_of_eventuallyEq (radialLogProfile_eventuallyEq a g hr)
  simp only [Function.comp_apply] at h
  rw [h.deriv, radialLogProfile, ite_eq_left hr, Real.rpow_sub_one hr.ne']
  field_simp
  ring

private theorem radialLogProfile_integral_sq (m : ℕ) (g : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), r ^ m * radialLogProfile ((m + 1 : ℝ) / 2) g r ^ 2) =
      ∫ x, g x ^ 2 := by
  let a : ℝ := (m + 1 : ℝ) / 2
  rw [← integral_comp_exp]
  apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [radialLogProfile, Real.exp_pos, ite_true, Real.log_exp, smul_eq_mul, mul_pow]
  have hm : Real.exp x * Real.exp x ^ m * (Real.exp x ^ (-a)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast (Real.exp x) m, ← Real.exp_mul x (m : ℝ),
      ← Real.exp_mul x (-a), ← Real.rpow_natCast (Real.exp (x * -a)) 2,
      ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    dsimp only [a]
    ring
  -- Identify the positive radial powers using the critical exponent a.
  change Real.exp x * (Real.exp x ^ m * ((Real.exp x ^ (-a)) ^ 2 * g x ^ 2)) = g x ^ 2
  rw [← mul_assoc, ← mul_assoc, hm, one_mul]

private theorem radialLogProfile_remainder (m : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ r in Ioi (0 : ℝ), r ^ m *
      (r * deriv (radialLogProfile ((m + 1 : ℝ) / 2) g) r +
        ((m + 1 : ℝ) / 2) * radialLogProfile ((m + 1 : ℝ) / 2) g r) ^ 2) =
      ∫ x, deriv g x ^ 2 := by
  rw [← radialLogProfile_integral_sq m (deriv g)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  let a : ℝ := (m + 1 : ℝ) / 2
  -- Expose the completed-square integrands before applying the derivative identity.
  change r ^ m * (r * deriv (radialLogProfile a g) r + a * radialLogProfile a g r) ^ 2 =
    r ^ m * radialLogProfile a (deriv g) r ^ 2
  rw [radialLogProfile_deriv_add (a := a) hg hr', radialLogProfile, ite_eq_left hr']

private theorem integral_deriv_sq_comp_div {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {L : ℝ} (hLp : 0 < L) :
    (∫ x, deriv (fun y ↦ φ (y / L)) x ^ 2) = (∫ x, deriv φ x ^ 2) / L := by
  have hd (x : ℝ) : deriv (fun y ↦ φ (y / L)) x = deriv φ (x / L) / L := by
    have h := ((hφ.differentiable one_ne_zero (x / L)).hasDerivAt.comp x
      ((hasDerivAt_id x).div_const L)).deriv
    simpa only [Function.comp_def, div_eq_mul_inv, id_eq, one_mul] using h
  have hp (x : ℝ) :
      deriv (fun y ↦ φ (y / L)) x ^ 2 = L⁻¹ ^ 2 * deriv φ (x / L) ^ 2 := by
    rw [hd, div_eq_mul_inv, mul_pow, mul_comm]
  simp_rw [hp]
  rw [integral_const_mul, Measure.integral_comp_div (fun y ↦ deriv φ y ^ 2) L,
    abs_of_pos hLp, smul_eq_mul]
  field_simp

/-- The radial Hardy constant is sharp for smooth tests supported away from zero. -/
theorem exists_smooth_radialHardy_weighted_lt {m : ℕ} {c : ℝ} (hc : ((m + 1 : ℝ) / 2) ^ 2 < c) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∃ ε > 0, EqOn f 0 (Iio ε)) ∧
      (∫ r in Ioi (0 : ℝ), r ^ (m + 2) * deriv f r ^ 2) <
        c * ∫ r in Ioi (0 : ℝ), r ^ m * f r ^ 2 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  let M : ℝ := ∫ x, φ x ^ 2
  let E : ℝ := ∫ x, deriv φ x ^ 2
  have hM : 0 < M := by
    have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (by simp [φ])
    have hφc : HasCompactSupport (fun x ↦ φ x ^ 2) :=
      φ.hasCompactSupport.comp_left (g := fun x : ℝ ↦ x ^ 2) (by simp)
    exact ((hφ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := 0) hφc (fun _ ↦ sq_nonneg _) (by simp [hφ0]))
  let a : ℝ := (m + 1 : ℝ) / 2
  have hgap : 0 < (c - a ^ 2) * M := mul_pos (sub_pos.mpr hc) hM
  obtain ⟨L, hL⟩ := exists_gt (max 1 (E / ((c - a ^ 2) * M)))
  have hL₁ : 1 < L := (le_max_left _ _).trans_lt hL
  have hLp : 0 < L := zero_lt_one.trans hL₁
  have hsmall : E / L < (c - a ^ 2) * (L * M) := by
    have hEL : E < L * ((c - a ^ 2) * M) :=
      (div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hL)
    have hLL : L * ((c - a ^ 2) * M) ≤ L * (L * ((c - a ^ 2) * M)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hgap.le hL₁.le) hLp.le
    apply (div_lt_iff₀ hLp).mpr
    convert hEL.trans_le hLL using 1
    ring
  let g := fun x : ℝ ↦ φ (x / L)
  have hg : ContDiff ℝ ∞ g := hφ.comp (contDiff_id.div_const _)
  have hgc : HasCompactSupport g := by
    simpa only [g, div_eq_inv_mul, smul_eq_mul] using
      (φ.hasCompactSupport.comp_smul (inv_ne_zero hLp.ne'))
  obtain ⟨hf, hfc, haway⟩ := radialLogProfile_regular (a := a) hg hgc
  have hgM : ∫ x, g x ^ 2 = L * M := by
    simpa only [g, M, abs_of_pos hLp, smul_eq_mul] using
      Measure.integral_comp_div (fun x ↦ φ x ^ 2) L
  have hgE := integral_deriv_sq_comp_div (hφ.of_le (by simp)) hLp
  refine ⟨radialLogProfile a g, hf, hfc, haway, ?_⟩
  have hrem := radialHardy_weighted_remainder (hf.of_le (by simp)) hfc m
  rw [radialLogProfile_remainder m (hg.of_le (by simp)), hgE,
    radialLogProfile_integral_sq m g, hgM] at hrem
  rw [radialLogProfile_integral_sq m g, hgM]
  dsimp only [a] at hsmall ⊢
  linarith

/-- The radial Hardy constant is sharp also when tests are only required to be `C¹`. -/
theorem exists_radialHardy_weighted_lt {m : ℕ} {c : ℝ} (hc : ((m + 1 : ℝ) / 2) ^ 2 < c) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      (∃ ε > 0, EqOn f 0 (Iio ε)) ∧
      (∫ r in Ioi (0 : ℝ), r ^ (m + 2) * deriv f r ^ 2) <
        c * ∫ r in Ioi (0 : ℝ), r ^ m * f r ^ 2 := by
  obtain ⟨f, hf, hfc, haway, hlt⟩ := exists_smooth_radialHardy_weighted_lt hc
  exact ⟨f, hf.of_le (by simp), hfc, haway, hlt⟩

/-- The largest valid constant in dimension n ≥ 3 is the squared radial Hardy constant. -/
theorem isGreatest_radialHardy_constant {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest {c : ℝ | ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      c * (∫ r in Ioi (0 : ℝ), r ^ (n - 3) * f r ^ 2) ≤
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * deriv f r ^ 2} ((((n : ℝ) - 2) / 2) ^ 2) := by
  refine ⟨fun _ hf hfc ↦ radialHardy hf hfc hn, ?_⟩
  intro c hc
  apply le_of_not_gt
  intro hgt
  have hp : n - 3 + 2 = n - 1 := by omega
  have hq : ((n - 3 : ℕ) : ℝ) + 1 = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  obtain ⟨f, hf, hfc, _, hlt⟩ := exists_radialHardy_weighted_lt (m := n - 3)
    (by simpa only [hq] using hgt)
  exact (not_lt_of_ge (hc f hf hfc)) (by simpa only [hp] using hlt)

end TauCeti
