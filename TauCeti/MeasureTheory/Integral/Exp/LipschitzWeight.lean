/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic

/-!
# Off-diagonal decay from exponentially weighted integral inequalities

Let `a` and `b` be real functions on a finite-dimensional real normed space, with `a` integrable and
nonnegative almost everywhere, and let `0 ≤ c`. If `∫ exp (c φ) a ≤ ∫ exp (c φ) b` for every bounded
smooth `1`-Lipschitz function `φ`, and `b` vanishes almost everywhere off a set `t`, then `a` decays
exponentially away from `t`: on a set `s` at distance at least `d` from `t`,
`∫_s a ≤ exp (-(c d)) ∫ b`. The sets `s` and `t` need not be measurable.

This is the last step of Davies' method for off-diagonal estimates. There, `a` is the energy density
of a solution of an elliptic or parabolic equation, `b` is that of the data, and the weighted
inequality comes from testing the equation against `exp (c φ)` times the solution. The weight `φ` is
a smooth approximation of the truncated distance `min d (dist(·, t))`
(`Metric.exists_contDiff_lipschitzWith_sub_le_of_le_dist`).

## References

* E. B. Davies, *Uniformly elliptic operators with measurable coefficients*, J. Funct. Anal. 132
  (1995), 141–169.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Set E} {c d : ℝ}

/-- If `exp (c (d - ε)) x ≤ y + (exp (c ε) - 1) z` for every `ε > 0`, then `x ≤ exp (-(c d)) y`. -/
private theorem le_exp_neg_mul_of_forall_pos {x y z : ℝ}
    (H : ∀ ε > 0, Real.exp (c * (d - ε)) * x ≤ y + (Real.exp (c * ε) - 1) * z) :
    x ≤ Real.exp (-(c * d)) * y := by
  have hle := le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (((by fun_prop : Continuous fun ε : ℝ ↦ Real.exp (c * (d - ε)) * x).tendsto
      0).mono_left nhdsWithin_le_nhds)
    (((by fun_prop : Continuous fun ε : ℝ ↦ y + (Real.exp (c * ε) - 1) * z).tendsto
      0).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall H)
  simp only [sub_zero, mul_zero, Real.exp_zero, sub_self, zero_mul, add_zero] at hle
  rwa [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {a b : E → ℝ}

/-- **Off-diagonal decay from exponential weights.** Let `a` be integrable and nonnegative almost
everywhere, let `b` be zero almost everywhere off `t`, let `0 ≤ c`, and suppose that
`∫ exp (c φ) a ≤ ∫ exp (c φ) b` for every bounded smooth `1`-Lipschitz function `φ`. If the points
of `s` have distance at least `d` from those of `t`, then `∫_s a ≤ exp (-(c d)) ∫ b`. -/
theorem MeasureTheory.setIntegral_le_exp_neg_mul_integral_of_forall_integral_exp_mul_le
    (ha : Integrable a μ) (ha0 : 0 ≤ᵐ[μ] a) (hbt : ∀ᵐ x ∂μ, x ∉ t → b x = 0)
    (hc : 0 ≤ c) (hst : ∀ x ∈ s, ∀ y ∈ t, d ≤ dist x y)
    (h : ∀ (φ : E → ℝ) (M : ℝ), ContDiff ℝ ∞ φ → LipschitzWith 1 φ → (∀ x, |φ x| ≤ M) →
      ∫ x, Real.exp (c * φ x) * a x ∂μ ≤ ∫ x, Real.exp (c * φ x) * b x ∂μ) :
    ∫ x in s, a x ∂μ ≤ Real.exp (-(c * d)) * ∫ x, b x ∂μ := by
  have hsa : ∫ x in s, a x ∂μ ≤ ∫ x, a x ∂μ := setIntegral_le_integral ha ha0
  by_cases hb : ∫ x, b x ∂μ = 0
  · have h0 := h (fun _ ↦ 0) 0 contDiff_const (LipschitzWith.const' 0) (by simp)
    simp only [mul_zero, Real.exp_zero, one_mul, hb] at h0 ⊢
    exact hsa.trans h0
  have hbi : Integrable b μ := not_imp_comm.1 integral_undef hb
  refine le_exp_neg_mul_of_forall_pos (z := ∫ x, |b x| ∂μ) fun ε hε ↦ ?_
  obtain ⟨φ, hφ, hφL, hφI, hφs, hφt⟩ := exists_contDiff_lipschitzWith_sub_le_of_le_dist hst hε
  have hw : AEStronglyMeasurable (fun x ↦ Real.exp (c * φ x)) μ :=
    (Real.continuous_exp.comp (hφ.continuous.const_mul c)).aestronglyMeasurable
  have hwb : ∀ᵐ x ∂μ, ‖Real.exp (c * φ x)‖ ≤ Real.exp (c * max d 0) := .of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    gcongr
    exact (hφI x).2
  have hs : ∀ᵐ x ∂μ.restrict s, d - ε ≤ φ x :=
    (ae_restrict_iff (measurableSet_le measurable_const hφ.continuous.measurable)).2
      (.of_forall hφs)
  calc Real.exp (c * (d - ε)) * ∫ x in s, a x ∂μ
      = ∫ x in s, Real.exp (c * (d - ε)) * a x ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ x in s, Real.exp (c * φ x) * a x ∂μ := by
        refine setIntegral_mono_ae_restrict (ha.const_mul _).integrableOn
          (ha.bdd_mul hw hwb).integrableOn ?_
        filter_upwards [hs, ae_restrict_of_ae ha0] with x hx hax
        exact mul_le_mul_of_nonneg_right (by gcongr) hax
    _ ≤ ∫ x, Real.exp (c * φ x) * a x ∂μ := setIntegral_le_integral (ha.bdd_mul hw hwb)
        (ha0.mono fun x hx ↦ mul_nonneg (Real.exp_nonneg _) hx)
    _ ≤ ∫ x, Real.exp (c * φ x) * b x ∂μ :=
        h φ (max d 0) hφ hφL fun x ↦ (abs_of_nonneg (hφI x).1).trans_le (hφI x).2
    _ ≤ ∫ x, (b x + (Real.exp (c * ε) - 1) * |b x|) ∂μ := by
        refine integral_mono_ae (hbi.bdd_mul hw hwb) (hbi.add (hbi.abs.const_mul _)) ?_
        filter_upwards [hbt] with x hx
        by_cases hxt : x ∈ t
        · have h1 := Real.one_le_exp (mul_nonneg hc (hφI x).1)
          have h2 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hφt x hxt) hc)
          linarith [mul_le_mul_of_nonneg_left (le_abs_self (b x)) (sub_nonneg.2 h1),
            mul_le_mul_of_nonneg_right (sub_le_sub_right h2 1) (abs_nonneg (b x))]
        · simp [hx hxt]
    _ = ∫ x, b x ∂μ + (Real.exp (c * ε) - 1) * ∫ x, |b x| ∂μ := by
        rw [integral_add hbi (hbi.abs.const_mul _), integral_const_mul]
