/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.UpperLogContinuity
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.NormRpow.TwoCenters

/-!
# Carlson's integral of the first kind on the cuts

Carlson's integral `R_F(1 - a, 1 - b, 1)` is a holomorphic function of `a` and `b` as long as
`1 - a` and `1 - b` lie in the slit plane. This file treats its values on the cuts, where `a` or `b`
is a real number `≥ 1`. The integral that defines `R_F` still converges there, unless `a = b`, and
its value is the limit from one side: when `a` and `b` are rotated by the same small negative angle,
`1 - a` and `1 - b` approach the cut from the upper half-plane, where the principal powers are
continuous up to the cut.

The proof is by dominated convergence. The rotation does not decrease the distance of `a = r ≥ 1`
to the points `1 + t` of the path of integration, so `|1 + t - r|^(-1/2)` bounds the rotated
factor.

## Main results

* `Complex.tendsto_carlsonRF_one_sub_mul_exp`: as `ε → 0+`,
  `R_F(1 - a e^(-iε), 1 - b e^(-iε), 1) → R_F(1 - a, 1 - b, 1)`, unless `a = b` is real and `≥ 1`.
* `Complex.tendsto_ofReal_sub_mul_exp_cpow`: the same one-sided limit for the principal powers of
  `c - a`, for real `c ≥ 0`.
* `Complex.eventually_one_sub_mul_exp_mem_slitPlane`: `1 - a e^(-iε)` lies in the slit plane for
  all small `ε > 0`.

## References

* B. C. Carlson, *Special Functions of Applied Mathematics*, Academic Press, 1977, Chapter 9.
* NIST *Digital Library of Mathematical Functions*, §19.16(i), <https://dlmf.nist.gov/19.16.i>.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-! ### Rotation by a small negative angle -/

private theorem tendsto_ofReal_sub_mul_exp (c a : ℂ) :
    Tendsto (fun ε : ℝ ↦ c - a * exp (-(ε * I))) (𝓝[>] 0) (𝓝 (c - a)) := by
  have h : Continuous fun ε : ℝ ↦ c - a * exp (-(ε * I)) := by fun_prop
  simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem im_sub_ofReal_mul_exp (c r ε : ℝ) :
    ((c : ℂ) - r * exp (-(ε * I))).im = r * Real.sin ε := by
  rw [← neg_mul, ← ofReal_neg, sub_im, ofReal_im, im_ofReal_mul,
    exp_ofReal_mul_I_im, Real.sin_neg]
  ring

/-- For every complex `a`, the number `1 - a e^(-iε)` lies in the slit plane for all small
`ε > 0`. -/
theorem eventually_one_sub_mul_exp_mem_slitPlane (a : ℂ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 1 - a * exp (-(ε * I)) ∈ slitPlane := by
  by_cases h : 1 - a ∈ slitPlane
  · exact (tendsto_ofReal_sub_mul_exp 1 a).eventually (isOpen_slitPlane.mem_nhds h)
  -- a number `1 - a` outside the slit plane has `a` real and `a ≥ 1`
  lift a to ℝ using by simpa using im_eq_zero_of_notMem_slitPlane h
  rw [← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane, sub_pos, not_lt] at h
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
  have him := im_sub_ofReal_mul_exp 1 a ε
  rw [ofReal_one] at him
  exact Or.inr (him ▸ (mul_pos (one_pos.trans_le h) (Real.sin_pos_of_mem_Ioo hε)).ne')

/-- **One-sided limits of principal powers.** For real `c ≥ 0` and complex `a`, the principal power
`(c - a e^(-iε)) ^ w` tends to `(c - a) ^ w` as `ε → 0+`, also when `c - a` lies on the cut. For
`c = a`, where the limit is `0`, assume `0 < w.re`. -/
theorem tendsto_ofReal_sub_mul_exp_cpow {c : ℝ} (hc : 0 ≤ c) {a w : ℂ}
    (h : (c : ℂ) ≠ a ∨ 0 < w.re) :
    Tendsto (fun ε : ℝ ↦ ((c : ℂ) - a * exp (-(ε * I))) ^ w) (𝓝[>] 0) (𝓝 (((c : ℂ) - a) ^ w)) := by
  have hlim := tendsto_ofReal_sub_mul_exp c a
  by_cases hs : (c : ℂ) - a ∈ slitPlane
  · exact hlim.cpow tendsto_const_nhds hs
  by_cases hca : (c : ℂ) = a
  · exact (continuousAt_cpow_const_of_re_pos (Or.inl (by simp [hca]))
      (h.resolve_left (not_not.2 hca))).tendsto.comp hlim
  lift a to ℝ using by simpa using im_eq_zero_of_notMem_slitPlane hs
  rw [← ofReal_sub, ofReal_mem_slitPlane, sub_pos, not_lt] at hs
  have hne := sub_ne_zero.2 hca
  have hlog := (hlim.clog_of_im_nonneg (by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    rw [im_sub_ofReal_mul_exp]
    exact mul_nonneg (hc.trans hs) (Real.sin_pos_of_mem_Ioo hε).le) hne).mul_const w
  rw [cpow_def_of_ne_zero hne]
  refine (continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
  filter_upwards [hlim.eventually_ne hne] with ε hε using (cpow_def_of_ne_zero hε w).symm

/-! ### The dominating function -/

/-- The product of the three elementary bounds of the factors of the integrand is at most a multiple
of a sum of two integrable functions, if `r ≠ s` or `r = 0`. -/
private theorem exists_abs_sub_rpow_mul_le {r s : ℝ} (hrs : r ≠ s ∨ r = 0) :
    ∃ C, ∀ p : ℝ, 0 < p →
      |p - r| ^ (-(1 / 2) : ℝ) * |p - s| ^ (-(1 / 2) : ℝ) * p ^ (-(1 / 2) : ℝ) ≤
        C * (p ^ (-1 : ℝ) * |p - r| ^ (-(1 / 2) : ℝ) +
          p ^ (-1 : ℝ) * |p - s| ^ (-(1 / 2) : ℝ)) := by
  have hp1 {p : ℝ} (hp : 0 < p) : p ^ (-(1 / 2) : ℝ) * p ^ (-(1 / 2) : ℝ) = p ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hp]
    norm_num
  by_cases h : r = s
  · obtain rfl := hrs.resolve_left (not_not.2 h)
    subst h
    refine ⟨1, fun p hp ↦ ?_⟩
    rw [sub_zero, abs_of_pos hp, hp1 hp, one_mul]
    exact le_add_of_nonneg_left (by positivity)
  · obtain ⟨C, hC⟩ := TauCeti.exists_norm_sub_rpow_neg_mul_norm_sub_rpow_neg_le h
      (one_half_pos (α := ℝ)).le
    refine ⟨C, fun p hp ↦ ?_⟩
    have := mul_le_mul_of_nonneg_right (hC p hp.ne') (Real.rpow_nonneg hp.le (-(1 / 2)))
    simp only [Real.norm_eq_abs, abs_of_pos hp] at this
    refine this.trans_eq ?_
    rw [← hp1 hp]
    ring

/-- The factor of the integrand of `R_F(1 - a e^(-iε), ·, ·)` that contains `a` is bounded,
uniformly for small `ε > 0`, by a multiple of `|1 + t - r|^(-1/2)`. Here `r = a` if `1 - a` is on
the cut, and `r = 0` otherwise. -/
private theorem exists_norm_cpow_le_abs_sub_rpow (a : ℂ) :
    ∃ C r : ℝ, 0 ≤ C ∧ (1 - a ∈ slitPlane ∧ r = 0 ∨ 1 - a ∉ slitPlane ∧ a = r ∧ 1 ≤ r) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0 < t → 1 + t ≠ r →
        ‖((t : ℂ) + (1 - a * exp (-(ε * I)))) ^ (-(1 / 2) : ℂ)‖ ≤
          C * |1 + t - r| ^ (-(1 / 2) : ℝ) := by
  have hexp : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
  by_cases h : 1 - a ∈ slitPlane
  · obtain ⟨U, hU, -, C, hC, hle⟩ :=
      TauCeti.exists_mem_nhds_norm_ofReal_add_cpow_le_mul_one_add_rpow h ((-(1 / 2) : ℝ) : ℂ)
    refine ⟨C, 0, hC.le, Or.inl ⟨h, rfl⟩, ?_⟩
    filter_upwards [(tendsto_ofReal_sub_mul_exp 1 a).eventually hU] with ε hε t ht _
    have := hle _ hε t ht.le
    rw [ofReal_re] at this
    rwa [sub_zero, abs_of_pos (by linarith), hexp]
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, a = r :=
      ⟨a.re, Complex.ext rfl (by simpa using im_eq_zero_of_notMem_slitPlane h)⟩
    have hr : 1 ≤ r := by
      rwa [← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane, sub_pos, not_lt] at h
    refine ⟨1, r, zero_le_one, Or.inr ⟨h, rfl, hr⟩, .of_forall fun ε t ht hne ↦ ?_⟩
    rw [one_mul, hexp, norm_cpow_real]
    refine Real.rpow_le_rpow_of_nonpos (abs_pos.2 (sub_ne_zero.2 hne)) ?_ (by norm_num)
    have h1 : ‖((1 + t : ℝ) : ℂ)‖ = 1 + t := by
      rw [norm_real, Real.norm_of_nonneg (by linarith)]
    have h2 : ‖(r : ℂ) * exp (-(ε * I))‖ = r := by
      rw [norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith)]
    have h3 := abs_norm_sub_norm_le ((1 + t : ℝ) : ℂ) (r * exp (-(ε * I)))
    rw [h1, h2] at h3
    refine h3.trans_eq (congrArg _ ?_)
    push_cast
    ring

/-! ### The limit of Carlson's integral -/

/-- The integrand of `R_F(1 - a e^(-iε), 1 - b e^(-iε), 1)` has an integrable bound, uniformly for
small `ε > 0`. -/
private theorem exists_integrableOn_bound_carlsonRF {a b : ℂ} (h : a ≠ b ∨ 1 - a ∈ slitPlane) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ t : ℝ, 0 < t →
      ‖((t : ℂ) + (1 - a * exp (-(ε * I)))) ^ (-(1 / 2) : ℂ) *
        ((t : ℂ) + (1 - b * exp (-(ε * I)))) ^ (-(1 / 2) : ℂ) *
          ((t : ℂ) + 1) ^ (-(1 / 2) : ℂ)‖ ≤ B t := by
  obtain ⟨C, r, hC, hr, hCr⟩ := exists_norm_cpow_le_abs_sub_rpow a
  obtain ⟨D, s, hD, hs, hDs⟩ := exists_norm_cpow_le_abs_sub_rpow b
  -- the product of the three elementary bounds has an integrable bound
  have hrs : r ≠ s ∨ r = 0 := by
    rcases hr with hr | ⟨ha, rfl, -⟩
    · exact .inr hr.2
    rcases hs with hs | ⟨-, rfl, -⟩
    · exact or_iff_not_imp_left.2 fun h ↦ (not_not.1 h).trans hs.2
    · exact .inl (by rintro rfl; exact absurd h (by simp [ha]))
  obtain ⟨E, hB⟩ := exists_abs_sub_rpow_mul_le hrs
  have hint (r : ℝ) :
      IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-1 : ℝ) * |1 + t - r| ^ (-(1 / 2) : ℝ)) (Ioi 0) := by
    simpa only [add_comm (1 : ℝ)] using (TauCeti.integrableOn_Ioi_comp_add_right_iff
      (f := fun t : ℝ ↦ t ^ (-1 : ℝ) * |t - r| ^ (-(1 / 2) : ℝ))).2
        (TauCeti.integrableOn_rpow_mul_abs_sub_rpow_Ioi (by norm_num) (by norm_num) (by norm_num) r)
  refine ⟨fun t ↦ C * D * (E * ((1 + t) ^ (-1 : ℝ) * |1 + t - r| ^ (-(1 / 2) : ℝ) +
    (1 + t) ^ (-1 : ℝ) * |1 + t - s| ^ (-(1 / 2) : ℝ))),
      (((hint r).add (hint s)).const_mul E).const_mul (C * D), ?_⟩
  filter_upwards [hCr, hDs] with ε hr' hs'
  filter_upwards [Measure.ae_ne volume (r - 1), Measure.ae_ne volume (s - 1)] with t htr hts ht
  have h1 := hr' t ht fun h ↦ htr (by linarith)
  have h2 := hs' t ht fun h ↦ hts (by linarith)
  have h3 : ‖((t : ℂ) + 1) ^ (-(1 / 2) : ℂ)‖ = (1 + t) ^ (-(1 / 2) : ℝ) := by
    have hcast : (t : ℂ) + 1 = ((1 + t : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_cpow_eq_rpow_re_of_pos (by linarith)]
    norm_num
  rw [norm_mul, norm_mul, h3]
  calc _ ≤ C * |1 + t - r| ^ (-(1 / 2) : ℝ) * (D * |1 + t - s| ^ (-(1 / 2) : ℝ)) *
        (1 + t) ^ (-(1 / 2) : ℝ) := by gcongr
    _ = C * D * (|1 + t - r| ^ (-(1 / 2) : ℝ) * |1 + t - s| ^ (-(1 / 2) : ℝ) *
        (1 + t) ^ (-(1 / 2) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB (1 + t) (by linarith)) (mul_nonneg hC hD)

/-- **Carlson's integral of the first kind on the cuts.** For complex `a` and `b`,
`R_F(1 - a e^(-iε), 1 - b e^(-iε), 1) → R_F(1 - a, 1 - b, 1)` as `ε → 0+`. This includes the case
that `a` or `b` is real and `≥ 1`, so that `1 - a` or `1 - b` lies on the cut `(-∞, 0]`. Only the
case `a = b ∈ [1, ∞)`, in which the integral for `R_F(1 - a, 1 - b, 1)` diverges, is excluded. -/
theorem tendsto_carlsonRF_one_sub_mul_exp {a b : ℂ} (h : a ≠ b ∨ 1 - a ∈ slitPlane) :
    Tendsto (fun ε : ℝ ↦ carlsonRF (1 - a * exp (-(ε * I))) (1 - b * exp (-(ε * I))) 1) (𝓝[>] 0)
      (𝓝 (carlsonRF (1 - a) (1 - b) 1)) := by
  obtain ⟨B, hB, hle⟩ := exists_integrableOn_bound_carlsonRF h
  have hfac {c : ℂ} {t : ℝ} (ht : 0 < t) (hc : t ≠ (c - 1).re) :
      Tendsto (fun ε : ℝ ↦ ((t : ℂ) + (1 - c * exp (-(ε * I)))) ^ (-(1 / 2) : ℂ)) (𝓝[>] 0)
        (𝓝 (((t : ℂ) + (1 - c)) ^ (-(1 / 2) : ℂ))) := by
    have hne : ((t + 1 : ℝ) : ℂ) ≠ c := by
      rintro rfl
      simp at hc
    simpa [add_sub_assoc] using
      tendsto_ofReal_sub_mul_exp_cpow (w := -(1 / 2)) (by linarith : 0 ≤ t + 1) (Or.inl hne)
  simp only [carlsonRF_def]
  refine (tendsto_integral_filter_of_dominated_convergence B
    (.of_forall fun ε ↦ (by fun_prop : Measurable _).aestronglyMeasurable) ?_ hB ?_).const_mul _
  · filter_upwards [hle] with ε hε
    exact (ae_restrict_iff' measurableSet_Ioi).2 hε
  · refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    filter_upwards [Measure.ae_ne volume (a - 1).re, Measure.ae_ne volume (b - 1).re]
      with t hta htb ht
    exact ((hfac ht hta).mul (hfac ht htb)).mul_const _

end Complex
