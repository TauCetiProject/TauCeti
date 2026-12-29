/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LargeArgument
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Recurrences
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.StieltjesTypeIntegrals

/-!
# Bounds for the remainder of the large-argument expansion of `Γ(a, z)`

With `u_k = (a − 1)(a − 2)⋯(a − k)`, the expansion `z^{1−a} e^z Γ(a, z) ∼ ∑ u_k z^{−k}` as `z → ∞`
(DLMF 8.11.2) diverges unless it terminates, so its use depends on a bound for the remainder after
`n` terms. For real `a` and `n ≥ a − 1` this file bounds the remainder by a multiple of the first
neglected term `|u_n| / |z|ⁿ`. The multiple is

* `1` for `Re z ≥ 0`;
* `|z| / |Im z| = csc |ph z|` for `z` off the real axis;
* `1 + χ(n + 1 − a)` on the whole slit plane including both banks of the cut, with
  `χ(ν) = √π Γ(ν/2 + 1) / Γ(ν/2 + ½)` (DLMF 9.7.3). It is stated for the continuation
  `Complex.upperIncompleteGammaLog` in the logarithmic coordinate `w` of `z = e^w`, for
  `|Im w| ≤ π`.

The remainder is exactly `u_n z^{−n}` times the normalized function `z^{1−b} e^z Γ(b, z)` at
`b = a − n ≤ 1`, so each bound is a bound for the normalized function. The first two come from
`z^{1−b} e^z Γ(b, z) = Γ(1 − b)⁻¹ ∫₀^∞ t^{−b} e^{−t} z/(z + t) dt` for `b < 1`. The third comes from
the integral of `t^{b−2} e^{−t}` along the vertical ray from `z`, on which `|e^{−t}|` is constant,
after one integration by parts.

For `a = 0` these are the bounds of DLMF §6.12(i) for the exponential integrals `E₁` and `Ei`, and
for `a = ½` at `z²` those of DLMF §7.12(i) for `erfc z`. The bound with the sign of the remainder
for `z > 0` is `Complex.exp_mul_rpow_mul_upperIncompleteGamma_ofReal_re_sub_sum_mem_uIcc`.

## Main results

* `Complex.norm_cpow_mul_exp_mul_upperIncompleteGamma_le_one`,
  `Complex.norm_cpow_mul_exp_mul_upperIncompleteGamma_le_norm_div_abs_im`,
  `Complex.norm_exp_mul_upperIncompleteGammaLog_le_one_add`: the three bounds for the normalized
  function, for real `a ≤ 1`;
* `Complex.norm_cpow_mul_exp_mul_upperIncompleteGamma_sub_sum_le`,
  `Complex.norm_cpow_mul_exp_mul_upperIncompleteGamma_sub_sum_le_norm_div_abs_im_mul`,
  `Complex.norm_exp_mul_upperIncompleteGammaLog_sub_sum_le`: the corresponding bounds for the
  remainder after `n` terms, for real `a` and `n ≥ a − 1`.

## References

* NIST *Digital Library of Mathematical Functions*, §8.11(i), <https://dlmf.nist.gov/8.11.i>, and
  §6.12(i), <https://dlmf.nist.gov/6.12.i>, for the statements at `a = 0`.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 4, §§2.1–2.4,
  pp. 109–111 (the expansion of `Γ(a, z)` for complex `z`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Real Topology

namespace Complex

variable {a : ℝ} {z : ℂ}

/-! ### Bounds for the normalized function -/

/-- For `a < 1`, a bound for `z / (z + t)` on the positive axis bounds `z^{1−a} e^z Γ(a, z)`. -/
private theorem norm_cpow_mul_exp_mul_upperIncompleteGamma_le_of_forall (ha : a < 1)
    (hz : z ∈ slitPlane) {C : ℝ} (hC : ∀ t : ℝ, 0 < t → ‖z / (z + t)‖ ≤ C) :
    ‖z ^ (1 - a : ℂ) * cexp z * upperIncompleteGamma a z‖ ≤ C := by
  have hz0 := slitPlane_ne_zero hz
  have hΓ : 0 < Real.Gamma (1 - a) := Real.Gamma_pos_of_pos (by linarith)
  have hint : IntegrableOn (fun t : ℝ => C * (Real.exp (-t) * t ^ (1 - a - 1))) (Ioi 0) :=
    (Real.GammaIntegral_convergent (by linarith)).const_mul C
  have heq : z ^ (1 - a : ℂ) * cexp z * upperIncompleteGamma a z =
      (Gamma (1 - a))⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a : ℂ) * cexp (-t) * (z / (z + t)) := by
    have hpow : z ^ (1 - a : ℂ) * z ^ (a : ℂ) = z := by
      rw [← cpow_add _ _ hz0, sub_add_cancel, cpow_one]
    have he : cexp z * cexp (-z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [upperIncompleteGamma_eq_cpow_mul_exp_neg_div_Gamma_mul_integral (by simpa using ha) hz]
    simp_rw [mul_div_left_comm _ z, integral_const_mul]
    linear_combination (z ^ (1 - a : ℂ) * z ^ (a : ℂ) * (Gamma (1 - a))⁻¹ *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a : ℂ) * cexp (-t) / (z + t)) * he +
      ((Gamma (1 - a))⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a : ℂ) * cexp (-t) / (z + t)) * hpow
  have hle := norm_integral_le_of_norm_le
    (f := fun t : ℝ => (t : ℂ) ^ (-a : ℂ) * cexp (-t) * (z / (z + t))) hint
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => by
      rw [norm_mul, norm_mul, ← ofReal_neg, ← ofReal_neg, norm_cpow_eq_rpow_re_of_pos ht,
        norm_exp, ofReal_re, ofReal_re, sub_sub_cancel_left, mul_comm C, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (hC t ht) (by positivity))
  rw [integral_const_mul, ← Real.Gamma_eq_integral (by linarith)] at hle
  rw [heq, norm_mul, norm_inv, ← ofReal_one, ← ofReal_sub, Gamma_ofReal, norm_real,
    Real.norm_of_nonneg hΓ.le, inv_mul_le_iff₀ hΓ, mul_comm _ C]
  exact hle

/-- `z^{1−a} e^z Γ(a, z) = 1` at `a = 1`. -/
private theorem cpow_mul_exp_mul_upperIncompleteGamma_one (z : ℂ) :
    z ^ (1 - (1 : ℝ) : ℂ) * cexp z * upperIncompleteGamma (1 : ℝ) z = 1 := by
  rw [ofReal_one, upperIncompleteGamma_one_left, sub_self, cpow_zero, one_mul, ← exp_add,
    add_neg_cancel, exp_zero]

/-- For real `a ≤ 1`, `|z^{1−a} e^z Γ(a, z)| ≤ 1` in the closed right half-plane without `0`. -/
theorem norm_cpow_mul_exp_mul_upperIncompleteGamma_le_one (ha : a ≤ 1) (hz : z ≠ 0)
    (hre : 0 ≤ z.re) : ‖z ^ (1 - a : ℂ) * cexp z * upperIncompleteGamma a z‖ ≤ 1 := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [cpow_mul_exp_mul_upperIncompleteGamma_one, norm_one]
  refine norm_cpow_mul_exp_mul_upperIncompleteGamma_le_of_forall ha
    (TauCeti.mem_slitPlane_of_re_nonneg_of_ne_zero hre hz) fun t ht => ?_
  rw [norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  nlinarith [mul_nonneg hre ht.le]

/-- For real `a ≤ 1` and `z` off the real axis, `|z^{1−a} e^z Γ(a, z)| ≤ |z| / |Im z|`. The bound is
`csc |ph z|`. -/
theorem norm_cpow_mul_exp_mul_upperIncompleteGamma_le_norm_div_abs_im (ha : a ≤ 1)
    (hz : z.im ≠ 0) :
    ‖z ^ (1 - a : ℂ) * cexp z * upperIncompleteGamma a z‖ ≤ ‖z‖ / |z.im| := by
  have him : 0 < |z.im| := abs_pos.2 hz
  rcases ha.eq_or_lt with rfl | ha
  · rw [cpow_mul_exp_mul_upperIncompleteGamma_one, norm_one, one_le_div him]
    exact abs_im_le_norm z
  refine norm_cpow_mul_exp_mul_upperIncompleteGamma_le_of_forall ha (Or.inr hz) fun t _ => ?_
  rw [norm_div]
  gcongr
  simpa using abs_im_le_norm (z + t)

/-- `‖Γ(a, z)‖` in terms of the normalized function. -/
private theorem norm_upperIncompleteGamma_eq (a : ℝ) (hz : z ≠ 0) :
    ‖upperIncompleteGamma a z‖ = Real.exp (-z.re) * ‖z‖ ^ (a - 1) *
      ‖z ^ (1 - a : ℂ) * cexp z * upperIncompleteGamma a z‖ := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h₁ : ‖z‖ ^ (a - 1) * ‖z‖ ^ (1 - a) = 1 := by
    rw [← Real.rpow_add hz', sub_add_sub_cancel, sub_self, Real.rpow_zero]
  have h₂ : Real.exp (-z.re) * Real.exp z.re = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [norm_mul, norm_mul, norm_exp, ← ofReal_one, ← ofReal_sub, norm_cpow_real]
  linear_combination (-‖upperIncompleteGamma a z‖) * h₁ -
    ‖upperIncompleteGamma a z‖ * ‖z‖ ^ (a - 1) * ‖z‖ ^ (1 - a) * h₂

/-! The bound up to the cut integrates `t^{c−1} e^{−t}` over the vertical ray `z + i σ t`, `t ≥ 0`,
where `σ = ±1` is chosen with `σ Im z ≥ 0`, so that the ray leads away from the real axis. -/

/-- The vertical ray stays in the slit plane. -/
private theorem add_mul_mul_I_mem_slitPlane (hz : z ∈ slitPlane) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hσz : 0 ≤ σ * z.im) {t : ℝ} (ht : 0 ≤ t) : z + t * (σ * I) ∈ slitPlane := by
  refine hz.imp (fun h => by simpa using h) fun h h0 => ?_
  have h1 : z.im + t * σ = 0 := by simpa using h0
  have h2 : σ * z.im + t = 0 := by linear_combination σ * h1 - t * hσ
  have h3 : σ * z.im = 0 := by linarith
  exact h ((mul_eq_zero.1 h3).resolve_left fun h => by simp [h] at hσ)

/-- Along the vertical ray, `|z + i σ t|² ≥ t² + |z|²`. -/
private theorem sq_add_sq_norm_le {σ : ℝ} (hσ : σ ^ 2 = 1) (hσz : 0 ≤ σ * z.im) {t : ℝ}
    (ht : 0 ≤ t) : t ^ 2 + ‖z‖ ^ 2 ≤ ‖z + t * (σ * I)‖ ^ 2 := by
  have hre : (z + t * (σ * I)).re = z.re := by simp
  have him : (z + t * (σ * I)).im = z.im + t * σ := by simp
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply, hre, him]
  nlinarith [mul_nonneg ht hσz]

/-- For `c < 0`, `Γ(c, ·)` tends to `0` along the vertical ray. -/
private theorem tendsto_upperIncompleteGamma_add_mul_mul_I {c : ℝ} (hc : c < 0) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (hσz : 0 ≤ σ * z.im) :
    Tendsto (fun t : ℝ => upperIncompleteGamma c (z + t * (σ * I))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun t : ℝ => Real.exp (-z.re) / t) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : 0 < t := by linarith
  have hre : (z + t * (σ * I)).re = z.re := by simp
  have him : t ≤ |(z + t * (σ * I)).im| := by
    refine (le_abs_self t).trans (sq_le_sq.1 ?_)
    rw [show (z + t * (σ * I)).im = z.im + t * σ by simp]
    nlinarith [mul_nonneg ht0.le hσz, sq_nonneg z.im]
  set ζ : ℂ := z + t * (σ * I)
  have him0 : 0 < |ζ.im| := ht0.trans_le him
  have hζ : 0 < ‖ζ‖ := him0.trans_le (abs_im_le_norm _)
  rw [norm_upperIncompleteGamma_eq c (norm_pos_iff.1 hζ), hre, div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  calc ‖ζ‖ ^ (c - 1) * ‖ζ ^ (1 - c : ℂ) * cexp ζ * upperIncompleteGamma c ζ‖
      ≤ ‖ζ‖ ^ (c - 1) * (‖ζ‖ / |ζ.im|) := by
        gcongr
        exact norm_cpow_mul_exp_mul_upperIncompleteGamma_le_norm_div_abs_im (by linarith)
          (abs_pos.1 him0)
    _ = ‖ζ‖ ^ c * |ζ.im|⁻¹ := by
        rw [Real.rpow_sub_one hζ.ne']
        field_simp
    _ ≤ 1 * t⁻¹ := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos (ht.trans (him.trans (abs_im_le_norm _))) hc.le
    _ = t⁻¹ := one_mul _

/-- For `c < 0`, the integral of `|t^{c−1} e^{−t}|` along the vertical ray from `z` bounds
`Γ(c, z)`. -/
private theorem norm_upperIncompleteGamma_le_beta {c : ℝ} (hc : c < 0) (hz : z ∈ slitPlane) :
    ‖upperIncompleteGamma c z‖ ≤
      Real.exp (-z.re) * (‖z‖ ^ c * (ProbabilityTheory.beta (1 / 2) (-c / 2) / 2)) := by
  have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (slitPlane_ne_zero hz)
  obtain ⟨σ, hσ, hσz⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 ≤ σ * z.im := by
    rcases le_total 0 z.im with h | h
    · exact ⟨1, one_pow 2, by simpa using h⟩
    · exact ⟨-1, by norm_num, by simpa using h⟩
  have hσ' : ‖(σ * I : ℂ)‖ = 1 := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, ← sq_eq_sq₀ (abs_nonneg _)
      zero_le_one, sq_abs, hσ, one_pow]
  set ζ : ℝ → ℂ := fun t => z + t * (σ * I)
  set f : ℝ → ℂ := fun t => -(ζ t ^ (c - 1 : ℂ) * cexp (-ζ t)) * (σ * I)
  have hmem (t : ℝ) (ht : 0 ≤ t) : ζ t ∈ slitPlane := add_mul_mul_I_mem_slitPlane hz hσ hσz ht
  have hderiv (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun t => upperIncompleteGamma c (ζ t)) (f t) t := by
    have h : HasDerivAt ζ (σ * I) t := by
      simpa only [ofReal_one, one_mul] using
        ((hasDerivAt_id' t).ofReal_comp.mul_const (σ * I : ℂ)).const_add z
    exact (hasDerivAt_upperIncompleteGamma (hmem t ht) c).comp t h
  -- the majorant is a Cauchy-type kernel
  have hs : 1 / 2 < (1 - c) / 2 := by linarith
  have hgint := (TauCeti.integrable_sq_add_sq_rpow hz0 hs).const_mul (Real.exp (-z.re))
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ‖f t‖ ≤ Real.exp (-z.re) * (t ^ 2 + ‖z‖ ^ 2) ^ (-((1 - c) / 2)) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => ?_
    have hpow : ‖ζ t‖ ^ (c - 1) = (‖ζ t‖ ^ 2) ^ (-((1 - c) / 2)) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg _)]
      congr 1
      push_cast
      ring
    rw [norm_mul, hσ', mul_one, norm_neg, norm_mul, norm_exp, neg_re, show (ζ t).re = z.re by
      simp [ζ], ← ofReal_one, ← ofReal_sub, norm_cpow_real, mul_comm, hpow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (sq_add_sq_norm_le hσ hσz ht.le) (by linarith)) (Real.exp_nonneg _)
  have hcont : ContinuousOn f (Ioi 0) :=
    ((ContinuousOn.cpow_const (by fun_prop) fun t ht => hmem t (le_of_lt ht)).mul
      (by fun_prop)).neg.mul continuousOn_const
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hgint.integrableOn.mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) hbound)
    (tendsto_upperIncompleteGamma_add_mul_mul_I hc hσ hσz)
  have hle := norm_integral_le_of_norm_le hgint.integrableOn hbound
  have habs := integral_comp_abs (f := fun t : ℝ => (t ^ 2 + ‖z‖ ^ 2) ^ (-((1 - c) / 2)))
  simp only [sq_abs, TauCeti.integral_sq_add_sq_rpow hz0 hs, abs_norm] at habs
  rw [show 1 - 2 * ((1 - c) / 2) = c by ring, show (1 - c) / 2 - 1 / 2 = -c / 2 by ring] at habs
  rw [hint, zero_sub, norm_neg, integral_const_mul] at hle
  rw [← mul_div_assoc, habs, mul_div_cancel_left₀ _ two_ne_zero]
  simpa [ζ] using hle

/-- `(1 − a) Β(½, (1 − a)/2) / 2 = √π Γ((1 − a)/2 + 1) / Γ((1 − a)/2 + ½)`. -/
private theorem mul_beta_half (ha : a < 1) :
    (1 - a) * (ProbabilityTheory.beta (1 / 2) ((1 - a) / 2) / 2) =
      √π * Real.Gamma ((1 - a) / 2 + 1) / Real.Gamma ((1 - a) / 2 + 1 / 2) := by
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq, add_comm (1 / 2 : ℝ),
    Real.Gamma_add_one (s := (1 - a) / 2) (by linarith)]
  ring

/-- For real `a < 1`, the bound that is uniform on the slit plane. -/
private theorem norm_cpow_mul_exp_mul_upperIncompleteGamma_le_one_add (ha : a < 1)
    (hz : z ∈ slitPlane) : ‖z ^ (1 - a : ℂ) * cexp z * upperIncompleteGamma a z‖ ≤
      1 + √π * Real.Gamma ((1 - a) / 2 + 1) / Real.Gamma ((1 - a) / 2 + 1 / 2) := by
  have hz0 := slitPlane_ne_zero hz
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz0
  -- one integration by parts
  have hrec : z ^ (1 - a : ℂ) * cexp z * upperIncompleteGamma a z =
      1 + (a - 1 : ℝ) * (z ^ (1 - a : ℂ) * cexp z * upperIncompleteGamma (a - 1 : ℝ) z) := by
    have h := upperIncompleteGamma_add_one hz (a - 1)
    rw [sub_add_cancel] at h
    have h₁ : z ^ (1 - a : ℂ) * z ^ (a - 1 : ℂ) = 1 := by
      rw [← cpow_add _ _ hz0, sub_add_sub_cancel, sub_self, cpow_zero]
    have h₂ : cexp z * cexp (-z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [h]
    push_cast
    linear_combination (cexp z * cexp (-z)) * h₁ + h₂
  have h₁ : ‖z‖ ^ (1 - a) * ‖z‖ ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hz', sub_add_sub_cancel, sub_self, Real.rpow_zero]
  have h₂ : Real.exp z.re * Real.exp (-z.re) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hrec, ← mul_beta_half ha]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_real, Real.norm_of_nonpos (by linarith), neg_sub]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) _
  rw [norm_mul, norm_mul, norm_exp, ← ofReal_one, ← ofReal_sub, norm_cpow_real]
  have hle := norm_upperIncompleteGamma_le_beta (sub_neg.2 ha) hz
  rw [neg_sub] at hle
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  linear_combination (ProbabilityTheory.beta (1 / 2) ((1 - a) / 2) / 2) *
    (Real.exp z.re * Real.exp (-z.re) * h₁ + h₂)

/-- For real `a ≤ 1`, `|e^{(1−a)w + e^w} Γ(a, e^w)| ≤ 1 + χ(1 − a)` for `|Im w| ≤ π`, with
`χ(ν) = √π Γ(ν/2 + 1) / Γ(ν/2 + ½)`. In terms of `z = e^w` this bounds `z^{1−a} e^z Γ(a, z)`
uniformly on the slit plane, including both banks of the cut. -/
theorem norm_exp_mul_upperIncompleteGammaLog_le_one_add (ha : a ≤ 1) {w : ℂ} (hw : |w.im| ≤ π) :
    ‖cexp ((1 - a) * w + cexp w) * upperIncompleteGammaLog a w‖ ≤
      1 + √π * Real.Gamma ((1 - a) / 2 + 1) / Real.Gamma ((1 - a) / 2 + 1 / 2) := by
  rcases ha.eq_or_lt with rfl | ha
  · have h := exp_mul_upperIncompleteGammaLog_natCast_add_one 0 w
    simp only [Nat.cast_zero, zero_mul, neg_zero, zero_add, range_one, sum_singleton, exp_zero,
      descPochhammer_zero, eval_one, mul_one] at h
    rw [ofReal_one, sub_self, zero_mul, zero_add, h, norm_one, le_add_iff_nonneg_right]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.Gamma_nonneg_of_nonneg (by norm_num)))
      (Real.Gamma_nonneg_of_nonneg (by norm_num))
  -- the bound passes from the open strip to its closure
  have hcont : Continuous fun u => ‖cexp ((1 - a) * u + cexp u) * upperIncompleteGammaLog a u‖ :=
    ((by fun_prop : Continuous fun u => cexp ((1 - a) * u + cexp u)).mul
      (differentiable_upperIncompleteGammaLog a).continuous).norm
  have hmem : w ∈ closure (im ⁻¹' Ioo (-π) π) := by
    rw [closure_preimage_im, closure_Ioo (by linarith [Real.pi_pos])]
    exact abs_le.1 hw
  refine closure_minimal (fun u hu => ?_) (isClosed_le hcont continuous_const) hmem
  have hu' : |u.im| < π := abs_lt.2 hu
  have h := norm_cpow_mul_exp_mul_upperIncompleteGamma_le_one_add ha
    (exp_mem_slitPlane_of_abs_im_lt hu')
  rwa [cpow_def_of_ne_zero (exp_ne_zero u), log_exp hu.1 hu.2.le, mul_comm u, ← exp_add,
    ← upperIncompleteGammaLog_eq_upperIncompleteGamma_exp _ hu'] at h

/-! ### Bounds for the remainder -/

/-- The norm of the coefficient `u_n` for real `a`. -/
private theorem norm_descPochhammer_eval_ofReal_sub_one (a : ℝ) (n : ℕ) :
    ‖(descPochhammer ℂ n).eval (a - 1 : ℂ)‖ = |(descPochhammer ℝ n).eval (a - 1)| := by
  rw [← Real.norm_eq_abs, ← norm_real]
  simp [descPochhammer_eval_eq_prod_range]

/-- A bound for the normalized function at `a − n` bounds the remainder after `n` terms at `a`. -/
private theorem norm_sub_sum_le_mul (a : ℝ) (hz : z ∈ slitPlane) (n : ℕ) {C : ℝ}
    (hC : ‖z ^ (1 - (a - n : ℝ) : ℂ) * cexp z * upperIncompleteGamma (a - n : ℝ) z‖ ≤ C) :
    ‖z ^ (1 - a : ℂ) * cexp z * upperIncompleteGamma a z -
        ∑ k ∈ range n, (z ^ k)⁻¹ * (descPochhammer ℂ k).eval (a - 1 : ℂ)‖ ≤
      C * (|(descPochhammer ℝ n).eval (a - 1)| / ‖z‖ ^ n) := by
  rw [cpow_mul_exp_mul_upperIncompleteGamma_eq_sum_add a hz n, add_sub_cancel_left, norm_mul,
    norm_mul, norm_inv, norm_pow, norm_descPochhammer_eval_ofReal_sub_one, mul_comm C,
    inv_mul_eq_div]
  push_cast at hC
  gcongr

/-- **The remainder in the right half-plane** (DLMF §8.11(i)): for real `a`, `n ≥ a − 1` and
`Re z ≥ 0`, `z ≠ 0`, with `u_k = (a − 1)(a − 2)⋯(a − k)`, the remainder of the expansion of
`z^{1−a} e^z Γ(a, z)` after `n` terms is at most the first neglected term `|u_n| / |z|ⁿ`. -/
theorem norm_cpow_mul_exp_mul_upperIncompleteGamma_sub_sum_le {n : ℕ} (hn : a - 1 ≤ n)
    (hz : z ≠ 0) (hre : 0 ≤ z.re) :
    ‖z ^ (1 - a : ℂ) * cexp z * upperIncompleteGamma a z -
        ∑ k ∈ range n, (z ^ k)⁻¹ * (descPochhammer ℂ k).eval (a - 1 : ℂ)‖ ≤
      |(descPochhammer ℝ n).eval (a - 1)| / ‖z‖ ^ n := by
  simpa only [one_mul] using norm_sub_sum_le_mul a
    (TauCeti.mem_slitPlane_of_re_nonneg_of_ne_zero hre hz) n
    (norm_cpow_mul_exp_mul_upperIncompleteGamma_le_one (by linarith) hz hre)

/-- **The remainder off the real axis**: for real `a`, `n ≥ a − 1` and `Im z ≠ 0`, with
`u_k = (a − 1)(a − 2)⋯(a − k)`, the remainder of the expansion of `z^{1−a} e^z Γ(a, z)` after `n`
terms is at most `|z| / |Im z| = csc |ph z|` times the first neglected term `|u_n| / |z|ⁿ`. -/
theorem norm_cpow_mul_exp_mul_upperIncompleteGamma_sub_sum_le_norm_div_abs_im_mul {n : ℕ}
    (hn : a - 1 ≤ n) (hz : z.im ≠ 0) :
    ‖z ^ (1 - a : ℂ) * cexp z * upperIncompleteGamma a z -
        ∑ k ∈ range n, (z ^ k)⁻¹ * (descPochhammer ℂ k).eval (a - 1 : ℂ)‖ ≤
      ‖z‖ / |z.im| * (|(descPochhammer ℝ n).eval (a - 1)| / ‖z‖ ^ n) :=
  norm_sub_sum_le_mul a (Or.inr hz) n
    (norm_cpow_mul_exp_mul_upperIncompleteGamma_le_norm_div_abs_im (by linarith) hz)

/-- **The remainder up to the cut**: for real `a`, `n ≥ a − 1` and `|Im w| ≤ π`, with
`u_k = (a − 1)(a − 2)⋯(a − k)` and `z = e^w`, the remainder of the expansion of
`z^{1−a} e^z Γ(a, z)` after `n` terms is at most `1 + χ(n + 1 − a)` times the first neglected term
`|u_n| / |z|ⁿ`, with `χ(ν) = √π Γ(ν/2 + 1) / Γ(ν/2 + ½)`. Both banks `Im w = ±π` of the cut are
included. -/
theorem norm_exp_mul_upperIncompleteGammaLog_sub_sum_le {n : ℕ} (hn : a - 1 ≤ n) {w : ℂ}
    (hw : |w.im| ≤ π) :
    ‖cexp ((1 - a) * w + cexp w) * upperIncompleteGammaLog a w -
        ∑ k ∈ range n, cexp (-(k * w)) * (descPochhammer ℂ k).eval (a - 1 : ℂ)‖ ≤
      (1 + √π * Real.Gamma ((n + 1 - a) / 2 + 1) / Real.Gamma ((n + 1 - a) / 2 + 1 / 2)) *
        (|(descPochhammer ℝ n).eval (a - 1)| * Real.exp (-(n * w.re))) := by
  have h := norm_exp_mul_upperIncompleteGammaLog_le_one_add (a := a - n) (by linarith) hw
  rw [show 1 - (a - n) = n + 1 - a by ring] at h
  push_cast at h
  have hre : (-(n * w)).re = -(n * w.re) := by simp
  rw [exp_mul_upperIncompleteGammaLog_eq_sum_add a w n, add_sub_cancel_left, norm_mul, norm_mul,
    norm_descPochhammer_eval_ofReal_sub_one, norm_exp, hre, mul_comm, mul_comm (Real.exp _)]
  gcongr

end Complex
