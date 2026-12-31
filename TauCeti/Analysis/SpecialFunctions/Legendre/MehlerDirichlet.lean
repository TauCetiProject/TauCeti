/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.BetaTransform
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Elementary.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Mehler–Dirichlet integral

For `0 < θ < π`, `Re μ < 1/2` and every complex degree `ν` (DLMF 14.12.1),

`ferrersP ν μ (cos θ) = √2 (sin θ)^μ / (√π Γ(1/2 − μ)) ·
  ∫₀^θ cos((ν + 1/2) t) / (cos t − cos θ)^{μ + 1/2} dt`.

The Gauss function in the definition of `ferrersP` is the fractional integral DLMF 15.6.8 of
`𝐅(ν + 1, −ν; 1/2; ·)`. After the substitution `u = (1 − cos t) / (1 − cos θ)` the argument of the
latter is `sin² (t/2)`, where it is elementary (DLMF 15.4.14).

## Main results

* `Complex.ferrersP_cos_eq_integral`: DLMF 14.12.1.

## References

* NIST *Digital Library of Mathematical Functions*, 14.12.1, 15.4.14 and 15.6.8,
  <https://dlmf.nist.gov/14.12.E1>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §15·231.
* N. N. Lebedev, *Special Functions and Their Applications*, (7.4.10).

The proof is adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Legendre/IntegralRepresentations/Ferrers.lean`.
-/

public section

open MeasureTheory Set
open scoped Real

namespace Complex

/-- `1 + i tan x = e^{ix} / cos x`, raised to a complex power, for `|x| < π/2`. -/
private theorem one_add_I_mul_tan_cpow {x : ℝ} (hx : |x| < π / 2) (s : ℂ) :
    (1 + I * (Real.sin x / Real.cos x : ℝ)) ^ s = exp (s * x * I) / (Real.cos x : ℂ) ^ s := by
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo (abs_lt.1 hx)
  have hc' : (Real.cos x : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have h : 1 + I * (Real.sin x / Real.cos x : ℝ) = ((Real.cos x)⁻¹ : ℝ) * exp (x * I) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, ofReal_inv, ofReal_div]
    field_simp
  have hlog : log (exp (x * I)) = x * I :=
    log_exp (by simpa using by linarith [(abs_lt.1 hx).1, Real.pi_pos])
      (by simpa using by linarith [(abs_lt.1 hx).2, Real.pi_pos])
  rw [h, ofReal_mul_cpow (inv_nonneg.2 hc.le), ofReal_inv, inv_cpow_ofReal_nonneg hc.le,
    cpow_def_of_ne_zero (exp_ne_zero (x * I)), hlog, show (x : ℂ) * I * s = s * x * I by ring,
    inv_mul_eq_div]

/-- DLMF 15.4.14 at a real argument: `F(a, 1 − a; 1/2; sin² x) = cos ((2a − 1) x) / cos x` for
`|x| < π/2`. -/
private theorem gaussHypergeometric_sin_sq (a : ℂ) {x : ℝ} (hx : |x| < π / 2) :
    gaussHypergeometric a (1 - a) (1 / 2) ((Real.sin x : ℂ) ^ 2) =
      cos ((2 * a - 1) * x) / Real.cos x := by
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo (abs_lt.1 hx)
  have hc' : (Real.cos x : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hsub : 1 - (Real.sin x : ℂ) ^ 2 = (Real.cos x : ℂ) ^ 2 := by
    rw [← ofReal_pow, ← ofReal_pow, Real.cos_sq']
    push_cast
    rfl
  have hslit : (Real.cos x : ℂ) ^ 2 ∈ slitPlane := by
    exact_mod_cast ofReal_mem_slitPlane.2 (pow_pos hc 2)
  -- Pfaff's transformation takes `sin² x` to `-tan² x = (i tan x)²`, where DLMF 15.4.7 applies.
  have harg : (Real.sin x : ℂ) ^ 2 / ((Real.sin x : ℂ) ^ 2 - 1) =
      (I * (Real.sin x / Real.cos x : ℝ)) ^ 2 := by
    rw [show (Real.sin x : ℂ) ^ 2 - 1 = -(Real.cos x : ℂ) ^ 2 by rw [← hsub]; ring, mul_pow, I_sq,
      ofReal_div]
    field_simp
  have hz : 1 - (I * (Real.sin x / Real.cos x : ℝ)) ^ 2 ∈ slitPlane := by
    rw [mul_pow, I_sq, neg_one_mul, sub_neg_eq_add]
    exact_mod_cast ofReal_mem_slitPlane.2 (by positivity : 0 < 1 + (Real.sin x / Real.cos x) ^ 2)
  have h := gaussHypergeometric_sq_15_4_7 (a - 1 / 2) hz
  have hneg := one_add_I_mul_tan_cpow (x := -x) (by rwa [abs_neg]) (-(2 * (a - 1 / 2)))
  rw [Real.sin_neg, Real.cos_neg, neg_div, ofReal_neg, mul_neg, ← sub_eq_add_neg] at hneg
  rw [one_add_I_mul_tan_cpow hx, hneg, add_sub_cancel, gaussHypergeometric_def,
    regularizedGaussHypergeometric_comm] at h
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_pfaff _ _ _ (hsub ▸ hslit), harg,
    show 1 / 2 - (1 - a) = a - 1 / 2 by ring, mul_left_comm, h, hsub, TauCeti.ofReal_pow_cpow hc.le,
    cos, cpow_neg]
  have hp : (Real.cos x : ℂ) ^ ((2 : ℕ) * -a) * (Real.cos x : ℂ) ^ (2 * (a - 1 / 2)) =
      (Real.cos x : ℂ)⁻¹ := by
    rw [← cpow_add _ _ hc', ← cpow_neg_one]
    congr 1
    push_cast
    ring
  rw [show -(2 * (a - 1 / 2)) * (x : ℂ) * I = -((2 * a - 1) * x) * I by ring,
    show -(2 * (a - 1 / 2)) * ((-x : ℝ) : ℂ) * I = (2 * a - 1) * x * I by push_cast; ring,
    ← add_div, div_inv_eq_mul, div_eq_mul_inv _ (Real.cos x : ℂ), ← hp]
  ring

/-- The powers in the integrand of DLMF 15.6.8 after the substitution
`u = (1 − cos t) / (1 − cos θ)`, with `D = 1 − cos θ`, `B = cos t − cos θ`, `s = sin (t/2)` and
`c = cos (t/2)`. -/
private theorem mehlerDirichlet_powers {B D s c : ℝ} (hB : 0 < B) (hD : 0 < D) (hs : 0 < s)
    (hc : 0 < c) (μ w : ℂ) :
    ((2 * s * c / D : ℝ) : ℂ) * ((Real.sqrt π : ℂ)⁻¹ * (w / c) *
        ((2 * s ^ 2 / D : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) * ((B : ℂ) / D) ^ (1 - μ - 1 / 2 - 1)) =
      (Real.sqrt 2 : ℂ) * (D : ℂ) ^ μ * (Real.sqrt π : ℂ)⁻¹ * (w / (B : ℂ) ^ (μ + 1 / 2)) := by
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h₂ : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hD' : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  have hu : ((2 * s ^ 2 / D : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) =
      ((Real.sqrt 2 * s / Real.sqrt D : ℝ) : ℂ)⁻¹ := by
    rw [show 2 * s ^ 2 / D = (Real.sqrt 2 * s / Real.sqrt D) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt hD.le], ofReal_pow,
      TauCeti.ofReal_pow_cpow (by positivity), ← cpow_neg_one]
    norm_num
  have hBD : ((B : ℂ) / D) ^ (1 - μ - 1 / 2 - 1) =
      (D : ℂ) ^ μ * Real.sqrt D / (B : ℂ) ^ (μ + 1 / 2) := by
    rw [show 1 - μ - 1 / 2 - 1 = -(μ + 1 / 2) by ring, cpow_neg, div_cpow_ofReal_nonneg hB.le hD.le,
      inv_div, cpow_add (x := (D : ℂ)) _ _ (ofReal_ne_zero.2 hD.ne'), ← ofReal_sqrt_eq_cpow hD.le]
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have h₂' : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.2 h₂.ne'
  have hDs : (Real.sqrt D : ℂ) ≠ 0 := ofReal_ne_zero.2 hD'.ne'
  have hDsq : (D : ℂ) = (Real.sqrt D : ℂ) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt hD.le]
  have h2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt two_pos.le, ofReal_ofNat]
  rw [hu, hBD]
  generalize (D : ℂ) ^ μ = p
  simp only [ofReal_div, ofReal_mul, ofReal_ofNat, hDsq]
  field_simp
  rw [h2sq]
  ring

/-- The integrand of DLMF 15.6.8 after the substitution `u = (1 − cos t) / (1 − cos θ)`. -/
private theorem mehlerDirichlet_integrand (ν μ : ℂ) {θ t : ℝ} (ht : t ∈ Ioo 0 θ) (hθ : θ < π) :
    ((Real.sin t / (1 - Real.cos θ) : ℝ) : ℂ) *
      (regularizedGaussHypergeometric (ν + 1) (-ν) (1 / 2)
          ((1 - Real.cos θ) / 2 * ((1 - Real.cos t) / (1 - Real.cos θ) : ℝ)) *
        (((1 - Real.cos t) / (1 - Real.cos θ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) *
        (1 - (((1 - Real.cos t) / (1 - Real.cos θ) : ℝ) : ℂ)) ^ (1 - μ - 1 / 2 - 1)) =
      (Real.sqrt 2 : ℂ) * ((1 - Real.cos θ : ℝ) : ℂ) ^ μ * (Real.sqrt π : ℂ)⁻¹ *
        (cos ((ν + 1 / 2) * t) / ((Real.cos t - Real.cos θ : ℝ) : ℂ) ^ (μ + 1 / 2)) := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have hB : 0 < Real.cos t - Real.cos θ :=
    sub_pos.2 (Real.cos_lt_cos_of_nonneg_of_le_pi ht₀.le hθ.le ht₁)
  have hD : 0 < 1 - Real.cos θ := by linarith [Real.cos_le_one t]
  have hs : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
    ring
  have hF := gaussHypergeometric_sin_sq (ν + 1) (x := t / 2) (by rw [abs_of_pos] <;> linarith)
  rw [gaussHypergeometric_def, Gamma_one_half_eq, show 1 - (ν + 1) = -ν by ring,
    show (2 * (ν + 1) - 1) * ((t / 2 : ℝ) : ℂ) = (ν + 1 / 2) * t by push_cast; ring] at hF
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [← ofReal_sqrt_eq_cpow Real.pi_pos.le, ← eq_inv_mul_iff_mul_eq₀ hπ] at hF
  have harg : (1 - (Real.cos θ : ℂ)) / 2 * ((1 - Real.cos t) / (1 - Real.cos θ) : ℝ) =
      (Real.sin (t / 2) : ℂ) ^ 2 := by
    rw [hcos, ← ofReal_one, ← ofReal_sub, ← ofReal_ofNat, ← ofReal_div, ← ofReal_mul, ← ofReal_pow]
    congr 1
    field_simp
  have hB' : (1 : ℂ) - ((1 - Real.cos t) / (1 - Real.cos θ) : ℝ) =
      ((Real.cos t - Real.cos θ : ℝ) : ℂ) / ((1 - Real.cos θ : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_div]
    congr 1
    field_simp
    ring
  rw [harg, hB', hF, hcos, hsin]
  exact mehlerDirichlet_powers hB hD hs hc _ _

private theorem one_sub_cos_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < π) : 0 < 1 - Real.cos θ :=
  sub_pos.2 (Real.cos_zero ▸ Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.le hθ₀)

private theorem one_add_cos_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < π) : 0 < 1 + Real.cos θ := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ₀.le le_rfl hθ
  rw [Real.cos_pi] at this
  linarith

private theorem one_add_cos_div_one_sub_cos_cpow_mul {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < π) (μ : ℂ) :
    ((1 + (Real.cos θ : ℂ)) / (1 - Real.cos θ)) ^ (μ / 2) *
      ((1 - Real.cos θ : ℝ) : ℂ) ^ μ = (Real.sin θ : ℂ) ^ μ := by
  have hD := one_sub_cos_pos hθ₀ hθ
  have hD₀ : ((1 - Real.cos θ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.ne'
  have hsin : (Real.sin θ : ℂ) ^ μ = ((Real.sin θ : ℂ) ^ 2) ^ (μ / 2) := by
    rw [TauCeti.ofReal_pow_cpow (Real.sin_nonneg_of_nonneg_of_le_pi hθ₀.le hθ.le), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero]
  have hsq : (Real.sin θ : ℂ) ^ 2 =
      ((1 - Real.cos θ : ℝ) : ℂ) * ((1 + Real.cos θ : ℝ) : ℂ) := by
    rw [← ofReal_pow, ← ofReal_mul, Real.sin_sq]
    congr 1
    ring
  have hadd := cpow_add (μ / 2) (μ / 2) hD₀
  rw [add_halves] at hadd
  have h₀ : ((1 - Real.cos θ : ℝ) : ℂ) ^ (μ / 2) ≠ 0 := cpow_ne_zero_iff.2 (.inl hD₀)
  rw [hsin, hsq, ofReal_mul_cpow hD.le, hadd, ← ofReal_one, ← ofReal_add, ← ofReal_sub,
    div_cpow_ofReal_nonneg (one_add_cos_pos hθ₀ hθ).le hD.le]
  field_simp

/-- **The Mehler–Dirichlet integral** (DLMF 14.12.1). For `0 < θ < π`, `Re μ < 1/2` and every `ν`,
`ferrersP ν μ (cos θ)` is `√2 (sin θ)^μ / (√π Γ(1/2 − μ))` times
`∫₀^θ cos((ν + 1/2) t) / (cos t − cos θ)^{μ + 1/2} dt`. -/
theorem ferrersP_cos_eq_integral (ν : ℂ) {μ : ℂ} (hμ : μ.re < 1 / 2) {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ : θ < π) :
    ferrersP ν μ (Real.cos θ) = (Real.sqrt 2 : ℂ) * ((Real.sin θ : ℝ) : ℂ) ^ μ *
      ((Real.sqrt π : ℂ))⁻¹ * (Gamma (1 / 2 - μ))⁻¹ *
        ∫ t in (0 : ℝ)..θ, cos ((ν + 1 / 2) * t) /
          ((Real.cos t - Real.cos θ : ℝ) : ℂ) ^ (μ + 1 / 2) := by
  have hD := one_sub_cos_pos hθ₀ hθ
  have hz : 1 - (1 - (Real.cos θ : ℂ)) / 2 ∈ slitPlane := by
    rw [show 1 - (1 - (Real.cos θ : ℂ)) / 2 = ((1 + Real.cos θ) / 2 : ℝ) by
      rw [ofReal_div, ofReal_add, ofReal_one, ofReal_ofNat]; ring]
    exact ofReal_mem_slitPlane.2 (half_pos (one_add_cos_pos hθ₀ hθ))
  let g (u : ℝ) : ℂ := regularizedGaussHypergeometric (ν + 1) (-ν) (1 / 2)
    ((1 - Real.cos θ) / 2 * u) * (u : ℂ) ^ ((1 / 2 : ℂ) - 1) *
      (1 - (u : ℂ)) ^ (1 - μ - 1 / 2 - 1)
  -- The substitution `u = (1 - cos t) / (1 - cos θ)` in the fractional integral DLMF 15.6.8.
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := 0) (b := θ)
    (f := fun t => (1 - Real.cos t) / (1 - Real.cos θ))
    (f' := fun t => Real.sin t / (1 - Real.cos θ)) (g := g) (by fun_prop)
    (fun t _ => by simpa using ((Real.hasDerivAt_cos t).const_sub 1).div_const (1 - Real.cos θ))
    (fun t ht => by
      rw [min_eq_left hθ₀.le, max_eq_right hθ₀.le] at ht
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans hθ).le) hD.le)
  have hcongr := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) hθ₀.le
    fun t ht => (real_smul (x := Real.sin t / (1 - Real.cos θ))).trans
      (mehlerDirichlet_integrand ν μ ht hθ)
  rw [Real.cos_zero, sub_self, zero_div, div_self hD.ne'] at hsub
  replace hsub := hcongr.symm.trans hsub
  rw [intervalIntegral.integral_const_mul] at hsub
  rw [ferrersP_def, regularizedGaussHypergeometric_eq_integral_15_6_8 (d := 1 / 2) _ _
    (by norm_num) (by simpa using by linarith) hz,
    ← one_add_cos_div_one_sub_cos_cpow_mul hθ₀ hθ,
    show 1 / 2 - μ = 1 - μ - 1 / 2 by ring]
  change _ * (_ * ∫ u in (0 : ℝ)..1, g u) = _
  rw [← hsub]
  ring

end Complex
