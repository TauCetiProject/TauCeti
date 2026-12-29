/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Struve.KM
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Hankel
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Laplace
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi

/-!
# The Laplace integral of the Struve function `𝐊_ν`

For `Re z > 0` and every complex order `ν`,

`𝐊_ν(z) = 2(z/2)^ν/(√π Γ(ν + ½)) ∫₀^∞ e^{−zt} (1 + t²)^{ν−1/2} dt`

(DLMF 11.5.2), with the principal power, and at `ν = 0`, by `t = sinh u`,
`𝐊₀(z) = (2/π) ∫₀^∞ e^{−z sinh u} du` (DLMF 11.5.3). Both integrals converge absolutely.

## Main results

* `Complex.integrableOn_exp_neg_mul_mul_one_add_sq_cpow`,
  `Complex.integrableOn_exp_neg_mul_sinh`: absolute convergence of the two integrals.
* `Complex.struveK_eq_integral`: DLMF 11.5.2.
* `Complex.struveK_zero_eq_integral`: DLMF 11.5.3.

## Proof

For `z = x > 0` and `Re ν > 1/2`, Cauchy's theorem for `e^{ixt} (1 − t²)^{ν−1/2}` in the half-strip
`0 ≤ Re t ≤ 1`, `Im t ≥ 0` expresses the integral over the imaginary axis by the integrals over
`[0, 1]` and over `1 + i[0, ∞)`. These are Poisson's integral of `𝐌_ν` and the Laplace integral of
the Macdonald function `K_ν`, both at `−ix`, and the connection formulas of `𝐋_ν` with `𝐇_ν` and of
`Y_ν` with `I_ν` and `K_ν` turn their sum into `𝐇_ν(x) − Y_ν(x)`. The formula extends to all `ν`,
since both sides are entire in `ν`, and then to `Re z > 0`, since both sides are holomorphic in `z`.

## References

* Prior formalization: [lean-DLMF](https://github.com/bjbraams/lean-DLMF), by Bastiaan J. Braams,
  `DLMF/Bessel/YIntegralRep.lean` (`struveK_eq_integral`). The proof here is a different one,
  written for the Tau Ceti API with AI assistance (Claude).
* *NIST Digital Library of Mathematical Functions*, §11.5, <https://dlmf.nist.gov/11.5>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 7 §15.2.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### Convergence -/

/-- Powers are dominated by exponentials on `[0, ∞)`, with an explicit constant. -/
private theorem add_two_rpow_le {p b : ℝ} (hp : 0 ≤ p) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    (t + 2) ^ p ≤ (p / b) ^ p * Real.exp (2 * b) * Real.exp (b * t) := by
  have h := ProbabilityTheory.rpow_abs_le_mul_exp_abs (t + 2) hp hb.ne'
  rw [abs_of_pos hb, abs_of_nonneg (by positivity), mul_add, add_comm (b * t), Real.exp_add,
    ← mul_assoc, mul_comm b 2] at h
  exact h

/-- The integral of DLMF 11.5.2 converges absolutely for every exponent, and is an entire function
of the exponent. -/
private theorem integrableOn_and_differentiable_integral {z : ℂ} (hz : 0 < z.re) :
    (∀ s : ℂ, IntegrableOn (fun t : ℝ => exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ s) (Ioi 0)) ∧
      Differentiable ℂ fun s : ℂ =>
        ∫ t in Ioi (0 : ℝ), exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ s := by
  have key (σ : ℝ) : Integrable (fun t : ℝ => exp (-z * t) * ((1 + t ^ 2) ^ σ : ℝ))
      (volume.restrict (Ioi 0)) := by
    have hcont : Continuous fun t : ℝ => exp (-z * t) * ((1 + t ^ 2) ^ σ : ℝ) := by
      refine (by fun_prop : Continuous fun t : ℝ => exp (-z * t)).mul (continuous_ofReal.comp ?_)
      exact (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).rpow_const fun t =>
        .inl (by positivity)
    refine ((exp_neg_integrableOn_Ioi 0 (half_pos hz)).const_mul
      ((2 * |σ| / (z.re / 2)) ^ (2 * |σ|) * Real.exp (2 * (z.re / 2)))).mono'
        hcont.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht : 0 ≤ t := (mem_Ioi.1 ht).le
    have hpow : (1 + t ^ 2) ^ σ ≤ (t + 2) ^ (2 * |σ|) := by
      calc (1 + t ^ 2) ^ σ ≤ (1 + t ^ 2) ^ |σ| :=
            Real.rpow_le_rpow_of_exponent_le (by nlinarith) (le_abs_self σ)
        _ ≤ ((t + 2) ^ (2 : ℝ)) ^ |σ| := by
            gcongr
            rw [Real.rpow_two]
            nlinarith
        _ = (t + 2) ^ (2 * |σ|) := (Real.rpow_mul (by positivity) _ _).symm
    rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (by positivity)]
    calc Real.exp (-z * t).re * (1 + t ^ 2) ^ σ
        ≤ Real.exp (-z * t).re * (((2 * |σ| / (z.re / 2)) ^ (2 * |σ|) *
          Real.exp (2 * (z.re / 2))) * Real.exp (z.re / 2 * t)) := by
          gcongr
          exact hpow.trans (add_two_rpow_le (by positivity) (half_pos hz) ht)
      _ = _ := by
          have : Real.exp (-z * t).re * Real.exp (z.re / 2 * t) = Real.exp (-(z.re / 2) * t) := by
            rw [← Real.exp_add]
            congr 1
            simp
            ring
          rw [← this]
          ring
  have h := TauCeti.integrable_and_differentiable_integral_mul_cpow (fun t : ℝ => by positivity)
    (Frequently.of_forall key) (Frequently.of_forall key)
  simp only [ofReal_add, ofReal_one, ofReal_pow] at h
  exact h

/-! ### The contour -/

/-- The integrand of the contour argument in the half-strip `0 ≤ re t ≤ 1`, `0 ≤ im t`. -/
private noncomputable def stripIntegrand (s : ℂ) (x : ℝ) (t : ℂ) : ℂ :=
  exp (I * x * t) * (1 - t ^ 2) ^ s

private theorem re_one_sub_sq (u y : ℝ) : (1 - (u + y * I) ^ 2 : ℂ).re = 1 - u ^ 2 + y ^ 2 := by
  simp [sq]
  ring

/-- The integrand decays exponentially in the half-strip. -/
private theorem exists_norm_stripIntegrand_le {s : ℂ} (hs : 0 ≤ s.re) {x : ℝ} (hx : 0 < x) :
    ∃ C : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, 0 ≤ y →
      ‖stripIntegrand s x (u + y * I)‖ ≤ C * Real.exp (-(x / 2) * y) := by
  refine ⟨(2 * s.re / (x / 2)) ^ (2 * s.re) * Real.exp (2 * (x / 2)) * Real.exp (π * |s.im|),
    fun u hu y hy => ?_⟩
  have hbase : ‖(1 - (u + y * I) ^ 2 : ℂ)‖ ≤ (y + 2) ^ (2 : ℝ) := by
    have h : ‖(u + y * I : ℂ)‖ ≤ 1 + y := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hu.1,
        Real.norm_of_nonneg hy]
      gcongr
      exact hu.2
    calc ‖(1 - (u + y * I) ^ 2 : ℂ)‖ ≤ 1 + (1 + y) ^ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, norm_pow]
          gcongr
      _ ≤ (y + 2) ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          nlinarith
  have hpow : ‖(1 - (u + y * I) ^ 2 : ℂ) ^ s‖ ≤ (y + 2) ^ (2 * s.re) * Real.exp (π * |s.im|) := by
    refine (norm_cpow_le_rpow_mul_exp_abs_arg_mul_abs_im _ _).trans ?_
    rw [Real.rpow_mul (by positivity)]
    gcongr
    exact abs_arg_le_pi _
  have hexp : ‖exp (I * x * (u + y * I))‖ = Real.exp (-(x / 2) * y) * Real.exp (-(x / 2) * y) := by
    rw [norm_exp, ← Real.exp_add]
    congr 1
    simp
    ring
  rw [stripIntegrand, norm_mul, hexp]
  calc Real.exp (-(x / 2) * y) * Real.exp (-(x / 2) * y) * ‖(1 - (u + y * I) ^ 2 : ℂ) ^ s‖
      ≤ Real.exp (-(x / 2) * y) * Real.exp (-(x / 2) * y) * ((2 * s.re / (x / 2)) ^ (2 * s.re) *
        Real.exp (2 * (x / 2)) * Real.exp (x / 2 * y) * Real.exp (π * |s.im|)) := by
        gcongr
        refine hpow.trans ?_
        gcongr
        exact add_two_rpow_le (by positivity) (half_pos hx) hy
    _ = _ := by
        have : Real.exp (-(x / 2) * y) * Real.exp (x / 2 * y) = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        linear_combination (Real.exp (-(x / 2) * y) * ((2 * s.re / (x / 2)) ^ (2 * s.re) *
          Real.exp (2 * (x / 2)) * Real.exp (π * |s.im|))) * this

/-- The integrand is continuous on the closed half-strip. -/
private theorem continuousAt_stripIntegrand {s : ℂ} (hs : 0 < s.re) (x : ℝ) {t : ℂ}
    (ht₀ : 0 ≤ t.re) (ht₁ : t.re ≤ 1) : ContinuousAt (stripIntegrand s x) t := by
  refine (by fun_prop : ContinuousAt (fun t => exp (I * x * t)) t).mul ?_
  refine ContinuousAt.comp (g := fun w : ℂ => w ^ s) (continuousAt_cpow_const_of_re_pos
    (.inl ?_) hs) (by fun_prop)
  rw [← re_add_im t, re_one_sub_sq]
  nlinarith [sq_nonneg t.im]

/-- Cauchy's theorem for the integrand on the rectangle with opposite corners `0` and `1 + iT`. -/
private theorem integral_stripIntegrand_rect {s : ℂ} (hs : 0 < s.re) (x T : ℝ) :
    (∫ u in (0 : ℝ)..1, stripIntegrand s x u) -
      (∫ u in (0 : ℝ)..1, stripIntegrand s x (u + T * I)) +
      I * (∫ y in (0 : ℝ)..T, stripIntegrand s x ((1 : ℝ) + y * I)) -
      I * (∫ y in (0 : ℝ)..T, stripIntegrand s x ((0 : ℝ) + y * I)) = 0 := by
  have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (stripIntegrand s x) 0 (1 + T * I) (fun t ht => ?_) fun t ht => ?_
  · simpa using h
  · have hre : t.re ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le] using (mem_reProdIm.1 ht).1
    exact (continuousAt_stripIntegrand hs x hre.1 hre.2).continuousWithinAt
  · have hre : t.re ∈ Ioo (0 : ℝ) 1 := by simpa using (mem_reProdIm.1 ht).1
    have hslit : 1 - t ^ 2 ∈ slitPlane := by
      refine .inl ?_
      rw [← re_add_im t, re_one_sub_sq]
      nlinarith [sq_nonneg t.im, hre.1, hre.2]
    exact ((by fun_prop : DifferentiableAt ℂ (fun t => exp (I * x * t)) t).mul
      ((by fun_prop : DifferentiableAt ℂ (fun t : ℂ => 1 - t ^ 2) t).cpow_const
        hslit)).differentiableWithinAt

/-- Cauchy's theorem in the half-strip. -/
private theorem integral_stripIntegrand {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    ∫ y in Ioi (0 : ℝ), stripIntegrand s x (y * I) =
      -I * (∫ u in (0 : ℝ)..1, stripIntegrand s x u) +
        ∫ y in Ioi (0 : ℝ), stripIntegrand s x (1 + y * I) := by
  obtain ⟨C, hC⟩ := exists_norm_stripIntegrand_le hs.le hx
  have hint {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      IntegrableOn (fun y : ℝ => stripIntegrand s x (u + y * I)) (Ioi 0) := by
    refine ((exp_neg_integrableOn_Ioi 0 (half_pos hx)).const_mul C).mono'
      (Continuous.aestronglyMeasurable <| continuous_iff_continuousAt.2 fun y =>
        ContinuousAt.comp (g := stripIntegrand s x)
          (continuousAt_stripIntegrand hs x (by simpa using hu.1) (by simpa using hu.2))
            (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => hC u hu y (mem_Ioi.1 hy).le)
  have hlim {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :=
    intervalIntegral_tendsto_integral_Ioi 0 (hint hu) tendsto_id
  have htop : Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..1, stripIntegrand s x (u + T * I)) atTop
      (𝓝 0) := by
    have h0 : Tendsto (fun T : ℝ => C * Real.exp (-(x / 2) * T)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (half_pos hx))).const_mul C
      simpa [Function.comp_def] using this
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun T hT => ?_) h0
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun u : ℝ => stripIntegrand s x (u + T * I)) (C := C * Real.exp (-(x / 2) * T))
      fun u hu => by
        rw [uIoc_of_le zero_le_one] at hu
        exact hC u (Ioc_subset_Icc_self hu) T hT
    simpa using this
  have h := tendsto_nhds_unique (((tendsto_const_nhds.sub htop).add
    ((hlim (right_mem_Icc.2 zero_le_one)).const_mul I)).sub
      ((hlim (left_mem_Icc.2 zero_le_one)).const_mul I))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun T =>
      (integral_stripIntegrand_rect hs x T).symm))
  simp only [ofReal_one, ofReal_zero, zero_add, sub_zero] at h
  linear_combination I * h + ((∫ y in Ioi (0 : ℝ), stripIntegrand s x (y * I)) -
    ∫ y in Ioi (0 : ℝ), stripIntegrand s x (1 + y * I)) * I_sq

/-! ### The formula on the positive axis -/

/-- The integrand on the left side of the half-strip is that of DLMF 11.5.2. -/
private theorem stripIntegrand_mul_I (s : ℂ) (x y : ℝ) :
    stripIntegrand s x (y * I) = exp (-x * y) * (1 + (y : ℂ) ^ 2) ^ s := by
  rw [stripIntegrand, mul_pow, I_sq, show I * x * (y * I) = I ^ 2 * (x * y) by ring, I_sq]
  ring_nf

/-- The integral over the right side of the half-strip, in the form of the Laplace integral of `K_ν`
at `-ix`. -/
private theorem integral_stripIntegrand_one_add_mul_I (s : ℂ) (x : ℝ) :
    ∫ y in Ioi (0 : ℝ), stripIntegrand s x (1 + y * I) =
      exp (I * x) * (2 ^ s * exp (-(s * π * I / 2))) *
        ∫ y in Ioi (0 : ℝ), exp (-x * y) * ((y : ℂ) ^ s * (1 + y / 2 * I) ^ s) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy : 0 < y := hy
  have hbase : 1 - (1 + y * I) ^ 2 = ((2 * y : ℝ) : ℂ) * (-I * (1 + y / 2 * I)) := by
    push_cast
    ring
  have hre : 0 < (1 + y / 2 * I : ℂ).re := by simp
  have harg : -(π / 2) < arg (1 + y / 2 * I) :=
    (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hre))).1
  rw [stripIntegrand, hbase, ofReal_mul_cpow (by positivity), neg_I_mul_cpow harg, ofReal_mul,
    ofReal_mul_cpow zero_le_two, ofReal_ofNat, mul_add, mul_one, exp_add,
    show I * x * (y * I) = I ^ 2 * (x * y) by ring, I_sq, neg_one_mul, neg_mul]
  ring

/-- The substitution `t = xy` in the Laplace integral of `K_ν` at `-ix`. -/
private theorem integral_exp_neg_mul_cpow_mul_one_add_div_cpow (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (ν - 1 / 2) *
      (1 + (t : ℂ) / (2 * (-I * x))) ^ (ν - 1 / 2) = x ^ (ν + 1 / 2) *
        ∫ y in Ioi (0 : ℝ),
          exp (-x * y) * ((y : ℂ) ^ (ν - 1 / 2) * (1 + y / 2 * I) ^ (ν - 1 / 2)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := integral_comp_mul_left_Ioi' (fun t : ℝ => (Real.exp (-t) : ℂ) *
    (t : ℂ) ^ (ν - 1 / 2) * (1 + (t : ℂ) / (2 * (-I * x))) ^ (ν - 1 / 2)) 0 hx
  rw [mul_zero] at h
  rw [← h, real_smul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  have hfrac : ((x * y : ℝ) : ℂ) / (2 * (-I * x)) = y / 2 * I := by
    rw [ofReal_mul, div_eq_iff (by simp [hx0])]
    linear_combination (y * x : ℂ) * I_sq
  have hpow : (x : ℂ) ^ (ν + 1 / 2) = x * x ^ (ν - 1 / 2) := by
    rw [show ν + 1 / 2 = 1 + (ν - 1 / 2) by ring, cpow_add _ _ hx0, cpow_one]
  rw [hfrac, hpow, ofReal_exp, ofReal_mul, ofReal_mul_cpow hx.le, ofReal_neg, ofReal_mul,
    ← neg_mul]
  ring

/-- The Laplace integral of `K_ν` at `-ix` in the variable of the contour. -/
private theorem besselK_neg_I_mul_eq {ν : ℂ} (hν : -(1 / 2) < ν.re) {x : ℝ} (hx : 0 < x) :
    2 / π * exp (-(ν * π * I / 2)) * besselK ν (-I * x) =
      2 * (x / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
        ∫ y in Ioi (0 : ℝ), stripIntegrand (ν - 1 / 2) x (1 + y * I) := by
  have hw : -I * x ∈ slitPlane := .inr (by simpa using hx.ne')
  have harg : -(π / 2) < arg (x / 2 : ℂ) := by
    rw [← ofReal_ofNat, ← ofReal_div, arg_ofReal_of_nonneg (by positivity)]
    linarith [Real.pi_pos]
  set J := ∫ y in Ioi (0 : ℝ),
    exp (-x * y) * ((y : ℂ) ^ (ν - 1 / 2) * (1 + y / 2 * I) ^ (ν - 1 / 2))
  -- the constants: both sides are multiplied by `e^{-iπ(ν + 1/2)/2}`, and
  -- `(π/(2w))^{1/2} (w/2)^{ν + 1/2} = √π/2 (w/2)^ν` is used at `w = -ix`
  have hconst := pi_div_two_mul_cpow_one_half_mul_cpow hw ν
  rw [mul_div_assoc, neg_I_mul_cpow harg, neg_I_mul_cpow harg] at hconst
  have hx2 : (x : ℂ) ^ (ν + 1 / 2) = 2 * 2 ^ (ν - 1 / 2) * (x / 2) ^ (ν + 1 / 2) := by
    rw [show 2 * (2 : ℂ) ^ (ν - 1 / 2) = 2 ^ (ν + 1 / 2) by
      rw [show ν + 1 / 2 = 1 + (ν - 1 / 2) by ring, cpow_add _ _ two_ne_zero, cpow_one],
      ← ofReal_ofNat, ← ofReal_mul_cpow zero_le_two, mul_div_cancel₀ _ (by simp)]
  have hE : exp (-(ν * π * I / 2)) * exp (-(ν * π * I / 2)) =
      exp (-((ν + 1 / 2) * π * I / 2)) * exp (-((ν - 1 / 2) * π * I / 2)) := by
    rw [← exp_add, ← exp_add]
    ring_nf
  have hr : (√π : ℂ)⁻¹ * √π = 1 :=
    inv_mul_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne')
  have hπ : 2 / (π : ℂ) = 2 * ((√π : ℂ)⁻¹ * (√π : ℂ)⁻¹) := by
    rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le, div_eq_mul_inv]
  rw [besselK_eq_integral_one_add_div hν hw,
    integral_exp_neg_mul_cpow_mul_one_add_div_cpow ν hx, integral_stripIntegrand_one_add_mul_I,
    hx2, hπ,
    show -(-I * x : ℂ) = I * x by ring, div_eq_mul_inv _ (Gamma _), mul_inv]
  refine mul_left_cancel₀ (exp_ne_zero (-((ν + 1 / 2) * π * I / 2))) ?_
  generalize exp (-((ν + 1 / 2) * π * I / 2)) = e₁ at hconst hE ⊢
  generalize exp (-((ν - 1 / 2) * π * I / 2)) = e₂ at hE ⊢
  generalize exp (-(ν * π * I / 2)) = e at hconst hE ⊢
  generalize (√π : ℂ)⁻¹ = r' at hr ⊢
  linear_combination
    (4 * r' * r' * e * exp (I * x) * (Gamma (ν + 1 / 2))⁻¹ * 2 ^ (ν - 1 / 2) * J) * hconst +
    (2 * r' * e * e * exp (I * x) * (Gamma (ν + 1 / 2))⁻¹ * 2 ^ (ν - 1 / 2) * J *
      (x / 2) ^ ν) * hr +
    (2 * r' * exp (I * x) * (Gamma (ν + 1 / 2))⁻¹ * 2 ^ (ν - 1 / 2) * J * (x / 2) ^ ν) * hE

/-- **DLMF 11.5.2** on the positive axis, for `re ν > 1/2`. -/
private theorem struveK_ofReal_eq_integral {ν : ℂ} (hν : 1 / 2 < ν.re) {x : ℝ} (hx : 0 < x) :
    struveK ν x = 2 * (x / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      ∫ t in Ioi (0 : ℝ), exp (-x * t) * (1 + (t : ℂ) ^ 2) ^ (ν - 1 / 2) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hw0 : -I * x ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hx0
  have hargx : arg (x : ℂ) = 0 := arg_ofReal_of_nonneg hx.le
  have hargw : arg (-I * x) = -(π / 2) := by
    rw [arg_neg_I_mul hx0 (by rw [hargx]; linarith [Real.pi_pos]), hargx, zero_sub]
  have hIw : I * (-I * x) = x := by linear_combination -(x : ℂ) * I_sq
  have hs : 0 < (ν - 1 / 2).re := by simpa using hν
  have hcontour := integral_stripIntegrand hs hx
  simp only [stripIntegrand_mul_I] at hcontour
  have hY := besselY_I_mul ν hw0 (by rw [hargw]; linarith [Real.pi_pos])
  have hL := struveL_eq_mul_struveH_I_mul ν (z := -I * x)
    (by rw [hIw, hargw, hargx, neg_add_cancel])
  have hM := struveM_eq_integral (ν := ν) (by linarith) (-I * x)
  have hMint : ∫ t in (0 : ℝ)..1, exp (-(-I * x * t)) * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) =
      ∫ u in (0 : ℝ)..1, stripIntegrand (ν - 1 / 2) x u := by
    simp only [stripIntegrand, neg_mul, neg_neg]
  have hpow : (-I * x / 2 : ℂ) ^ ν = exp (-(ν * π * I / 2)) * (x / 2) ^ ν := by
    rw [mul_div_assoc, neg_I_mul_cpow]
    rw [← ofReal_ofNat, ← ofReal_div, arg_ofReal_of_nonneg (by positivity)]
    linarith [Real.pi_pos]
  rw [hIw] at hY hL
  rw [struveM_def, hMint, hpow, hL] at hM
  have hK := besselK_neg_I_mul_eq (by linarith : -(1 / 2) < ν.re) hx
  have hE : exp (-(ν * π * I / 2)) * exp (ν * π * I / 2) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hE' : exp (-I * ν * π / 2) = exp (-(ν * π * I / 2)) := by ring_nf
  have hE₁ : exp ((ν + 1) * π * I / 2) = exp (ν * π * I / 2) * I := by
    rw [show (ν + 1) * π * I / 2 = ν * π * I / 2 + π / 2 * I by ring, exp_add,
      exp_pi_div_two_mul_I]
  rw [struveK_def, hcontour, mul_add, ← hK, hY, hE₁]
  rw [hE'] at hM
  set S := ∫ u in (0 : ℝ)..1, stripIntegrand (ν - 1 / 2) x u
  linear_combination (I * exp (ν * π * I / 2)) * hM -
    (struveH ν x + 2 * I * (x / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ * S) * hE +
    (exp (-(ν * π * I / 2)) * exp (ν * π * I / 2) * struveH ν x) * I_sq

/-! ### The formula for all orders in the right half-plane -/

/-- For `re z > 0` the integral `∫₀^∞ e^{−zt} (1 + t²)^s dt` converges absolutely for every
exponent `s`; at `s = ν − 1/2` it is the integral of DLMF 11.5.2. -/
theorem integrableOn_exp_neg_mul_mul_one_add_sq_cpow (s : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ s) (Ioi 0) :=
  (integrableOn_and_differentiable_integral hz).1 _

/-- **The Laplace integral of `𝐊_ν`** (DLMF 11.5.2): for every order `ν` and `re z > 0`,
`𝐊_ν(z) = 2(z/2)^ν/(√π Γ(ν + ½)) ∫₀^∞ e^{−zt} (1 + t²)^{ν−1/2} dt`. If `ν + ½` is a nonpositive
integer, both sides are `0`. -/
theorem struveK_eq_integral {ν : ℂ} {z : ℂ} (hz : 0 < z.re) :
    struveK ν z = 2 * (z / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      ∫ t in Ioi (0 : ℝ), exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ (ν - 1 / 2) := by
  have hsub : {w : ℂ | 0 < w.re} ⊆ slitPlane := fun w hw => .inl hw
  -- on the positive axis both sides are entire in `ν`
  have hreal {x : ℝ} (hx : 0 < x) : struveK ν x = 2 * (x / 2) ^ ν *
      ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ), exp (-x * t) * (1 + (t : ℂ) ^ 2) ^ (ν - 1 / 2) := by
    have hx0 : (x / 2 : ℂ) ≠ 0 := div_ne_zero (ofReal_ne_zero.2 hx.ne') two_ne_zero
    have hd : Differentiable ℂ fun μ : ℂ => 2 * (x / 2 : ℂ) ^ μ *
        ((√π : ℂ) * Gamma (μ + 1 / 2))⁻¹ *
          ∫ t in Ioi (0 : ℝ), exp (-x * t) * (1 + (t : ℂ) ^ 2) ^ (μ - 1 / 2) := by
      simp only [mul_inv]
      refine ((((differentiable_id.const_cpow (.inl hx0)).const_mul 2)).mul
        ((differentiable_one_div_Gamma.comp (by fun_prop :
          Differentiable ℂ fun μ : ℂ => μ + 1 / 2)).const_mul (√π : ℂ)⁻¹)).mul
        ((integrableOn_and_differentiable_integral (z := x) (by simpa using hx)).2.comp
          (by fun_prop : Differentiable ℂ fun μ : ℂ => μ - 1 / 2))
    exact congrFun ((differentiable_struveK_left (ofReal_ne_zero.2 hx.ne')).eq_of_ofReal_gt_eq
      hd (a := 1 / 2) fun t ht => struveK_ofReal_eq_integral (by simpa using ht) hx) ν
  -- both sides are holomorphic in `z`
  refine ((analyticOnNhd_struveK ν).differentiableOn.mono hsub).eqOn_of_frequently_ofReal_eq
    (g := fun z => 2 * (z / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      ∫ t in Ioi (0 : ℝ), exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ (ν - 1 / 2)) ?_
    (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt 0).isPreconnected
    (t₀ := 1) (by simp) ?_ hz
  · refine DifferentiableOn.mul (fun w hw => ?_) (TauCeti.differentiableOn_of_hasLaplace_re_gt
      fun w hw => TauCeti.hasLaplace_iff.2
        ⟨integrableOn_exp_neg_mul_mul_one_add_sq_cpow _ hw, rfl⟩)
    have hw2 : w / 2 ∈ slitPlane := .inl (by simpa using hw)
    exact ((((differentiableAt_id.div_const 2).cpow_const hw2).const_mul 2).mul_const
      _).differentiableWithinAt
  · exact (eventually_nhdsWithin_of_eventually_nhds
      ((lt_mem_nhds one_pos).mono fun x hx => hreal hx)).frequently

private theorem sinh_image_Ioi_zero : Real.sinh '' Ioi 0 = Ioi 0 := by
  simpa using Real.sinhOrderIso.image_Ioi 0

/-- The substitution `t = sinh u` in the integrand of DLMF 11.5.2 at `ν = 0`. -/
private theorem cosh_smul_exp_neg_mul_sinh (z : ℂ) (u : ℝ) :
    Real.cosh u • (exp (-z * (Real.sinh u : ℝ)) * (1 + ((Real.sinh u : ℝ) : ℂ) ^ 2) ^
      ((0 : ℂ) - 1 / 2)) = exp (-z * Real.sinh u) := by
  have hbase : (1 + ((Real.sinh u : ℝ) : ℂ) ^ 2) ^ ((0 : ℂ) - 1 / 2) =
      ((Real.cosh u : ℝ) : ℂ)⁻¹ := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_add, add_comm, ← Real.cosh_sq, ofReal_pow, ofReal_one,
      zero_sub, one_div, cpow_neg, sq_cpow_two_inv (by simpa using Real.cosh_pos u)]
  rw [hbase, real_smul, mul_left_comm, mul_inv_cancel₀
    (ofReal_ne_zero.2 (Real.cosh_pos u).ne'), mul_one]

/-- The integral of DLMF 11.5.3 converges absolutely for `re z > 0`. -/
theorem integrableOn_exp_neg_mul_sinh {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ => exp (-z * Real.sinh u)) (Ioi 0) := by
  have h := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_sinh u).hasDerivWithinAt) (Real.sinh_strictMono.monotone.monotoneOn
      _) (fun t : ℝ => exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ ((0 : ℂ) - 1 / 2))).1
    (sinh_image_Ioi_zero ▸ integrableOn_exp_neg_mul_mul_one_add_sq_cpow _ hz)
  simpa only [cosh_smul_exp_neg_mul_sinh] using h

/-- **DLMF 11.5.3**: `𝐊₀(z) = (2/π) ∫₀^∞ e^{−z sinh u} du` for `re z > 0`. -/
theorem struveK_zero_eq_integral {z : ℂ} (hz : 0 < z.re) :
    struveK 0 z = 2 / π * ∫ u in Ioi (0 : ℝ), exp (-z * Real.sinh u) := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_sinh u).hasDerivWithinAt) (Real.sinh_strictMono.monotone.monotoneOn
      (Ioi 0)) fun t : ℝ => exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ ((0 : ℂ) - 1 / 2)
  simp only [cosh_smul_exp_neg_mul_sinh, sinh_image_Ioi_zero] at h
  rw [struveK_eq_integral hz, h, cpow_zero, mul_one, zero_add, Gamma_one_half_eq_sqrt, ← ofReal_mul,
    Real.mul_self_sqrt Real.pi_pos.le, div_eq_mul_inv]

end Complex
