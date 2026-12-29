/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Generalized
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Basic.Real.Sign
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.Oscillatory

/-!
# Mellin transforms of oscillatory tails

For real `κ ≠ 0` the model integral `∫₁^∞ u^{w-1} e^{iκu} du` converges absolutely for `Re w < 0`
and conditionally for `0 ≤ Re w < 1`. Rotating the ray `[1, ∞)` to the vertical ray through `1`,
into the half-plane where `e^{iκu}` decays, gives
`oscTail κ w = i sgn(κ) e^{iκ} ∫₀^∞ (1 + i sgn(κ) y)^{w-1} e^{-|κ| y} dy`,
an entire function of `w` (DLMF §2.5(ii)). By `oscTail_eq_expIntegralE` this is the generalized
exponential integral of order `1 - w` at `-iκ`.

Let `f` take values in a complex Banach space and be locally integrable on `[1, ∞)`.
Suppose
`f(t) - e^{iκt^p} ∑_{k<n} b_k t^{-β_k} = O(t^{-Re β_n})` as `t → ∞` for every `n` (DLMF 2.5.18
with `κ ≠ 0`), where `p > 0` and `Re β_k` is unbounded above.
Subtracting `n` terms of the expansion and
integrating them through `oscTail` gives `mellinContOscTop f κ p b β n`, a holomorphic function on
`Re z < Re β_n` that agrees with the tail Mellin transform `∫₁^∞ t^{z-1} f(t) dt` where
`Re z < Re β_n` and `Re z < Re β_k` for every `k < n` with `b k ≠ 0`.
Together these continue the tail transform (DLMF's
`𝓜h₂` of 2.5.24) to an entire function.

## Main definitions

* `TauCeti.oscTail κ w`: the vertical-ray form of `∫₁^∞ u^{w-1} e^{iκu} du`.
* `TauCeti.mellinContOscTop f κ p b β n z`: the tail Mellin transform of `f` continued through
  `n` terms of its oscillatory expansion at `+∞`.

## Main results

* `TauCeti.oscTail_spec`: `oscTail κ` is entire and is the improper integral
  `lim_{T→∞} ∫₁^T u^{w-1} e^{iκu} du` for `Re w < 1`.
* `TauCeti.oscTail_neg_conj`, `TauCeti.oscTail_one`: `oscTail (-κ) (conj w) = conj (oscTail κ w)`
  and `oscTail κ 1 = i e^{iκ}/κ`.
* `TauCeti.oscTail_eq_integral`: for `κ ≠ 0` and `Re w < 0` the integral converges absolutely
  and equals `oscTail κ w`.
* `TauCeti.differentiableAt_mellinContOscTop`, `TauCeti.mellinContOscTop_eq_integral`: holomorphy
  on `Re z < Re β_n` and agreement there when `Re z < Re β_k` for each nonzero term.
* `TauCeti.mellinContOscTop_eq_of_lt`: any two truncations agree on their common domain.
* `TauCeti.exists_entire_mellinContOscTop`: the tail transform continues to an entire function,
  equal to `mellinContOscTop f κ p b β n` on `Re z < Re β_n` for every `n`.

## References

* [NIST DLMF], §2.5(ii), equations 2.5.18, 2.5.24 and 2.5.28.
* R. Wong, *Asymptotic Approximations of Integrals*, Academic Press, 1989, §III.2.

The contour rotation, the symmetry in `κ` and the continuation argument are adapted from
B. Braams, `lean-DLMF`, files `DLMFMathlib/Analysis/MellinOscillation.lean` and
`DLMF/AsymptoticApproximations/Mellin/Transforms.lean`.
-/

public noncomputable section

open Complex Filter Topology Asymptotics Set MeasureTheory Finset
open scoped Real ComplexConjugate

namespace TauCeti

/-- The model integral `∫₁^∞ u^{w-1} e^{iκu} du` for real `κ ≠ 0`, with the ray rotated to the
vertical through `1`: `i sgn(κ) e^{iκ} ∫₀^∞ (1 + i sgn(κ) y)^{w-1} e^{-|κ| y} dy`. It is entire
in `w` (`oscTail_spec`). -/
def oscTail (κ : ℝ) (w : ℂ) : ℂ :=
  I * Real.sign κ * cexp (κ * I) *
    ∫ y in Ioi (0 : ℝ), (1 + I * Real.sign κ * y) ^ (w - 1) * Real.exp (-|κ| * y)

/-- The vertical-ray formula for the model integral. -/
theorem oscTail_def (κ : ℝ) (w : ℂ) : oscTail κ w =
  I * Real.sign κ * cexp (κ * I) *
    ∫ y in Ioi (0 : ℝ), (1 + I * Real.sign κ * y) ^ (w - 1) * Real.exp (-|κ| * y) := (rfl)

/-- At zero frequency the vertical-ray formula vanishes. -/
@[simp] theorem oscTail_zero (w : ℂ) : oscTail 0 w = 0 := by simp [oscTail]

/-- Specializing the rotated Kummer–Laplace integral to the vertical ray gives both
integrability and the value of the oscillatory tail. -/
private theorem oscTail_ray {κ : ℝ} (hκ : κ ≠ 0) (w : ℂ) :
    IntegrableOn (fun y : ℝ => (1 + I * Real.sign κ * y) ^ (w - 1) * (Real.exp (-|κ| * y) : ℂ))
      (Ioi 0) ∧ oscTail κ w = cexp (κ * I) * kummerLaplace 0 (w - 1) (-(κ * I)) := by
  let θ := Real.sign κ * π / 2
  have hθ : |θ| ≤ π / 2 := by
    simp [θ, abs_div, abs_mul, Real.abs_sign_of_ne_zero hκ, abs_of_pos Real.pi_pos]
  have he : cexp (θ * I) = I * Real.sign κ := by
    rcases hκ.lt_or_gt with hn | hp
    · simp [θ, Real.sign_of_neg hn, exp_neg_pi_div_two_mul_I]
    · simp [θ, Real.sign_of_pos hp, exp_pi_div_two_mul_I]
  have hz : -(κ * I) * cexp (θ * I) = (|κ| : ℝ) := by
    rw [he, ← Real.self_mul_sign κ, ofReal_mul]
    linear_combination -(κ : ℂ) * Real.sign κ * I_sq
  have hre : 0 < (-(κ * I) * cexp (θ * I)).re := by
    rw [hz, ofReal_re]
    exact abs_pos.mpr hκ
  have hi := integrableOn_exp_neg_mul_mul_exp_mul_I_mul_pow_mul_one_add_cpow_Ioi 0 (w - 1)
    (hθ.trans_lt (half_lt_self Real.pi_pos)) hre
  have hk := kummerLaplace_eq_ray_integral_of_abs_le_of_re_mul_exp_mul_I_pos 0 (w - 1) hθ hre
  have hr (y : ℝ) : -(-(κ * I)) * (y * cexp (θ * I)) = ((-|κ| * y : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_neg, ← hz]
    ring
  simp only [hr, ← ofReal_exp, pow_zero, mul_one] at hi hk
  simp only [he, mul_comm (↑_ : ℂ) (I * _),
    mul_comm (↑(Real.exp _) : ℂ)] at hi hk
  exact ⟨hi, by rw [oscTail, hk]; ring⟩

/-- At nonzero frequency the vertical-ray integrand is integrable for every exponent. -/
theorem integrableOn_oscTail_integrand {κ : ℝ} (hκ : κ ≠ 0) (w : ℂ) :
    IntegrableOn (fun y : ℝ => (1 + I * Real.sign κ * y) ^ (w - 1) * (Real.exp (-|κ| * y) : ℂ))
      (Ioi 0) :=
  (oscTail_ray hκ w).1

/-- The oscillatory tail is the generalized exponential integral of order `1 - w`
at `-iκ`, including the common value zero at zero frequency. -/
theorem oscTail_eq_expIntegralE (κ : ℝ) (w : ℂ) :
    oscTail κ w = expIntegralE (1 - w) (-(κ * I)) := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp [expIntegralE_zero_right]
  have hz : -(κ * I) ∈ slitPlane := by simp [mem_slitPlane_iff, hκ]
  rw [(oscTail_ray hκ w).2, expIntegralE_eq_exp_neg_mul_kummerLaplace _ hz, neg_neg, neg_sub]

/-- The oscillatory tail is entire for every real frequency, including zero. -/
theorem differentiable_oscTail (κ : ℝ) : Differentiable ℂ (oscTail κ) := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · rw [show oscTail 0 = fun _ => 0 from funext oscTail_zero]
    exact differentiable_const 0
  rw [funext (oscTail_eq_expIntegralE κ)]
  have hz : -(κ * I) ∈ slitPlane := by simp [mem_slitPlane_iff, hκ]
  exact (differentiable_expIntegralE_left hz).comp (differentiable_id.const_sub 1)

/-- For `κ > 0` and `Re w < 1`, the integrals of `z^{w-1} e^{iκz}` over the top edge
`[1 + iR, R + iR]` and over the right edge `[R, R + iR]` of the rectangle tend to `0` as
`R → ∞`. -/
private theorem tendsto_integral_edges {κ : ℝ} (hκ : 0 < κ) {w : ℂ} (hw : w.re < 1) :
    Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R,
      ((x : ℂ) + R * I) ^ (w - 1) * cexp (κ * ((x : ℂ) + R * I) * I)) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R,
      ((R : ℂ) + y * I) ^ (w - 1) * cexp (κ * ((R : ℂ) + y * I) * I)) atTop (𝓝 0) := by
  set C := Real.exp (π * |w.im|)
  refine ⟨?_, ?_⟩
  · have ht : Tendsto (fun R : ℝ => C * (R ^ w.re * Real.exp (-κ * R))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero w.re κ hκ).const_mul C
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := one_pos.trans_le hR
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 1) (b := R) (C := C * R ^ (w.re - 1) * Real.exp (-κ * R))
      (f := fun x : ℝ => ((x : ℂ) + R * I) ^ (w - 1) * cexp (κ * ((x : ℂ) + R * I) * I))
      fun x _ => by
        have h := norm_cpow_mul_exp_mul_I_le_of_le_norm (κ := κ) (d := w - 1)
          (by simpa using sub_nonpos.mpr hw.le) hR0 (z := (x : ℂ) + R * I)
          (by simpa using im_le_norm ((x : ℂ) + R * I))
        simpa [C] using h
    rw [abs_of_nonneg (sub_nonneg.mpr hR)] at hb
    refine hb.trans ?_
    have he : R ^ w.re = R ^ (w.re - 1) * R := by
      rw [← Real.rpow_add_one hR0.ne']; congr 1; ring
    rw [he]
    nlinarith [mul_pos (mul_pos (Real.exp_pos (π * |w.im|)) (Real.rpow_pos_of_pos hR0 (w.re - 1)))
      (Real.exp_pos (-κ * R))]
  · have ht : Tendsto (fun R : ℝ => C * κ⁻¹ * R ^ (w.re - 1)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (y := 1 - w.re) (by linarith)).const_mul (C * κ⁻¹)
      simpa using h
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := one_pos.trans_le hR
    rw [show C * κ⁻¹ * R ^ (w.re - 1) = C * R ^ (w.re - 1) / κ by ring]
    refine norm_integral_le_of_exp_bound hκ hR0.le fun y _ => ?_
    have h := norm_cpow_mul_exp_mul_I_le_of_le_norm (κ := κ) (d := w - 1)
      (by simpa using sub_nonpos.mpr hw.le) hR0 (z := (R : ℂ) + y * I)
      (by simpa using re_le_norm ((R : ℂ) + y * I))
    simpa [C, neg_mul] using h

/-- For `κ > 0` and `Re w < 1`, rotating the ray `[1, ∞)` to the vertical through `1` shows that
`oscTail κ w` is the improper integral `lim_{T→∞} ∫₁^T u^{w-1} e^{iκu} du`. -/
private theorem tendsto_integral_oscTail_of_pos {κ : ℝ} (hκ : 0 < κ) {w : ℂ} (hw : w.re < 1) :
    Tendsto (fun T : ℝ => ∫ u in (1 : ℝ)..T, (u : ℂ) ^ (w - 1) * cexp (κ * u * I)) atTop
      (𝓝 (oscTail κ w)) := by
  let f : ℂ → ℂ := fun z => z ^ (w - 1) * cexp (κ * z * I)
  have htop : Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, f (x + R * I)) atTop (𝓝 0) :=
    (tendsto_integral_edges hκ hw).1
  have hright : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R, f (R + y * I)) atTop (𝓝 0) :=
    (tendsto_integral_edges hκ hw).2
  have hleft (y : ℝ) : f (1 + y * I) =
      cexp (κ * I) * ((1 + I * Real.sign κ * y) ^ (w - 1) * Real.exp (-|κ| * y)) := by
    simp only [f, Real.sign_of_pos hκ, abs_of_pos hκ, ofReal_one, mul_one]
    have he : (κ : ℂ) * (1 + y * I) * I = κ * I + ((-κ * y : ℝ) : ℂ) := by
      push_cast; linear_combination (κ : ℂ) * y * I_sq
    rw [he, exp_add, ← ofReal_exp, show (1 : ℂ) + y * I = 1 + I * y by ring]
    ring
  have hleftlim : Tendsto (fun R : ℝ => I * ∫ y in (0 : ℝ)..R, f (1 + y * I)) atTop
      (𝓝 (oscTail κ w)) := by
    simp_rw [hleft, intervalIntegral.integral_const_mul]
    simpa only [oscTail, Real.sign_of_pos hκ, ofReal_one, mul_one, mul_assoc, abs_of_pos hκ,
      id_eq] using
      (intervalIntegral_tendsto_integral_Ioi 0
        (integrableOn_oscTail_integrand hκ.ne' w) tendsto_id).const_mul (I * cexp (κ * I))
  have heq (R : ℝ) (hR : 1 ≤ R) : (∫ u in (1 : ℝ)..R, f u) =
      (I * ∫ y in (0 : ℝ)..R, f (1 + y * I)) +
        (∫ x in (1 : ℝ)..R, f (x + R * I)) - I * ∫ y in (0 : ℝ)..R, f (R + y * I) := by
    have hd : DifferentiableOn ℂ f (re ⁻¹' Icc 1 R) := fun z hz =>
      (((hasDerivAt_id z).cpow_const (c := w - 1)
        (Or.inl (one_pos.trans_le hz.1))).differentiableAt.mul (by fun_prop)).differentiableWithinAt
    have hr := integral_boundary_rect_eq_zero_of_differentiableOn f (1 : ℂ) ((R : ℂ) + R * I)
      (hd.mono fun z hz => by
        simp only [mem_reProdIm, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero] at hz
        simpa only [Set.mem_preimage, uIcc_of_le hR] using hz.1)
    simp only [one_re, one_im, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add, zero_mul, ofReal_zero,
      ofReal_one, smul_eq_mul] at hr
    linear_combination hr
  have ht := (hleftlim.add htop).sub (hright.const_mul I)
  simp only [add_zero, mul_zero, sub_zero] at ht
  exact ht.congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (heq R hR).symm)

/-- Reversing the sign of `κ` and conjugating the exponent conjugates `oscTail`. -/
theorem oscTail_neg_conj (κ : ℝ) (w : ℂ) : oscTail (-κ) (conj w) = conj (oscTail κ w) := by
  have hk (y : ℝ) : (1 + I * Real.sign (-κ) * y) ^ (conj w - 1) * (Real.exp (-|-κ| * y) : ℂ) =
      conj ((1 + I * Real.sign κ * y) ^ (w - 1) * (Real.exp (-|κ| * y) : ℂ)) := by
    have hslit : (1 : ℂ) + I * Real.sign κ * y ∈ slitPlane := Or.inl (by simp)
    have he : (1 : ℂ) + I * Real.sign (-κ) * y = conj (1 + I * Real.sign κ * y) := by
      simp only [Real.sign_neg, ofReal_neg, map_add, map_mul, map_one, conj_I, conj_ofReal]
      ring
    rw [he, conj_cpow _ _ (mem_slitPlane_iff_arg.mp hslit).1]
    simp only [map_sub, conj_conj, map_one, map_mul, conj_ofReal, abs_neg]
  have hphase : I * (Real.sign (-κ) : ℂ) * cexp ((-κ : ℝ) * I) =
      conj (I * Real.sign κ * cexp (κ * I)) := by
    simp only [Real.sign_neg, ofReal_neg, map_mul, conj_I, conj_ofReal, ← exp_conj]
    congr 1
    · ring
    · congr 1; ring
  unfold oscTail
  rw [map_mul, hphase, ← integral_conj]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun y _ => hk y)

/-- **The model oscillatory integral** (DLMF §2.5(ii)). For real `κ ≠ 0`, `oscTail κ` is entire
and is the improper integral `lim_{T→∞} ∫₁^T u^{w-1} e^{iκu} du` for `Re w < 1`. -/
theorem oscTail_spec {κ : ℝ} (hκ : κ ≠ 0) :
    Differentiable ℂ (oscTail κ) ∧ ∀ w : ℂ, w.re < 1 →
      Tendsto (fun T : ℝ => ∫ u in (1 : ℝ)..T, (u : ℂ) ^ (w - 1) * cexp (κ * u * I)) atTop
        (𝓝 (oscTail κ w)) := by
  refine ⟨differentiable_oscTail κ, fun w hw => ?_⟩
  rcases hκ.lt_or_gt with hneg | hpos
  · have hp := tendsto_integral_oscTail_of_pos (neg_pos.mpr hneg) (w := conj w) (by simpa using hw)
    have ht := continuous_conj.continuousAt.tendsto.comp hp
    rw [oscTail_neg_conj, conj_conj] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    simp only [Function.comp_apply, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hT] at hu
    simp only [map_mul, ← ofReal_cpow_conj (one_pos.trans_le hu.1).le, map_sub, map_one,
      conj_conj, ← exp_conj, map_neg, conj_ofReal, conj_I, ofReal_neg]
    ring_nf
  · exact tendsto_integral_oscTail_of_pos hpos hw

/-- The continued value at `w = 1` is `i e^{iκ}/κ`. -/
@[simp] theorem oscTail_one (κ : ℝ) : oscTail κ 1 = I * cexp (κ * I) / κ := by
  rw [oscTail_eq_expIntegralE, sub_self, expIntegralE_zero_left, neg_neg]
  simp only [div_eq_mul_inv, inv_neg, mul_inv_rev, inv_I]
  ring

/-- Absolute convergence and evaluation of the model integral for nonzero frequency
and `Re w < 0`. -/
theorem oscTail_eq_integral {κ : ℝ} (hκ : κ ≠ 0) {w : ℂ} (hw : w.re < 0) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (w - 1) * cexp (κ * u * I)) (Ioi 1) ∧
      oscTail κ w = ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (w - 1) * cexp (κ * u * I) := by
  have hi : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (w - 1) * cexp (κ * u * I)) (Ioi 1) := by
    simpa only [ofReal_mul] using integrableOn_cpow_mul_exp_mul_I_Ioi
      (γ := w - 1) (by simp; linarith) κ one_pos
  exact ⟨hi, tendsto_nhds_unique ((oscTail_spec hκ).2 w (by linarith))
    (intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id)⟩

/-- For `κ ≠ 0`, `p > 0` and `Re z < Re β`, the Mellin transform of `e^{iκt^p} t^{-β}`
restricted to `(1, ∞)` converges absolutely and equals `p⁻¹ oscTail κ ((z - β)/p)`. -/
theorem hasMellin_indicator_oscTail {κ p : ℝ} (hκ : κ ≠ 0) (hp : 0 < p)
    {z β : ℂ} (hz : z.re < β.re) :
    HasMellin ((Set.Ioi 1).indicator fun t : ℝ =>
      cexp (((κ * t ^ p : ℝ) : ℂ) * I) * (t : ℂ) ^ (-β)) z
      ((p : ℂ)⁻¹ * oscTail κ ((z - β) / p)) := by
  let g (u : ℝ) := cexp (κ * u * I)
  let f (t : ℝ) := cexp (((κ * t ^ p : ℝ) : ℂ) * I) * (t : ℂ) ^ (-β)
  have hw : ((z - β) / p).re < 0 := by
    rw [div_ofReal_re, sub_re]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hz) hp
  have h : HasMellin ((Set.Ioi 1).indicator g) ((z - β) / p) (oscTail κ ((z - β) / p)) := by
    rw [HasMellin, mellinConvergent_indicator_Ioi_iff zero_le_one,
      mellin_indicator_Ioi _ zero_le_one]
    exact ⟨(oscTail_eq_integral hκ hw).1, (oscTail_eq_integral hκ hw).2.symm⟩
  have ht := h.comp_rpow hp.ne'
  rw [sub_eq_add_neg z β, abs_of_pos hp] at ht
  have he : HasMellin ((Set.Ioi 1).indicator f) z (p⁻¹ • oscTail κ ((z + -β) / p)) := by
    refine (hasMellin_congr ?_).mp (ht.cpow_smul (a := -β))
    intro t ht
    have hiff : 1 < t ^ p ↔ 1 < t := by
      simp [Real.one_lt_rpow_iff_of_pos (Set.mem_Ioi.mp ht), hp, hp.not_gt]
    by_cases h1 : 1 < t <;> simp [Set.indicator, hiff, h1, f, g, ofReal_mul, mul_comm]
  simpa only [f, real_smul, ofReal_inv, sub_eq_add_neg] using he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The tail Mellin transform `∫₁^∞ t^{z-1} f(t) dt` of locally integrable `f` on `[1, ∞)`
with `p > 0` and an oscillatory expansion
`f(t) ~ e^{iκt^p} ∑ b_k t^{-β_k}` at `+∞` (DLMF 2.5.18, `κ ≠ 0`), continued through `n` terms of
the expansion; it is holomorphic on `Re z < Re β_n` (`differentiableAt_mellinContOscTop`). -/
def mellinContOscTop (f : ℝ → E) (κ p : ℝ) (b : ℕ → E) (β : ℕ → ℂ) (n : ℕ) (z : ℂ) : E :=
  (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) •
      (f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) • ∑ k ∈ range n, (t : ℂ) ^ (-β k) • b k)) +
    (p : ℂ)⁻¹ • ∑ k ∈ range n, oscTail κ ((z - β k) / p) • b k

/-- The finite subtraction formula for the continued tail. -/
theorem mellinContOscTop_def (f : ℝ → E) (κ p : ℝ) (b : ℕ → E) (β : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    mellinContOscTop f κ p b β n z =
  (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) •
      (f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) • ∑ k ∈ range n, (t : ℂ) ^ (-β k) • b k)) +
    (p : ℂ)⁻¹ • ∑ k ∈ range n, oscTail κ ((z - β k) / p) • b k := (rfl)

/-- The oscillatory model sum `e^{iκt^p} ∑_{k<n} b_k t^{-β_k}` is continuous on `[1, ∞)`. -/
private theorem continuousOn_oscModel (κ p : ℝ) (b : ℕ → E) (β : ℕ → ℂ) (n : ℕ) :
    ContinuousOn (fun t : ℝ => cexp (((κ * t ^ p : ℝ) : ℂ) * I) •
      ∑ k ∈ range n, (t : ℂ) ^ (-β k) • b k) (Ici 1) := by
  refine ContinuousOn.smul (fun t ht => ?_) ?_
  · exact ((continuous_exp.comp (continuous_ofReal.mul continuous_const)).continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
        (Or.inl (one_pos.trans_le ht).ne')))).continuousWithinAt
  · exact (continuousOn_sum_cpow_smul (fun k => -β k) b n).mono (Ici_subset_Ioi.mpr one_pos)

/-- **Holomorphy of the continued tail transform.** If
`f(t) - e^{iκt^p} ∑_{k<n} b_k t^{-β_k} = O(t^{-Re β_n})`, then `mellinContOscTop f κ p b β n` is
holomorphic at every `z` with `Re z < Re β_n`. -/
theorem differentiableAt_mellinContOscTop {f : ℝ → E} {κ p : ℝ} {b : ℕ → E} {β : ℕ → ℂ} {n : ℕ}
    (hexp : (fun t : ℝ => f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) •
      ∑ k ∈ range n, (t : ℂ) ^ (-β k) • b k) =O[atTop] fun t => t ^ (-(β n).re))
    {z : ℂ} (hz : z.re < (β n).re) :
    DifferentiableAt ℂ (mellinContOscTop f κ p b β n) z := by
  set r : ℝ → E := fun t => f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) •
    ∑ k ∈ range n, (t : ℂ) ^ (-β k) • b k
  have hint : DifferentiableAt ℂ (fun w : ℂ => ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (w - 1) • r t) z := by
    by_cases h : ∃ w, MellinConvergent ((Set.Ioi 1).indicator r) w
    · obtain ⟨w, hw⟩ := h
      have ho : (Set.Ioi 1).indicator r =O[atTop] fun t => t ^ (-(β n).re) := by
        refine hexp.congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_gt_atTop 1] with t ht
        exact (Set.indicator_of_mem ht r).symm
      have hd := differentiableAt_integral_Ioi_cpow_smul_of_isBigO hw.locallyIntegrableOn ho hz
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [Set.indicator_of_mem ht]
    push Not at h
    simp only [mellinConvergent_indicator_Ioi_iff zero_le_one] at h
    simp_rw [fun w => integral_undef (h w)]
    exact differentiableAt_const _
  refine hint.add (DifferentiableAt.const_smul (DifferentiableAt.fun_sum fun k _ =>
    (((differentiable_oscTail κ) _).comp z
      ((differentiableAt_id.sub_const _).div_const _)).smul_const _) _)

variable [CompleteSpace E]

/-- **Agreement with the tail transform.** For locally integrable `f`, nonzero frequency
and `p > 0`, the order-`n` estimate alone gives absolute convergence and agreement when
`Re z < Re β_n` and `Re z < Re β_k` for every `k < n` with `b k ≠ 0`. -/
theorem mellinContOscTop_eq_integral {f : ℝ → E} {κ p : ℝ} {b : ℕ → E} {β : ℕ → ℂ} (hκ : κ ≠ 0)
    (hp : 0 < p) (hf : LocallyIntegrableOn f (Ici 1))
    {n : ℕ}
    (hexp : (fun t : ℝ => f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) •
      ∑ k ∈ range n, (t : ℂ) ^ (-β k) • b k) =O[atTop] fun t => t ^ (-(β n).re))
    {z : ℂ} (hz : z.re < (β n).re) (hb : ∀ k < n, b k ≠ 0 → z.re < (β k).re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) • f t) (Ioi 1) ∧
      mellinContOscTop f κ p b β n z = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) • f t := by
  set r : ℝ → E := fun t => f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) •
    ∑ k ∈ range n, (t : ℂ) ^ (-β k) • b k
  have hloc : LocallyIntegrableOn r (Ici 1) :=
    hf.sub ((continuousOn_oscModel κ p b β n).locallyIntegrableOn measurableSet_Ici)
  have hlocal := hloc.indicator_of_isClosed measurableSet_Ici.nullMeasurableSet
    isOpen_Ioi.isLocallyClosed isClosed_Ici (Set.inter_subset_right (s := Set.Ioi (0 : ℝ))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact fun hn => (hn ht).elim)
  have hrem := integrableOn_Ioi_cpow_smul_of_isBigO hlocal
    (hexp.congr' (by
      filter_upwards [eventually_ge_atTop 1] with t ht
      exact (Set.indicator_of_mem (Set.mem_Ici.mpr ht) r).symm) EventuallyEq.rfl) hz
  let g (k : ℕ) := (Set.Ioi 1).indicator fun t : ℝ =>
    cexp (((κ * t ^ p : ℝ) : ℂ) * I) * (t : ℂ) ^ (-β k)
  have hmod (k : ℕ) (hk : k ∈ range n) : HasMellin (fun t => g k t • b k) z
      ((p : ℂ)⁻¹ • (oscTail κ ((z - β k) / p) • b k)) := by
    by_cases h : b k = 0
    · simp [h, HasMellin, MellinConvergent, mellin]
    have hm := hasMellin_indicator_oscTail hκ hp (hb k (mem_range.mp hk) h)
    rw [← mul_smul, ← hm.2, HasMellin, MellinConvergent, mellin]
    simp only [← mul_smul]
    exact ⟨Integrable.smul_const hm.1 _, integral_smul_const _ _⟩
  let F (t : ℝ) := cexp (((κ * t ^ p : ℝ) : ℂ) * I) • ∑ k ∈ range n, (t : ℂ) ^ (-β k) • b k
  have hsum := HasMellin.finsetSum hmod
  have he : (fun t => ∑ k ∈ range n, g k t • b k) = (Set.Ioi 1).indicator F := by
    funext t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · simp only [g, Set.indicator_of_mem ht, F, smul_sum, mul_smul]
    · simp [g, ht]
  rw [he, ← smul_sum, HasMellin, mellinConvergent_indicator_Ioi_iff zero_le_one,
    mellin_indicator_Ioi _ zero_le_one] at hsum
  have hr : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) • (f t - F t)) (Ioi 1) :=
    hrem.congr_fun (fun t ht => by
      simp only [Set.indicator_of_mem (Set.Ioi_subset_Ici_self ht), r, F]) measurableSet_Ioi
  have hsplit (t : ℝ) : (t : ℂ) ^ (z - 1) • f t =
      (t : ℂ) ^ (z - 1) • (f t - F t) + (t : ℂ) ^ (z - 1) • F t := by
    rw [smul_sub, sub_add_cancel]
  simp_rw [hsplit]
  exact ⟨hr.add hsum.1, by rw [integral_add hr hsum.1, hsum.2]; rfl⟩

/-- For locally integrable `f` on `[1, ∞)`, `κ ≠ 0` and `p > 0`, two truncations agree on the
overlap of their half-planes assuming only the two indicated remainder bounds. -/
theorem mellinContOscTop_eq_of_lt {f : ℝ → E} {κ p : ℝ} {b : ℕ → E} {β : ℕ → ℂ} (hκ : κ ≠ 0)
    (hp : 0 < p) (hf : LocallyIntegrableOn f (Ici 1)) {n m : ℕ}
    (hexpn : (fun t : ℝ => f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) •
      ∑ k ∈ range n, (t : ℂ) ^ (-β k) • b k) =O[atTop] fun t => t ^ (-(β n).re))
    (hexpm : (fun t : ℝ => f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) •
      ∑ k ∈ range m, (t : ℂ) ^ (-β k) • b k) =O[atTop] fun t => t ^ (-(β m).re))
    {z : ℂ} (hn : z.re < (β n).re) (hm : z.re < (β m).re) :
    mellinContOscTop f κ p b β n z = mellinContOscTop f κ p b β m z := by
  set A := mellinContOscTop f κ p b β
  set U : Set ℂ := {z | z.re < min (β n).re (β m).re}
  have hopen : IsOpen U := isOpen_lt continuous_re continuous_const
  have han (k : ℕ) (hexp : (fun t : ℝ => f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) •
      ∑ j ∈ range k, (t : ℂ) ^ (-β j) • b j) =O[atTop] fun t => t ^ (-(β k).re))
      (hk : ∀ v ∈ U, v.re < (β k).re) : AnalyticOnNhd ℂ (A k) U :=
    (show DifferentiableOn ℂ (A k) U from fun v hv =>
      (differentiableAt_mellinContOscTop hexp (hk v hv)).differentiableWithinAt).analyticOnNhd hopen
  obtain ⟨c, hc⟩ := ((range (max n m + 1)).image fun k => (β k).re).bddBelow
  have hwk (v : ℂ) (hv : v.re < c) (N : ℕ) (hN : N ≤ max n m) : ∀ k ≤ N, v.re < (β k).re :=
    fun k hk => hv.trans_le (hc (mem_image_of_mem _ (mem_range.2 (by omega))))
  set w : ℂ := ((c - 1 : ℝ) : ℂ)
  have hw0 : w.re < c := by simp [w]
  have he : A n =ᶠ[𝓝 w] A m := by
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hw0] with v hv
    have hn := hwk v hv n (le_max_left _ _)
    have hm := hwk v hv m (le_max_right _ _)
    exact (mellinContOscTop_eq_integral hκ hp hf hexpn (hn n le_rfl)
        (fun k hk _ => hn k hk.le)).2.trans
      (mellinContOscTop_eq_integral hκ hp hf hexpm (hm m le_rfl)
        (fun k hk _ => hm k hk.le)).2.symm
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (han n hexpn fun v hv => hv.trans_le (min_le_left _ _))
    (han m hexpm fun v hv => hv.trans_le (min_le_right _ _))
    (convex_halfSpace_re_lt _).isPreconnected
    (lt_min (hwk w hw0 n (le_max_left _ _) n le_rfl) (hwk w hw0 m (le_max_right _ _) m le_rfl))
    he (lt_min hn hm)

/-- **Entire continuation of an oscillatory tail transform** (DLMF §2.5(ii), 2.5.18 with
`κ ≠ 0`). If `f` is locally integrable on `[1, ∞)` and
`f(t) - e^{iκt^p} ∑_{k<n} b_k t^{-β_k} = O(t^{-Re β_n})` as `t → ∞` for every `n`, with `p > 0`
and `Re β_k` unbounded above (monotonicity is not needed), then the tail Mellin transform
`∫₁^∞ t^{z-1} f(t) dt`, defined for `Re z < Re β₀`, continues to an entire function, which
equals `mellinContOscTop f κ p b β n` on `Re z < Re β_n` for every `n`. -/
theorem exists_entire_mellinContOscTop {f : ℝ → E} {κ p : ℝ} {b : ℕ → E} {β : ℕ → ℂ} (hκ : κ ≠ 0)
    (hp : 0 < p) (hf : LocallyIntegrableOn f (Ici 1))
    (hβtop : ¬ BddAbove (Set.range fun k => (β k).re))
    (hexp : ∀ N, (fun t : ℝ => f t - cexp (((κ * t ^ p : ℝ) : ℂ) * I) •
      ∑ k ∈ range N, (t : ℂ) ^ (-β k) • b k) =O[atTop] fun t => t ^ (-(β N).re)) :
    ∃ F : ℂ → E, Differentiable ℂ F ∧
      (∀ n, EqOn F (mellinContOscTop f κ p b β n) {z | z.re < (β n).re}) ∧
      ∀ z : ℂ, z.re < (β 0).re → F z = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) • f t := by
  set A := mellinContOscTop f κ p b β
  let U (n : ℕ) := {z : ℂ | z.re < (β n).re}
  have hex (z : ℂ) : ∃ n, z.re < (β n).re := by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.mp hβtop z.re
    exact ⟨n, hn⟩
  let F := Set.liftCover U (fun n z => A n z)
    (fun n m _ hn hm => mellinContOscTop_eq_of_lt hκ hp hf (hexp n) (hexp m) hn hm)
    (Set.iUnion_eq_univ_iff.mpr hex)
  have key (n : ℕ) : EqOn F (A n) (U n) := fun _ hz => Set.liftCover_of_mem hz
  refine ⟨F, fun z => ?_, key, fun z hz => (key 0 hz).trans
    (mellinContOscTop_eq_integral hκ hp hf (hexp 0) hz (by simp)).2⟩
  obtain ⟨n, hn⟩ := hex z
  exact (differentiableAt_mellinContOscTop (hexp n) hn).congr_of_eventuallyEq
    ((key n).eventuallyEq_of_mem ((isOpen_lt continuous_re continuous_const).mem_nhds hn))

end TauCeti
