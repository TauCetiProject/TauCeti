/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import TauCeti.Analysis.Complex.QuasiPeriodic.Fourier
public import TauCeti.Analysis.SpecialFunctions.Mathieu.Floquet.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Fourier series of Floquet solutions of Mathieu's equation

A Floquet solution of Mathieu's equation `w'' + (a - 2q cos 2z) w = 0` with Floquet exponent `ν`
is an entire solution with `w (z + π) = e^{iπν} w z`. Then `e^{-iνz} w z` is entire and
`π`-periodic, so `w` has the Fourier expansion

  `w z = ∑_{n ∈ ℤ} c_{2n} e^{i(ν+2n)z}`,  `c_{2n} = (1/π) ∫₀^π e^{-i(ν+2n)x} w(x) dx`,

which converges absolutely and locally uniformly on `ℂ` (DLMF 28.2.18). Substituting the series into
the equation gives the three-term recurrence (DLMF 28.2.19)

  `(a - (ν + 2n)²) c_{2n} - q (c_{2n-2} + c_{2n+2}) = 0`.

Conversely (DLMF 28.2.20), every nontrivial bounded solution of the recurrence is the
coefficient sequence of a Floquet solution with exponent `ν`. Boundedness and the recurrence force
the coefficients to decay faster than every exponential, so the series can be differentiated
termwise on all of `ℂ`.

We index the coefficient `c_{2n}` by `n : ℤ`.

## Main definitions

* `TauCeti.mathieuFloquetCoeff ν w n`: the Fourier coefficient
  `(1/π) ∫₀^π e^{-i(ν+2n)x} w(x) dx`.

## Main results

* `TauCeti.hasSum_mathieuFloquetCoeff`: the Fourier expansion of an entire function with
  `w (z + π) = e^{iπν} w z`.
* `TauCeti.summable_norm_mathieuFloquetCoeff_mul_exp`: the coefficients decay faster than every
  exponential.
* `TauCeti.hasSumLocallyUniformlyOn_mathieuFloquetCoeff`,
  `TauCeti.summable_norm_mathieuFloquetCoeff_mul_cexp`: locally uniform and absolute
  convergence of the expansion.
* `TauCeti.mathieuFloquetCoeff_eq_of_hasSum`: recovery of coefficients from a real-line expansion.
* `TauCeti.summable_norm_mul_exp_of_mathieu_recurrence`: decay of bounded recurrence solutions.
* `TauCeti.mathieuFloquetCoeff_recurrence`: the recurrence DLMF 28.2.19.
* `TauCeti.exists_mathieuFloquet_of_recurrence`: the converse DLMF 28.2.20.

## References

* NIST Digital Library of Mathematical Functions, §28.2(iv),
  <https://dlmf.nist.gov/28.2.iv>, equations 28.2.14–28.2.20.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §§19.4, 19.41, pp. 412–414.
* The proofs follow B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
  `DLMF/Mathieu/Properties/Floquet.lean`, with the Fourier expansion taken from the twisted
  Fourier series of quasi-periodic entire functions.
-/

public section

open Complex Filter Metric Set Topology
open scoped Real

namespace TauCeti

variable {a q ν : ℂ} {w : ℂ → ℂ}

/-- The Fourier coefficient `c_{2n} = (1/π) ∫₀^π e^{-i(ν+2n)x} w(x) dx` of a function `w` with
respect to the Floquet exponent `ν` (DLMF 28.2.18). -/
noncomputable def mathieuFloquetCoeff (ν : ℂ) (w : ℂ → ℂ) (n : ℤ) : ℂ :=
  (π : ℂ)⁻¹ * ∫ x in (0 : ℝ)..π, cexp (-(I * (ν + 2 * n) * x)) * w x

/-- Integral formula for the Floquet coefficient indexed by `n`. -/
theorem mathieuFloquetCoeff_eq_integral (ν : ℂ) (w : ℂ → ℂ) (n : ℤ) :
    mathieuFloquetCoeff ν w n =
      (π : ℂ)⁻¹ * ∫ x in (0 : ℝ)..π, cexp (-(I * (ν + 2 * n) * x)) * w x := (rfl)

/-- The Fourier coefficients of the zero function vanish. -/
@[simp]
theorem mathieuFloquetCoeff_zero (ν : ℂ) (n : ℤ) : mathieuFloquetCoeff ν 0 n = 0 := by
  simp [mathieuFloquetCoeff]

/-- Scaling a function scales each Floquet coefficient by the same factor. -/
@[simp]
theorem mathieuFloquetCoeff_smul (ν b : ℂ) (w : ℂ → ℂ) (n : ℤ) :
    mathieuFloquetCoeff ν (b • w) n = b * mathieuFloquetCoeff ν w n := by
  simp only [mathieuFloquetCoeff, Pi.smul_apply, smul_eq_mul, mul_left_comm _ b,
    intervalIntegral.integral_const_mul]

/-- Floquet coefficients are additive on functions interval-integrable on `[0, π]`. -/
theorem mathieuFloquetCoeff_add {v : ℂ → ℂ}
    (hw : IntervalIntegrable (fun x : ℝ => w x) MeasureTheory.volume 0 π)
    (hv : IntervalIntegrable (fun x : ℝ => v x) MeasureTheory.volume 0 π) (n : ℤ) :
    mathieuFloquetCoeff ν (w + v) n = mathieuFloquetCoeff ν w n + mathieuFloquetCoeff ν v n := by
  have he : ContinuousOn (fun x : ℝ => cexp (-(I * (ν + 2 * n) * x))) (uIcc (0 : ℝ) π) :=
    ((continuous_const.mul continuous_ofReal).neg.cexp).continuousOn
  simp only [mathieuFloquetCoeff, Pi.add_apply, mul_add (cexp _)]
  rw [intervalIntegral.integral_add (hw.continuousOn_mul he) (hv.continuousOn_mul he), mul_add]

private theorem pi_ne_zero' : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

/-- `mathieuFloquetCoeff` as the twisted Fourier coefficient of the `1`-periodic function
`z ↦ e^{-iπνz} w(πz)`. -/
theorem mathieuFloquetCoeff_eq_twistedFourierCoeff (ν : ℂ) (w : ℂ → ℂ) (n : ℤ) :
    mathieuFloquetCoeff ν w n =
      twistedFourierCoeff 0 (fun z => cexp (-(π * I * ν * z)) * w (π * z)) n := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ => cexp (-(I * (ν + 2 * n) * x)) * w x) (a := 0) (b := 1) Real.pi_ne_zero
  simp only [mul_zero, mul_one, Complex.real_smul, ofReal_inv] at h
  rw [twistedFourierCoeff_eq_integral, mathieuFloquetCoeff, ← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [ofReal_mul, ofReal_zero, add_zero, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private theorem differentiable_floquetTwist (hw : Differentiable ℂ w) :
    Differentiable ℂ fun z => cexp (-(π * I * ν * z)) * w (π * z) :=
  ((differentiable_id.const_mul _).neg.cexp).mul (hw.comp (differentiable_id.const_mul _))

private theorem floquetTwist_add_one (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) (z : ℂ) :
    cexp (-(π * I * ν * (z + 1))) * w (π * (z + 1)) =
      cexp (2 * π * I * (0 : ℝ)) * (cexp (-(π * I * ν * z)) * w (π * z)) := by
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_add, mul_one, hper,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- **Fourier expansion of a Floquet solution** (DLMF 28.2.18). An entire function with
`w (z + π) = e^{iπν} w z` is the sum of its series `∑ c_{2n} e^{i(ν+2n)z}`. -/
theorem hasSum_mathieuFloquetCoeff (hw : Differentiable ℂ w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) (z : ℂ) :
    HasSum (fun n : ℤ => mathieuFloquetCoeff ν w n * cexp (I * (ν + 2 * n) * z)) (w z) := by
  have hsum := (hasSum_twistedFourierCoeff (differentiable_floquetTwist hw)
    (floquetTwist_add_one hper) (z / π)).mul_left (cexp (I * ν * z))
  have hrhs : cexp (I * ν * z) * (cexp (-(π * I * ν * (z / π))) * w (π * (z / π))) = w z := by
    simp only [mul_div_cancel₀ _ pi_ne_zero', ← mul_assoc, ← Complex.exp_add]
    rw [show I * ν * z + -(π * I * ν * (z / π)) = 0 by field_simp; ring, Complex.exp_zero,
      one_mul]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [mathieuFloquetCoeff_eq_twistedFourierCoeff, mul_left_comm, ← Complex.exp_add]
  congr 2
  field_simp
  push_cast
  ring

private theorem exp_two_mul_abs_le (n : ℤ) (R : ℝ) :
    Real.exp (2 * |(n : ℝ)| * R) ≤
      Real.exp (2 * n * R) + Real.exp (-(2 * n * R)) := by
  rcases abs_cases (n : ℝ) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [h]
    exact (le_of_eq (by ring_nf)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- The Fourier coefficients of a Floquet solution decay faster than every exponential:
`∑ |c_{2n}| e^{2|n|R} < ∞` for every real `R`. -/
theorem summable_norm_mathieuFloquetCoeff_mul_exp (hw : Differentiable ℂ w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) (R : ℝ) :
    Summable fun n : ℤ => ‖mathieuFloquetCoeff ν w n‖ * Real.exp (2 * |(n : ℝ)| * R) := by
  have hexp : ∀ (y : ℝ) (n : ℤ), Real.exp (-2 * π * n * (-y / π)) = Real.exp (2 * n * y) := by
    intro y n
    congr 1
    field_simp
  have hp := summable_norm_twistedFourierCoeff_mul_exp (differentiable_floquetTwist hw)
    (floquetTwist_add_one hper) (-R / π)
  have hm := summable_norm_twistedFourierCoeff_mul_exp (differentiable_floquetTwist hw)
    (floquetTwist_add_one hper) (-(-R) / π)
  simp only [hexp, ← mathieuFloquetCoeff_eq_twistedFourierCoeff] at hp hm
  refine (hp.add hm).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rw [← mul_add]
  gcongr
  simpa [neg_mul, mul_neg] using exp_two_mul_abs_le n R

/-! ### Series `∑ c n e^{i(ν+2n)z}` with superexponentially decaying coefficients -/

section Series

variable {c : ℤ → ℂ}

private theorem norm_floquetFrequency_le (ν : ℂ) (n : ℤ) :
    ‖ν + 2 * n‖ ≤ ‖ν‖ + 2 * |(n : ℝ)| :=
  (norm_add_le _ _).trans (by simp)

private theorem norm_mul_cexp_le (n : ℤ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖c n * cexp (I * (ν + 2 * n) * z)‖ ≤
      Real.exp (‖ν‖ * R) * (‖c n‖ * Real.exp (2 * |(n : ℝ)| * R)) := by
  have h : ‖cexp (I * (ν + 2 * n) * z)‖ ≤ Real.exp (‖ν‖ * R) * Real.exp (2 * |(n : ℝ)| * R) := by
    rw [← Real.exp_add]
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    have hn := norm_floquetFrequency_le ν n
    calc ‖I * (ν + 2 * n) * z‖ = ‖ν + 2 * n‖ * ‖z‖ := by simp
      _ ≤ (‖ν‖ + 2 * |(n : ℝ)|) * R := by gcongr
      _ = _ := by ring
  rw [norm_mul]
  calc ‖c n‖ * ‖cexp (I * (ν + 2 * n) * z)‖ ≤
        ‖c n‖ * (Real.exp (‖ν‖ * R) * Real.exp (2 * |(n : ℝ)| * R)) := by gcongr
    _ = _ := by ring

private theorem summable_mul_cexp
    (hc : ∀ R : ℝ, Summable fun n : ℤ => ‖c n‖ * Real.exp (2 * |(n : ℝ)| * R)) (z : ℂ) :
    Summable fun n : ℤ => ‖c n * cexp (I * (ν + 2 * n) * z)‖ :=
  ((hc ‖z‖).mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) fun n =>
    norm_mul_cexp_le n le_rfl

private theorem hasSumLocallyUniformlyOn_mul_cexp
    (hc : ∀ R : ℝ, Summable fun n : ℤ => ‖c n‖ * Real.exp (2 * |(n : ℝ)| * R)) :
    HasSumLocallyUniformlyOn (fun n z => c n * cexp (I * (ν + 2 * n) * z))
      (fun z => ∑' n : ℤ, c n * cexp (I * (ν + 2 * n) * z)) univ := by
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn,
    tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine (tendstoUniformlyOn_tsum ((hc R).mul_left (Real.exp (‖ν‖ * R))) fun n z hz => ?_).mono hR
  exact norm_mul_cexp_le n (mem_closedBall_zero_iff.mp hz)

private theorem hasDerivAt_mul_cexp (n : ℤ) (z : ℂ) :
    HasDerivAt (fun z => c n * cexp (I * (ν + 2 * n) * z))
      (c n * (I * (ν + 2 * n)) * cexp (I * (ν + 2 * n) * z)) z := by
  have h := (((hasDerivAt_id z).const_mul (I * (ν + 2 * n))).cexp).const_mul (c n)
  simp only [id, mul_one] at h
  convert h using 1
  ring

private theorem hasSum_deriv_mul_cexp
    (hc : ∀ R : ℝ, Summable fun n : ℤ => ‖c n‖ * Real.exp (2 * |(n : ℝ)| * R)) (z : ℂ) :
    HasSum (fun n : ℤ => c n * (I * (ν + 2 * n)) * cexp (I * (ν + 2 * n) * z))
      (deriv (fun z => ∑' n : ℤ, c n * cexp (I * (ν + 2 * n) * z)) z) := by
  have h := hasSum_deriv_of_summable_norm ((hc (‖z‖ + 1)).mul_left (Real.exp (‖ν‖ * (‖z‖ + 1))))
    (fun n => fun x _ => (hasDerivAt_mul_cexp (c := c) (ν := ν) n x).differentiableAt
      |>.differentiableWithinAt) isOpen_ball
    (fun n x hx => norm_mul_cexp_le n (mem_ball_zero_iff.mp hx).le)
    (mem_ball_zero_iff.mpr (lt_add_one _))
  exact h.congr_fun fun n => ((hasDerivAt_mul_cexp n z).deriv).symm

private theorem differentiable_tsum_mul_cexp
    (hc : ∀ R : ℝ, Summable fun n : ℤ => ‖c n‖ * Real.exp (2 * |(n : ℝ)| * R)) :
    Differentiable ℂ fun z => ∑' n : ℤ, c n * cexp (I * (ν + 2 * n) * z) := by
  have h := hasSumLocallyUniformlyOn_mul_cexp (ν := ν) hc
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h
  refine differentiableOn_univ.mp
    (h.differentiableOn (Eventually.of_forall fun s => ?_) isOpen_univ)
  exact DifferentiableOn.fun_sum fun n _ x _ =>
    (hasDerivAt_mul_cexp n x).differentiableAt.differentiableWithinAt

private theorem summable_mul_factor
    (hc : ∀ R : ℝ, Summable fun n : ℤ => ‖c n‖ * Real.exp (2 * |(n : ℝ)| * R)) (R : ℝ) :
    Summable fun n : ℤ => ‖c n * (I * (ν + 2 * n))‖ * Real.exp (2 * |(n : ℝ)| * R) := by
  refine ((hc (R + 1)).mul_left (‖ν‖ + 1)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  have hn : ‖ν + 2 * n‖ ≤ (‖ν‖ + 1) * Real.exp (2 * |(n : ℝ)|) := by
    have h1 := norm_floquetFrequency_le ν n
    have h2 := Real.add_one_le_exp (2 * |(n : ℝ)|)
    have h3 : 1 ≤ Real.exp (2 * |(n : ℝ)|) := Real.one_le_exp (by positivity)
    nlinarith [norm_nonneg ν]
  have he : Real.exp (2 * |(n : ℝ)| * (R + 1)) =
      Real.exp (2 * |(n : ℝ)|) * Real.exp (2 * |(n : ℝ)| * R) := by
    rw [← Real.exp_add]
    ring_nf
  rw [norm_mul, norm_mul, norm_I, one_mul, he]
  calc ‖c n‖ * ‖ν + 2 * n‖ * Real.exp (2 * |(n : ℝ)| * R) ≤
        ‖c n‖ * ((‖ν‖ + 1) * Real.exp (2 * |(n : ℝ)|)) * Real.exp (2 * |(n : ℝ)| * R) := by
        gcongr
    _ = _ := by ring

/-- Termwise evaluation of Mathieu's operator on the series `∑ c n e^{i(ν+2n)z}`. -/
private theorem hasSum_mathieu_tsum_mul_cexp
    (hc : ∀ R : ℝ, Summable fun n : ℤ => ‖c n‖ * Real.exp (2 * |(n : ℝ)| * R)) (z : ℂ) :
    HasSum (fun n : ℤ => ((a - (ν + 2 * n) ^ 2) * c n - q * (c (n - 1) + c (n + 1))) *
        cexp (I * (ν + 2 * n) * z))
      (deriv (deriv fun z => ∑' n : ℤ, c n * cexp (I * (ν + 2 * n) * z)) z +
        (a - 2 * q * Complex.cos (2 * z)) * ∑' n : ℤ, c n * cexp (I * (ν + 2 * n) * z)) := by
  set e : ℤ → ℂ := fun n => cexp (I * (ν + 2 * n) * z) with he
  have hd : deriv (fun z => ∑' n : ℤ, c n * cexp (I * (ν + 2 * n) * z)) =
      fun z => ∑' n : ℤ, c n * (I * (ν + 2 * n)) * cexp (I * (ν + 2 * n) * z) :=
    funext fun z => (hasSum_deriv_mul_cexp hc z).tsum_eq.symm
  have hdd := hasSum_deriv_mul_cexp (c := fun n => c n * (I * (ν + 2 * n))) (ν := ν)
    (summable_mul_factor hc) z
  rw [← hd] at hdd
  have hS := (summable_mul_cexp (ν := ν) hc z).of_norm.hasSum
  have hP : HasSum (fun n : ℤ => c (n - 1) * e n)
      (cexp (2 * I * z) * ∑' n : ℤ, c n * e n) := by
    refine (Equiv.addRight (1 : ℤ)).hasSum_iff.mp ((hS.mul_left (cexp (2 * I * z))).congr_fun
      fun n => ?_)
    simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right, he]
    push_cast
    rw [show I * (ν + 2 * (n + 1)) * z = 2 * I * z + I * (ν + 2 * n) * z by ring,
      Complex.exp_add]
    ring
  have hM : HasSum (fun n : ℤ => c (n + 1) * e n)
      (cexp (-(2 * I * z)) * ∑' n : ℤ, c n * e n) := by
    refine (Equiv.subRight (1 : ℤ)).hasSum_iff.mp ((hS.mul_left (cexp (-(2 * I * z)))).congr_fun
      fun n => ?_)
    simp only [Function.comp_apply, Equiv.subRight_apply, sub_add_cancel, he]
    push_cast
    rw [show I * (ν + 2 * (n - 1)) * z = -(2 * I * z) + I * (ν + 2 * n) * z by ring,
      Complex.exp_add]
    ring
  convert hdd.add ((hS.mul_left a).sub ((hP.add hM).mul_left q)) using 1
  · funext n
    simp only [he]
    linear_combination (-(c n * (ν + 2 * n) ^ 2 * e n)) * I_mul_I
  · have h2 : 2 * Complex.cos (2 * z) = cexp (2 * I * z) + cexp (-(2 * I * z)) := by
      rw [two_cos]
      ring_nf
    rw [show (a - 2 * q * Complex.cos (2 * z)) = a - q * (2 * Complex.cos (2 * z)) by ring, h2]
    simp only [he]
    ring

/-- A Floquet expansion on the real line determines the coefficients of `w`. -/
theorem mathieuFloquetCoeff_eq_of_hasSum
    (h : ∀ x : ℝ, HasSum (fun n : ℤ => c n * cexp (I * (ν + 2 * n) * x)) (w x)) :
    mathieuFloquetCoeff ν w = c := by
  have : Fact (0 < π) := ⟨Real.pi_pos⟩
  let f : AddCircle π → ℂ := fun x => ∑' n, AddCircle.fourier n x • c n
  have hf (x : ℝ) : f x = cexp (-(I * ν * x)) * w x := by
    refine HasSum.tsum_eq (((h x).mul_left (cexp (-(I * ν * x)))).congr_fun fun n => ?_)
    rw [AddCircle.fourier_coe_apply, smul_eq_mul, mul_left_comm, ← Complex.exp_add, mul_comm]
    congr 2
    field_simp
    ring
  have hc : Summable (‖c ·‖) := by simpa using (h 0).summable.norm
  have key : AddCircle.fourierCoeff f = c := AddCircle.fourierCoeff_tsum_fourier_smul hc
  refine Eq.trans ?_ key
  funext n
  rw [mathieuFloquetCoeff, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add,
    Complex.real_smul, one_div, ofReal_inv]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [hf, AddCircle.fourier_coe_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

end Series

/-- The Fourier expansion of a Floquet solution converges absolutely at every point. -/
theorem summable_norm_mathieuFloquetCoeff_mul_cexp (hw : Differentiable ℂ w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) (z : ℂ) :
    Summable fun n : ℤ => ‖mathieuFloquetCoeff ν w n * cexp (I * (ν + 2 * n) * z)‖ :=
  summable_mul_cexp (summable_norm_mathieuFloquetCoeff_mul_exp hw hper) z

private theorem tsum_mathieuFloquetCoeff (hw : Differentiable ℂ w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) :
    (fun z => ∑' n : ℤ, mathieuFloquetCoeff ν w n * cexp (I * (ν + 2 * n) * z)) = w :=
  funext fun z => (hasSum_mathieuFloquetCoeff hw hper z).tsum_eq

/-- The Fourier expansion of a Floquet solution converges locally uniformly on `ℂ`. -/
theorem hasSumLocallyUniformlyOn_mathieuFloquetCoeff (hw : Differentiable ℂ w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) :
    HasSumLocallyUniformlyOn
      (fun n z => mathieuFloquetCoeff ν w n * cexp (I * (ν + 2 * n) * z)) w univ := by
  simpa only [tsum_mathieuFloquetCoeff hw hper] using
    hasSumLocallyUniformlyOn_mul_cexp (ν := ν) (summable_norm_mathieuFloquetCoeff_mul_exp hw hper)

/-- **The Fourier coefficients of a Floquet solution satisfy the three-term recurrence**
`(a - (ν + 2n)²) c_{2n} - q (c_{2n-2} + c_{2n+2}) = 0` (DLMF 28.2.19). -/
theorem mathieuFloquetCoeff_recurrence (hw : IsMathieuSolution a q w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) (n : ℤ) :
    (a - (ν + 2 * n) ^ 2) * mathieuFloquetCoeff ν w n -
      q * (mathieuFloquetCoeff ν w (n - 1) + mathieuFloquetCoeff ν w (n + 1)) = 0 := by
  have hc := summable_norm_mathieuFloquetCoeff_mul_exp hw.differentiable hper
  have hS := tsum_mathieuFloquetCoeff hw.differentiable hper
  refine Eq.trans (congrFun (mathieuFloquetCoeff_eq_of_hasSum (ν := ν) (w := 0) (c := fun n =>
    (a - (ν + 2 * n) ^ 2) * mathieuFloquetCoeff ν w n -
      q * (mathieuFloquetCoeff ν w (n - 1) + mathieuFloquetCoeff ν w (n + 1))) fun x => ?_) n).symm
    (mathieuFloquetCoeff_zero ν n)
  have h := hasSum_mathieu_tsum_mul_cexp (a := a) (q := q) (ν := ν) hc x
  rw [hS, (hasSum_mathieuFloquetCoeff hw.differentiable hper x).tsum_eq,
    hw.deriv_deriv_add] at h
  exact h

/-- One step of the decay estimate: for large `|n|` the recurrence DLMF 28.2.19 bounds `|c_{2n}|`
by `θ / 2` times the sum of its two neighbours. -/
private theorem norm_le_of_recurrence {c : ℤ → ℂ}
    (hrec : ∀ n : ℤ, (a - (ν + 2 * n) ^ 2) * c n - q * (c (n - 1) + c (n + 1)) = 0)
    {θ : ℝ} (hθ0 : 0 < θ) {K : ℕ} (hK : ‖ν‖ + ‖a‖ + 2 * ‖q‖ / θ + 1 ≤ K) {n : ℤ}
    (hn : K ≤ n.natAbs) : ‖c n‖ ≤ θ / 2 * (‖c (n - 1)‖ + ‖c (n + 1)‖) := by
  have hn' : (K : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hn
  have h2n : 2 * |(n : ℝ)| - ‖ν‖ ≤ ‖ν + 2 * n‖ := by
    have h := norm_sub_le (ν + 2 * (n : ℂ)) ν
    rw [add_sub_cancel_left] at h
    have h2 : ‖(2 : ℂ) * n‖ = 2 * |(n : ℝ)| := by simp
    linarith
  have hqθ : 0 ≤ 2 * ‖q‖ / θ := by positivity
  have h1 : 1 ≤ ‖ν + 2 * n‖ := by linarith [norm_nonneg a, abs_nonneg (n : ℝ)]
  have hX2 : ‖ν + 2 * n‖ ≤ ‖ν + 2 * n‖ ^ 2 := le_self_pow₀ h1 two_ne_zero
  have h3 : ‖(ν + 2 * n) ^ 2‖ - ‖a‖ ≤ ‖a - (ν + 2 * n) ^ 2‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  rw [norm_pow] at h3
  have hA : 2 * ‖q‖ / θ ≤ ‖a - (ν + 2 * n) ^ 2‖ := by linarith
  have hApos : 0 < ‖a - (ν + 2 * n) ^ 2‖ := by linarith
  have hq : ‖q‖ ≤ θ / 2 * ‖a - (ν + 2 * n) ^ 2‖ := by
    rw [div_le_iff₀ hθ0] at hA
    linarith
  have h := congrArg norm (sub_eq_zero.mp (hrec n))
  rw [norm_mul, norm_mul] at h
  refine le_of_mul_le_mul_left ?_ hApos
  calc ‖a - (ν + 2 * n) ^ 2‖ * ‖c n‖ = ‖q‖ * ‖c (n - 1) + c (n + 1)‖ := h
    _ ≤ (θ / 2 * ‖a - (ν + 2 * n) ^ 2‖) * (‖c (n - 1)‖ + ‖c (n + 1)‖) :=
      mul_le_mul hq (norm_add_le _ _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- A solution of the recurrence DLMF 28.2.19 bounded by `B` satisfies
`|c_{2n}| θ^K ≤ B θ^{|n|}` for every `0 < θ ≤ 1`, with `K` depending on `θ`. -/
private theorem norm_mul_pow_le_of_recurrence {c : ℤ → ℂ}
    (hrec : ∀ n : ℤ, (a - (ν + 2 * n) ^ 2) * c n - q * (c (n - 1) + c (n + 1)) = 0)
    {θ B : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hB : ∀ n, ‖c n‖ ≤ B) {K : ℕ}
    (hK : ‖ν‖ + ‖a‖ + 2 * ‖q‖ / θ + 1 ≤ K) (n : ℤ) :
    ‖c n‖ * θ ^ K ≤ B * θ ^ n.natAbs := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hind : ∀ j : ℕ, ∀ n : ℤ, K + j ≤ n.natAbs → ‖c n‖ ≤ B * θ ^ j := by
    intro j
    induction j with
    | zero => intro n _; simpa using hB n
    | succ j ih =>
      intro n hn
      have h1 := ih (n - 1) (by omega)
      have h2 := ih (n + 1) (by omega)
      calc ‖c n‖ ≤ θ / 2 * (‖c (n - 1)‖ + ‖c (n + 1)‖) :=
            norm_le_of_recurrence hrec hθ0 hK (by omega)
        _ ≤ θ / 2 * (B * θ ^ j + B * θ ^ j) := by gcongr
        _ = B * θ ^ (j + 1) := by ring
  rcases le_or_gt K n.natAbs with h | h
  · calc ‖c n‖ * θ ^ K ≤ B * θ ^ (n.natAbs - K) * θ ^ K := by
          gcongr
          exact hind _ n (by omega)
      _ = B * θ ^ n.natAbs := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  · calc ‖c n‖ * θ ^ K ≤ B * θ ^ K := by gcongr; exact hB n
      _ ≤ B * θ ^ n.natAbs :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0.le hθ1 h.le) hB0

/-- A bounded solution of the recurrence DLMF 28.2.19 decays faster than every
exponential. -/
theorem summable_norm_mul_exp_of_mathieu_recurrence {c : ℤ → ℂ}
    (hc : ∃ B, ∀ n, ‖c n‖ ≤ B)
    (hrec : ∀ n : ℤ, (a - (ν + 2 * n) ^ 2) * c n - q * (c (n - 1) + c (n + 1)) = 0) (R : ℝ) :
    Summable fun n : ℤ => ‖c n‖ * Real.exp (2 * |(n : ℝ)| * R) := by
  set θ := Real.exp (-(2 * |R| + 1)) with hθ
  have hθ0 : 0 < θ := Real.exp_pos _
  have hθ1 : θ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg R])
  obtain ⟨B, hB⟩ := hc
  have hB0 := (norm_nonneg _).trans (hB 0)
  obtain ⟨K, hK⟩ := exists_nat_ge (‖ν‖ + ‖a‖ + 2 * ‖q‖ / θ + 1)
  have hgeo : Summable fun n : ℤ => Real.exp (-1) ^ n.natAbs :=
    Summable.of_nat_of_neg (by simp) (by simp)
  have hθK : 0 < θ ^ K := pow_pos hθ0 K
  refine (hgeo.mul_left (B / θ ^ K)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  have hexp : θ ^ n.natAbs * Real.exp (2 * |(n : ℝ)| * R) ≤ Real.exp (-1) ^ n.natAbs := by
    rw [hθ, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp,
      Nat.cast_natAbs, Int.cast_abs]
    nlinarith [mul_nonneg (abs_nonneg (n : ℝ)) (sub_nonneg.mpr (le_abs_self R))]
  calc ‖c n‖ * Real.exp (2 * |(n : ℝ)| * R) ≤
        B * θ ^ n.natAbs / θ ^ K * Real.exp (2 * |(n : ℝ)| * R) := by
        gcongr
        rw [le_div_iff₀ hθK]
        exact norm_mul_pow_le_of_recurrence hrec hθ0 hθ1 hB hK n
    _ = B / θ ^ K * (θ ^ n.natAbs * Real.exp (2 * |(n : ℝ)| * R)) := by ring
    _ ≤ _ := by gcongr

/-- **Converse to the recurrence** (DLMF 28.2.20). A nontrivial bounded solution `c` of
the recurrence `(a - (ν + 2n)²) c_{2n} - q (c_{2n-2} + c_{2n+2}) = 0` is the coefficient sequence
of a nontrivial Floquet solution `w z = ∑ c_{2n} e^{i(ν+2n)z}` of Mathieu's equation with
exponent `ν`. -/
theorem exists_mathieuFloquet_of_recurrence {c : ℤ → ℂ} (hc : ∃ B, ∀ n, ‖c n‖ ≤ B)
    (hrec : ∀ n : ℤ, (a - (ν + 2 * n) ^ 2) * c n - q * (c (n - 1) + c (n + 1)) = 0)
    (hc0 : c ≠ 0) :
    ∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ (∀ z, w (z + π) = cexp (π * I * ν) * w z) ∧
      mathieuFloquetCoeff ν w = c ∧
      ∀ z, HasSum (fun n : ℤ => c n * cexp (I * (ν + 2 * n) * z)) (w z) := by
  have hc' := summable_norm_mul_exp_of_mathieu_recurrence hc hrec
  set S : ℂ → ℂ := fun z => ∑' n : ℤ, c n * cexp (I * (ν + 2 * n) * z) with hS_def
  have hS : ∀ z, HasSum (fun n : ℤ => c n * cexp (I * (ν + 2 * n) * z)) (S z) :=
    fun z => (summable_mul_cexp hc' z).of_norm.hasSum
  have hSd : Differentiable ℂ S := differentiable_tsum_mul_cexp hc'
  have hper : ∀ z, S (z + π) = cexp (π * I * ν) * S z := by
    intro z
    rw [hS_def, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [mul_left_comm, ← Complex.exp_add,
      show I * (ν + 2 * n) * (z + π) = π * I * ν + I * (ν + 2 * n) * z + n * (2 * π * I) by
        ring, Complex.exp_add _ (n * (2 * π * I)), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcoeff : mathieuFloquetCoeff ν S = c :=
    mathieuFloquetCoeff_eq_of_hasSum fun x => hS x
  refine ⟨S, IsMathieuSolution.mk hSd fun z => ?_, fun h0 => hc0 ?_, hper, hcoeff, hS⟩
  · have h := hasSum_mathieu_tsum_mul_cexp (a := a) (q := q) (ν := ν) hc' z
    simp only [hrec, zero_mul] at h
    exact h.unique hasSum_zero
  · rw [← hcoeff, h0]
    funext n
    simp

end TauCeti
