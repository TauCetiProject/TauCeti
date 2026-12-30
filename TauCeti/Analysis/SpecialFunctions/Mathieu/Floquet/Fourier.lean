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
import TauCeti.Analysis.SpecialFunctions.Mathieu.FourierSeries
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

* `TauCeti.fourierCoeffOn_cexp_mul_eq_mathieuFloquetCoeff`: `mathieuFloquetCoeff ν w` is the
  sequence of Fourier coefficients on `[0, π]` of `x ↦ e^{-iνx} w(x)`.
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
* The file follows B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
  `DLMF/Mathieu/Properties/Floquet.lean`, with two differences. The Fourier expansion is taken from
  the twisted Fourier series of quasi-periodic entire functions. The recurrence, its converse and
  the recovery of the coefficients are deduced from
  `TauCeti.IsMathieuSolution.isMathieuRecurrence_fourierCoeffOn`,
  `TauCeti.IsMathieuRecurrence.isMathieuSolution_tsum` and
  `TauCeti.fourierCoeffOn_tsum_mul_cexp_I_mul`, through
  `TauCeti.fourierCoeffOn_cexp_mul_eq_mathieuFloquetCoeff`.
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

/-- The Floquet coefficients of `w` are the Fourier coefficients on `[0, π]` of
`x ↦ e^{-iνx} w(x)`. -/
theorem fourierCoeffOn_cexp_mul_eq_mathieuFloquetCoeff (ν : ℂ) (w : ℂ → ℂ) :
    (AddCircle.fourierCoeffOn Real.pi_pos fun x : ℝ ↦ cexp (-(I * ν * x)) * w x) =
      mathieuFloquetCoeff ν w := by
  funext n
  rw [fourierCoeffOn_cexp_I_mul_mul_eq_integral (fun x ↦ w x), mathieuFloquetCoeff_eq_integral]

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

/-- A Floquet expansion on the real line determines the coefficients of `w`. -/
theorem mathieuFloquetCoeff_eq_of_hasSum
    (h : ∀ x : ℝ, HasSum (fun n : ℤ => c n * cexp (I * (ν + 2 * n) * x)) (w x)) :
    mathieuFloquetCoeff ν w = c := by
  have hc : Summable (‖c ·‖) := by simpa using (h 0).summable.norm
  rw [← fourierCoeffOn_cexp_mul_eq_mathieuFloquetCoeff]
  funext m
  simpa only [fun x : ℝ ↦ (h x).tsum_eq] using fourierCoeffOn_tsum_mul_cexp_I_mul hc ν m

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
  rw [← fourierCoeffOn_cexp_mul_eq_mathieuFloquetCoeff]
  exact isMathieuRecurrence_def.mp (hw.isMathieuRecurrence_fourierCoeffOn hper) n

/-- A bounded solution of the recurrence DLMF 28.2.19 decays faster than every
exponential. -/
theorem summable_norm_mul_exp_of_mathieu_recurrence {c : ℤ → ℂ}
    (hc : ∃ B, ∀ n, ‖c n‖ ≤ B)
    (hrec : ∀ n : ℤ, (a - (ν + 2 * n) ^ 2) * c n - q * (c (n - 1) + c (n + 1)) = 0) (R : ℝ) :
    Summable fun n : ℤ => ‖c n‖ * Real.exp (2 * |(n : ℝ)| * R) := by
  obtain ⟨B, hB⟩ := hc
  have hd := (isMathieuRecurrence_def.mpr hrec).superGeometricDecay hB
  have hs (r : ℝ) : Summable fun n : ℤ => ‖c n‖ * Real.exp (2 * n * r) := by
    refine (hd.summable_norm_mul_cexp 0 2 r).congr fun n => ?_
    rw [norm_mul, Complex.norm_exp]
    apply congrArg (fun x => ‖c n‖ * Real.exp x)
    simp only [zero_add, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  apply Summable.of_nat_of_neg
  · simpa [Function.comp_def] using (hs R).comp_injective Nat.cast_injective
  · simpa [Function.comp_def] using (hs (-R)).comp_injective (neg_injective.comp Nat.cast_injective)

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
  obtain ⟨B, hB⟩ := hc
  have hS (z : ℂ) : HasSum (fun n : ℤ => c n * cexp (I * (ν + 2 * n) * z))
      (∑' n : ℤ, c n * cexp (I * (ν + 2 * n) * z)) := (summable_mul_cexp hc' z).of_norm.hasSum
  have hcoeff := mathieuFloquetCoeff_eq_of_hasSum (w := fun z => ∑' n : ℤ, c n *
    cexp (I * (ν + 2 * n) * z)) fun x : ℝ => hS x
  refine ⟨_, (isMathieuRecurrence_def.mpr hrec).isMathieuSolution_tsum hB, fun h0 => hc0 ?_,
    tsum_mul_cexp_I_mul_add_pi c ν, hcoeff, hS⟩
  rw [← hcoeff, h0]
  funext n
  simp

end TauCeti
