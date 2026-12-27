/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Sixfold
public import TauCeti.Analysis.Normed.Module.TypeCotype.Symmetric
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.RandomSums.Gaussian.Moments

/-!
# Logarithmic comparison of Gaussian and unit random sums

Let `g` be a standard Gaussian law over the real or complex scalars, and `u` the corresponding
sign or phase law. If the Gaussian cotype constant of a normed space at exponent and moment
`q ≥ 1` is at most `C`, then
`G_q(x) ≤ 12 √(q log (80 √q C)) H_q(x)`.
The same factor compares the optimal cotype constants.

* `TauCeti.TypeCotype.lawNorm_le_sqrt_log_mul_of_isStandardGaussianLaw` gives the bound at `q`.
* `TauCeti.TypeCotype.lawNorm_le_mul_sqrt_log_mul_of_isStandardGaussianLaw` changes the moment
  using two moment multipliers. The lower bounds are
  `MeasureTheory.Measure.eLpNorm_one_mul_lawNorm_le` at moments at least one and
  `MeasureTheory.Measure.eLpNorm_one_mul_lawNorm_le_mul_of_momentBound` below one.
* `TauCeti.TypeCotype.cot_le_sqrt_log_mul_of_isStandardGaussianLaw` bounds unit cotype by
  Gaussian cotype. For the reverse comparison see `TauCeti.TypeCotype.eLpNorm_mul_cot_le_cot`.

The threshold comparison `TauCeti.TypeCotype.lawNorm_le_add_excess_mul_of_sixfold` charges the
cotype constant only to the excess above a cutoff. The Gaussian excess has exponentially smaller
moments, so a cutoff proportional to `√(q log (80 √q C))` suffices.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.2, pp. 82–85.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Real
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {g u : Measure 𝕜} [IsProbabilityMeasure u] {q : ℝ} {C : ℝ≥0}

/-- Splitting a Gaussian sum at `t` costs `t` for the bounded part and an exponentially
decaying multiple of the Gaussian cotype bound for the excess. -/
theorem lawNorm_le_add_exp_mul_of_isStandardGaussianLaw (hg : IsStandardGaussianLaw g)
    (hu : IsUnitLaw u) (hq : 1 ≤ q) (hC : cot E g (.ofReal q) (.ofReal q) ≤ C)
    (x : ι → E) {t : ℝ} (ht : 0 ≤ t) :
    lawNorm g (.ofReal q) x ≤
      ENNReal.ofReal (t + 144 * C * q * exp (-t ^ 2 / (12 * q))) * lawNorm u (.ofReal q) x := by
  have := hg.isProbabilityMeasure
  have hM : eLpNorm id (.ofReal (6 * q)) g ≤ ENNReal.ofReal √(6 * q) :=
    (hg.eLpNorm_id_le_sqrt_sub_one (by linarith)).trans
      (ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (by linarith)))
  have he : eLpNorm (fun z ↦ max (‖z‖ - t) 0) (.ofReal (6 * q)) g ≤
      ENNReal.ofReal (exp (-t ^ 2 / (12 * q)) * √(6 * q)) := by
    rw [ENNReal.ofReal_mul (exp_nonneg _), show 12 * q = 2 * (6 * q) by ring]
    exact (hg.eLpNorm_excess_le (by positivity) ht).trans (mul_le_mul' le_rfl hM)
  refine (lawNorm_le_add_excess_mul_of_sixfold hg.symmetricLaw hu hq
    (hg.memLp_id ENNReal.ofReal_ne_top) hC x ht).trans (mul_le_mul' ?_ le_rfl)
  rw [ENNReal.ofReal_add ht (by positivity)]
  refine add_le_add le_rfl ((mul_le_mul' (mul_le_mul' le_rfl hM) he).trans_eq ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  linear_combination 24 * C * exp (-t ^ 2 / (12 * q)) * sq_sqrt (by positivity : 0 ≤ 6 * q)

private theorem one_le_log_of_cot_gaussian_le [Nontrivial E] (hg : IsStandardGaussianLaw g)
    (hq : 1 ≤ q) (hC : cot E g (.ofReal q) (.ofReal q) ≤ C) :
    1 ≤ log (80 * √q * C) := by
  have := hg.isProbabilityMeasure
  have hq₀ : 0 < q := by linarith
  have hm : eLpNorm id (.ofReal q) g ≤ ENNReal.ofReal (3 * √q) := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal (by linarith : q ≤ 6 * q))).trans
      ((hg.eLpNorm_id_le_sqrt_sub_one (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, sq_sqrt hq₀.le]; linarith⟩
  have hq' : ENNReal.ofReal q ≠ 0 := by positivity
  have hi := (ENNReal.inv_le_inv.mpr hm).trans ((inv_eLpNorm_le_cot hq').trans hC)
  rw [← one_div, ENNReal.div_le_iff_le_mul (Or.inl (by positivity))
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.one_le_ofReal] at hi
  have h : exp 1 ≤ 80 * √q * C := by nlinarith [exp_one_lt_three]
  exact (Real.le_log_iff_exp_le ((exp_pos _).trans_le h)).mpr h

private theorem gaussian_cutoff_le (hq : 1 ≤ q) (h : 1 ≤ log (80 * √q * C)) :
    let b := √(q * log (80 * √q * C))
    6 * b + 144 * C * q * exp (-(6 * b) ^ 2 / (12 * q)) ≤ 12 * b := by
  let L := 80 * √q * C
  have hq₀ : 0 < q := by linarith
  have hlog : 1 ≤ log L := h
  have hL : 0 < L := zero_lt_one.trans
    ((Real.log_pos_iff (by unfold L; positivity)).mp (zero_lt_one.trans_le hlog))
  have hb : √q ≤ √(q * log L) := sqrt_le_sqrt (le_mul_of_one_le_right hq₀.le h)
  have he : exp (-(6 * √(q * log L)) ^ 2 / (12 * q)) ≤ L⁻¹ := by
    have hlog₀ : 0 ≤ log L := zero_le_one.trans hlog
    rw [← show exp (-log L) = L⁻¹ by rw [Real.exp_neg, Real.exp_log hL],
      Real.exp_le_exp, mul_pow, sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hq₀.le hlog₀]
  have he' : 144 * C * q * exp (-(6 * √(q * log L)) ^ 2 / (12 * q)) ≤ 6 * √q := by
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hL]
    unfold L
    nlinarith [mul_nonneg C.coe_nonneg hq₀.le,
      congrArg (fun x : ℝ ↦ (C : ℝ) * x) (Real.sq_sqrt hq₀.le)]
  dsimp only
  unfold L at he' hb
  linarith only [he', hb]

/-- **Gaussian comparison at finite cotype.** A Gaussian cotype bound `C` at exponent and
moment `q ≥ 1` controls Gaussian sums by unit sums at that moment with logarithmic dependence
on `C`, over both scalar fields. -/
theorem lawNorm_le_sqrt_log_mul_of_isStandardGaussianLaw (hg : IsStandardGaussianLaw g)
    (hu : IsUnitLaw u) (hq : 1 ≤ q) (hC : cot E g (.ofReal q) (.ofReal q) ≤ C) (x : ι → E) :
    lawNorm g (.ofReal q) x ≤
      ENNReal.ofReal (12 * √(q * log (80 * √q * C))) * lawNorm u (.ofReal q) x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim x 0]
  have h := gaussian_cutoff_le hq (one_le_log_of_cot_gaussian_le hg hq hC)
  exact (lawNorm_le_add_exp_mul_of_isStandardGaussianLaw hg hu hq hC x
    (mul_nonneg (by norm_num) (sqrt_nonneg _))).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl)

/-- **Gaussian comparison at another moment.** The extra factors are the Gaussian multiplier
from `q` to `s` and the unit multiplier from `s` to `q`. This includes moments below one. -/
theorem lawNorm_le_mul_sqrt_log_mul_of_isStandardGaussianLaw (hg : IsStandardGaussianLaw g)
    (hu : IsUnitLaw u) (hq : 1 ≤ q) (hC : cot E g (.ofReal q) (.ofReal q) ≤ C)
    {s : ℝ≥0∞} {A B : ℝ≥0} (hA : MomentBound g E s (.ofReal q) A)
    (hB : MomentBound u E (.ofReal q) s B) (x : ι → E) :
    lawNorm g s x ≤ A * (B : ℝ≥0∞) * ENNReal.ofReal (12 * √(q * log (80 * √q * C))) *
      lawNorm u s x := by
  have := hg.isProbabilityMeasure
  have hg' : lawNorm g s x ≤ A * lawNorm g (.ofReal q) x := by
    simpa only [lawNorm_def] using hA.eLpNorm_sum_smul_le x
  have hu' : lawNorm u (.ofReal q) x ≤ B * lawNorm u s x := by
    simpa only [lawNorm_def] using hB.eLpNorm_sum_smul_le x
  refine (hg'.trans (mul_le_mul' le_rfl
    ((lawNorm_le_sqrt_log_mul_of_isStandardGaussianLaw hg hu hq hC x).trans
      (mul_le_mul' le_rfl hu')))).trans_eq ?_
  ring

/-- Unit cotype is bounded by Gaussian cotype times the logarithmic comparison factor.
The multiplier can be evaluated at the optimal finite Gaussian cotype constant. -/
theorem cot_le_sqrt_log_mul_of_isStandardGaussianLaw (hg : IsStandardGaussianLaw g)
    (hu : IsUnitLaw u) (hq : 1 ≤ q) (hC : cot E g (.ofReal q) (.ofReal q) ≤ C) :
    cot E u (.ofReal q) (.ofReal q) ≤
      ENNReal.ofReal (12 * √(q * log (80 * √q * C))) * cot E g (.ofReal q) (.ofReal q) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp
  have : 0 < q := by linarith
  have hlog := zero_lt_one.trans_le (one_le_log_of_cot_gaussian_le hg hq hC)
  exact cot_le_mul_of_lawNorm_le (by positivity) ENNReal.ofReal_ne_top fun _ ↦
    lawNorm_le_sqrt_log_mul_of_isStandardGaussianLaw hg hu hq hC

end TauCeti.TypeCotype
