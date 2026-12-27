/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Module.TypeCotype.Comparison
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

The first bound is the comparison for general symmetric laws
`TauCeti.TypeCotype.lawNorm_le_six_mul_eLpNorm_mul_of_cot_le`, evaluated with the Gaussian moment
bound `‖g‖ₚ ≤ √(p - 1)` for `p ≥ 2`.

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

/-- The Gaussian moment of order `9q / 2` is at most `5 / 2 √q`. This turns the logarithm in the
comparison for general symmetric laws into `log (80 √q C)`. -/
private theorem eLpNorm_id_le_five_halves_mul_sqrt (hg : IsStandardGaussianLaw g) (hq : 1 ≤ q) :
    eLpNorm id (.ofReal (9 * q / 2)) g ≤ ENNReal.ofReal (5 / 2 * √q) := by
  refine (hg.eLpNorm_id_le_sqrt_sub_one (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by rw [mul_pow, sq_sqrt (by linarith)]; linarith⟩

private theorem one_le_log_of_cot_gaussian_le [Nontrivial E] (hg : IsStandardGaussianLaw g)
    (hq : 1 ≤ q) (hC : cot E g (.ofReal q) (.ofReal q) ≤ C) :
    1 ≤ log (80 * √q * C) := by
  have := hg.isProbabilityMeasure
  have hm := (eLpNorm_le_eLpNorm_of_exponent_le
    (ENNReal.ofReal_le_ofReal (by linarith : q ≤ 9 * q / 2))).trans
      (eLpNorm_id_le_five_halves_mul_sqrt hg hq)
  have hq' : ENNReal.ofReal q ≠ 0 := by positivity
  have hi := (ENNReal.inv_le_inv.mpr hm).trans ((inv_eLpNorm_le_cot hq').trans hC)
  rw [← one_div, ENNReal.div_le_iff_le_mul (Or.inl (by positivity))
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.one_le_ofReal] at hi
  have h : exp 1 ≤ 80 * √q * C := by nlinarith [exp_one_lt_three]
  exact (Real.le_log_iff_exp_le ((exp_pos _).trans_le h)).mpr h

/-- **Gaussian comparison at finite cotype.** A Gaussian cotype bound `C` at exponent and
moment `q ≥ 1` controls Gaussian sums by unit sums at that moment with logarithmic dependence
on `C`, over both scalar fields. -/
theorem lawNorm_le_sqrt_log_mul_of_isStandardGaussianLaw (hg : IsStandardGaussianLaw g)
    (hu : IsUnitLaw u) (hq : 1 ≤ q) (hC : cot E g (.ofReal q) (.ofReal q) ≤ C) (x : ι → E) :
    lawNorm g (.ofReal q) x ≤
      ENNReal.ofReal (12 * √(q * log (80 * √q * C))) * lawNorm u (.ofReal q) x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim x 0]
  have := hg.isProbabilityMeasure
  have hlog := one_le_log_of_cot_gaussian_le hg hq hC
  have h := lawNorm_le_six_mul_eLpNorm_mul_of_cot_le hg.symmetricLaw hu hq
    (eLpNorm_id_le_five_halves_mul_sqrt hg hq) hC x
  rw [Real.coe_toNNReal _ (by positivity),
    show 32 * (C : ℝ) * (5 / 2 * √q) = 80 * √q * C by ring] at h
  refine h.trans (mul_le_mul' ?_ le_rfl)
  calc 6 * eLpNorm id (.ofReal (4 * q * log (80 * √q * C))) g
      ≤ 6 * ENNReal.ofReal √(2 ^ 2 * (q * log (80 * √q * C))) := by
        refine mul_le_mul' le_rfl ((hg.eLpNorm_id_le_sqrt_sub_one (by nlinarith)).trans
          (ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (by linarith))))
    _ = _ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
          ← ENNReal.ofReal_ofNat (n := 6), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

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
