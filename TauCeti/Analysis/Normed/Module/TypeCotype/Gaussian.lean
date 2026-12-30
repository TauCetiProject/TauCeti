/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.TypeCotype.Comparison
import TauCeti.Analysis.Normed.Module.TypeCotype.Sixfold
import TauCeti.Probability.RandomSums.Gaussian.Moments
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Logarithmic comparison of Gaussian and unit random sums

Let `g` be a standard Gaussian law over the real or complex scalars, and `u` the corresponding
sign or phase law. If the Gaussian cotype constant of a normed space at exponent and moment
`q ≥ 1` is at most `C`, then
`G_q(x) ≤ 12 √(q log (80 √q C)) H_q(x)`.
The same factor compares the optimal cotype constants at moment `q`, for every sequence exponent.

* `TauCeti.TypeCotype.lawNorm_le_sqrt_log_mul_of_isStandardGaussianLaw` gives the bound at `q`.
* `TauCeti.TypeCotype.lawNorm_le_mul_sqrt_log_mul_of_isStandardGaussianLaw` changes the moment
  using two moment multipliers. The lower bounds are
  `MeasureTheory.Measure.eLpNorm_one_mul_lawNorm_le` at moments at least one and
  `MeasureTheory.Measure.eLpNorm_one_mul_lawNorm_le_mul_of_momentBound` below one.
* `TauCeti.TypeCotype.cot_le_sqrt_log_mul_of_isStandardGaussianLaw` bounds unit cotype by
  Gaussian cotype at moment `q` and any sequence exponent. For the reverse comparison, with the
  sequence exponent equal to the moment, see `TauCeti.TypeCotype.eLpNorm_mul_cot_le_cot`.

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
    eLpNorm id (.ofReal (9 * q / 2)) g ≤ (Real.toNNReal (5 / 2 * √q) : ℝ≥0∞) := by
  rw [ENNReal.ofNNReal_toNNReal]
  refine (hg.eLpNorm_id_le_sqrt_sub_one (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by rw [mul_pow, sq_sqrt (by linarith)]; linarith⟩

private theorem one_le_log_of_cot_gaussian_le [Nontrivial E] (hg : IsStandardGaussianLaw g)
    (hq : 1 ≤ q) (hC : cot E g (.ofReal q) (.ofReal q) ≤ C) :
    1 ≤ log (80 * √q * C) := by
  have := hg.isProbabilityMeasure
  have hM := eLpNorm_id_le_five_halves_mul_sqrt hg hq
  have hm : eLpNorm id (.ofReal q) g ≤ (Real.toNNReal (5 / 2 * √q) : ℝ≥0∞) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans hM
  have h := one_le_log_of_cot_le (ENNReal.ofReal_pos.mpr (by linarith)).ne' hm hC
  rwa [Real.coe_toNNReal _ (by positivity),
    show 32 * (C : ℝ) * (5 / 2 * √q) = 80 * √q * C by ring] at h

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

/-- At moment `q` and every sequence exponent `r`, unit cotype is bounded by Gaussian cotype times
the logarithmic comparison factor. Here `C` bounds the Gaussian cotype constant at exponent and
moment `q`, and may be taken to be that constant when it is finite. -/
theorem cot_le_sqrt_log_mul_of_isStandardGaussianLaw (hg : IsStandardGaussianLaw g)
    (hu : IsUnitLaw u) (hq : 1 ≤ q) (hC : cot E g (.ofReal q) (.ofReal q) ≤ C)
    {r : ℝ≥0∞} :
    cot E u r (.ofReal q) ≤
      ENNReal.ofReal (12 * √(q * log (80 * √q * C))) * cot E g r (.ofReal q) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp
  have : 0 < q := by linarith
  have hlog := zero_lt_one.trans_le (one_le_log_of_cot_gaussian_le hg hq hC)
  exact cot_le_mul_of_lawNorm_le (by positivity) ENNReal.ofReal_ne_top fun _ ↦
    lawNorm_le_sqrt_log_mul_of_isStandardGaussianLaw hg hu hq hC

/-- At every moment at least one, a finite multiplier independent of the length bounds
unit sums by standard Gaussian sums. No cotype assumption is needed. -/
theorem exists_unit_le_gaussian (hu : IsUnitLaw u) (hg : IsStandardGaussianLaw g)
    {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ (n : ℕ) (x : Fin n → E), lawNorm u s x ≤ B * lawNorm g s x := by
  have := hg.isProbabilityMeasure
  have h₀ : eLpNorm id 1 g ≠ 0 := by
    intro h
    exact one_ne_zero (hg.eLpNorm_id_two.symm.trans
      ((eLpNorm_eq_zero_iff two_ne_zero).2 ((eLpNorm_eq_zero_iff one_ne_zero).1 h)))
  refine ⟨(eLpNorm id 1 g)⁻¹, ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr h₀), fun _ x ↦ ?_⟩
  rw [← ENNReal.mul_le_mul_iff_right h₀ (hg.memLp_id ENNReal.one_ne_top).eLpNorm_ne_top,
    ← mul_assoc, ENNReal.mul_inv_cancel h₀ (hg.memLp_id ENNReal.one_ne_top).eLpNorm_ne_top, one_mul]
  exact eLpNorm_one_mul_lawNorm_le hu hg.symmetricLaw hs x

/-- At finite unit cotype `q ≥ 1`, a moment multiplier from `s ≤ q` to `q` suffices to
compare Gaussian and unit sums at moment `s`, uniformly in the length. -/
theorem exists_lawNorm_le_mul_of_cot_lt_top (hu : IsUnitLaw u)
    (hg : IsStandardGaussianLaw g) {q s : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q < ∞)
    (hc : cot E u q q < ∞) (hsq : s ≤ q) {K : ℝ≥0} (hK : MomentBound u E q s K) :
    ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ (n : ℕ) (x : Fin n → E), lawNorm g s x ≤ A * lawNorm u s x := by
  have := hg.isProbabilityMeasure
  have hqr : 1 ≤ q.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hqt.ne).mpr hq
  have hq' := ENNReal.ofReal_toReal hqt.ne
  have h6 : eLpNorm id (.ofReal (6 * q.toReal)) g ≠ 0 := by
    have h := eLpNorm_le_eLpNorm_of_exponent_le (f := id) (μ := g)
      (show 2 ≤ ENNReal.ofReal (6 * q.toReal) by
        simpa using ENNReal.ofReal_le_ofReal (by linarith : 2 ≤ 6 * q.toReal))
    rw [hg.eLpNorm_id_two] at h
    exact (one_pos.trans_le h).ne'
  have hc' := (cot_lt_top_iff_of_sixfold (E := E) hg.symmetricLaw hu hqr
    (hg.memLp_id ENNReal.ofReal_ne_top) h6).mpr (by rwa [hq'])
  lift cot E g (.ofReal q.toReal) (.ofReal q.toReal) to ℝ≥0 using hc'.ne with C hC
  have hA : MomentBound g E s q 1 := by
    refine momentBound_iff.mpr fun _ _ ↦ ?_
    rw [ENNReal.coe_one, one_mul]
    exact eLpNorm_le_eLpNorm_of_exponent_le hsq
  refine ⟨_, ?_, fun _ x ↦ lawNorm_le_mul_sqrt_log_mul_of_isStandardGaussianLaw hg hu hqr
    hC.ge (A := 1) (B := K) (by rwa [hq']) (by rwa [hq']) x⟩
  finiteness

end TauCeti.TypeCotype
