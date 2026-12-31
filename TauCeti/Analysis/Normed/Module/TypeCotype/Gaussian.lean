/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.TypeCotype.Comparison
import TauCeti.Analysis.Normed.Module.TypeCotype.Symmetric
import TauCeti.Probability.Process.JohnNirenberg.UnitSum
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

Without explicit constants the comparison needs only finite unit cotype at one finite exponent:

* `TauCeti.TypeCotype.exists_lawNorm_le_mul_of_cot_lt_top` bounds Gaussian sums by unit sums at
  every finite moment, uniformly in the number of summands;
* `TauCeti.TypeCotype.exists_lawNorm_le_mul_of_isStandardGaussianLaw` is the reverse bound at
  moments at least one, which holds in every normed space.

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

/-- **Gaussian sums are controlled by unit sums at finite cotype.** If the unit cotype constant at
some finite exponent `q` and moment `q` is finite, then at every finite moment `s`, including
moments below one, Gaussian sums are bounded by unit sums with one finite multiplier for all
finite tuples. The moment `s` need not be related to `q`. At `q = 0` the hypothesis holds only in
the zero space. -/
theorem exists_lawNorm_le_mul_of_cot_lt_top (hg : IsStandardGaussianLaw g) (hu : IsUnitLaw u)
    {q s : ℝ≥0∞} (hq : q ≠ ∞) (hcot : cot E u q q < ∞) (hs : s ≠ ∞) :
    ∃ A : ℝ≥0, ∀ (n : ℕ) (x : Fin n → E), lawNorm g s x ≤ A * lawNorm u s x := by
  have := hg.isProbabilityMeasure
  have hzero {ν : Measure 𝕜} {n : ℕ} (x : Fin n → E) : lawNorm ν 0 x = 0 := by
    rw [lawNorm_def, eLpNorm_exponent_zero (Continuous.aestronglyMeasurable (by fun_prop))]
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, fun n x ↦ by simp [Subsingleton.elim x 0]⟩
  rcases eq_or_ne s 0 with rfl | hs₀
  · exact ⟨0, fun n x ↦ by simp [hzero]⟩
  have hq₀ : q ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have h := (div_le_cotypeAt fun _ : Fin 1 ↦ v).trans_lt ((cotypeAt_le_cot 1).trans_lt hcot)
    simp [hzero, PiLp.norm_eq_card, hv] at h
  lift q to ℝ≥0 using hq
  lift s to ℝ≥0 using hs
  -- Compare at one moment `r` above `q`, `s` and one, where the explicit bound applies.
  obtain ⟨r, hr, hqr, hsr⟩ : ∃ r : ℝ, 1 ≤ r ∧ (q : ℝ≥0∞) ≤ .ofReal r ∧ (s : ℝ≥0∞) ≤ .ofReal r :=
    ⟨max 1 (max q s), le_max_left _ _,
      by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by simp),
      by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by simp)⟩
  have hr₁ : (1 : ℝ≥0∞) ≤ .ofReal r := ENNReal.one_le_ofReal.2 hr
  have hcotg : cot E g (.ofReal r) (.ofReal r) ≠ ∞ :=
    (ENNReal.lt_top_of_mul_ne_top_right ((eLpNorm_mul_cot_le_cot (E := E) hg.symmetricLaw
      hu.ae_norm_eq_one hr₁).trans_lt ((cot_anti_matched_exponent hq₀ hqr).trans_lt hcot)).ne
        (hg.eLpNorm_id_ne_zero (zero_lt_one.trans_le hr₁).ne')).ne
  lift cot E g (.ofReal r) (.ofReal r) to ℝ≥0 using hcotg with C hC
  -- Kahane's inequality for `u` returns from the moment `r` to `s`.
  have hfin : ENNReal.LpAddConst s * ENNReal.ofReal (johnNirenbergFactor r s) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top _).ne ENNReal.ofReal_ne_top
  lift ENNReal.LpAddConst s * ENNReal.ofReal (johnNirenbergFactor r s) to ℝ≥0 using hfin with K hK
  refine ⟨(12 * √(r * log (80 * √r * C))).toNNReal * K, fun n x ↦ ?_⟩
  have hKx := hu.lawNorm_le_LpAddConst_mul_johnNirenbergFactor_mul (p := r) (q := s)
    (by linarith) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by simpa using hs₀))) x
  rw [ENNReal.ofReal_coe_nnreal, ← hK] at hKx
  calc lawNorm g s x ≤ lawNorm g (.ofReal r) x := lawNorm_mono_exponent hsr x
    _ ≤ ENNReal.ofReal (12 * √(r * log (80 * √r * C))) * lawNorm u (.ofReal r) x :=
        lawNorm_le_sqrt_log_mul_of_isStandardGaussianLaw hg hu hr hC.ge x
    _ ≤ ENNReal.ofReal (12 * √(r * log (80 * √r * C))) * (K * lawNorm u s x) := by gcongr
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]
        exact (mul_assoc _ _ _).symm

/-- **Unit sums are controlled by Gaussian sums.** In every normed space and at every moment
`s ≥ 1`, including infinity, unit sums are bounded by Gaussian sums with one finite multiplier for
all finite tuples. The reciprocal of the first absolute moment of the Gaussian law is such a
multiplier. -/
theorem exists_lawNorm_le_mul_of_isStandardGaussianLaw (hg : IsStandardGaussianLaw g)
    (hu : IsUnitLaw u) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ∃ B : ℝ≥0, ∀ (n : ℕ) (x : Fin n → E), lawNorm u s x ≤ B * lawNorm g s x := by
  have := hg.isProbabilityMeasure
  have h₀ : eLpNorm id 1 g ≠ 0 := hg.eLpNorm_id_ne_zero one_ne_zero
  refine ⟨(eLpNorm id 1 g)⁻¹.toNNReal, fun n x ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 h₀)]
  exact (ENNReal.mul_le_iff_le_inv h₀ (hg.memLp_id ENNReal.one_ne_top).eLpNorm_ne_top).1
    (eLpNorm_one_mul_lawNorm_le hu hg.symmetricLaw hs x)

end TauCeti.TypeCotype
