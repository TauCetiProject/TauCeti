/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Geometric

/-!
# Sums over level points of an antitone function

Let `F` be antitone on `(0, ∞)`, and let `t n`, `n ∈ ℤ`, be points at which `F` is at least the
geometric values `l e ^ (-n a)`, with `a, l > 0`, whenever `t n > 0`; for instance *level points* of
`F`, at which it equals these values; points `t n ≤ 0` contribute nothing. A sum of powers of the
`t n` is controlled by a lower integral of `F` against `ds / s`: writing `t n ^ P₀` as an integral
over `(0, t n]`, only the levels `l e ^ (-n a) ≤ F(s)` contribute at a point `s`, and these form the
tail of a geometric series (`TauCeti.tsum_indicator_ofReal_exp_le`). When `F` is moreover continuous
and tends to `∞` at `0` and to `0` at `∞`, it has level points for every `l > 0`, by
`ContinuousOn.exists_monotone_eq_of_antitoneOn`. This is how the second mean of real interpolation
with an infinite exponent is bounded by the `K`-method norm, after Lions and Peetre.

## Main declarations

* `TauCeti.tsum_indicator_Iic_le`: the pointwise bound at `s > 0` of the level-point sum, by
  `ENNReal.ofReal ((s ^ a F(s) / l) ^ (P₀ / a)) / (1 - e ^ (-P₀))`.
* `TauCeti.tsum_ofReal_mul_exp_rpow_le`: the comparison
  `∑ₙ (t n e ^ (-n)) ^ P₀ ≤ 2 ^ P₀ ∫⁻ ENNReal.ofReal ((s ^ a F(s) / l) ^ (P₀ / a)) ds / s`.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti

/-- Let `a, l, P₀ > 0`, let `F` be antitone on `(0, ∞)`, and let `t n`, `n ∈ ℤ`, satisfy
`l e ^ (-n a) ≤ F (t n)` whenever `t n > 0`. Then at every point `s > 0`,
`∑ₙ e ^ (-n P₀) s ^ P₀ 1_{s ≤ t n}` is at most
`ENNReal.ofReal ((s ^ a F(s) / l) ^ (P₀ / a) / (1 - e ^ (-P₀)))`.
Only the points `t n ≥ s` contribute, and for them `l e ^ (-n a) ≤ F(s)`. -/
theorem tsum_indicator_Iic_le {t : ℤ → ℝ} {F : ℝ → ℝ} {a l P₀ : ℝ} (ha : 0 < a)
    (hl : 0 < l) (hP₀ : 0 < P₀) (hF : AntitoneOn F (Ioi 0))
    (hFt : ∀ n : ℤ, 0 < t n → l * Real.exp (-(n * a)) ≤ F (t n)) {s : ℝ} (hs : 0 < s) :
    ∑' n, (Iic (t n)).indicator
        (fun s ↦ ENNReal.ofReal (Real.exp (-(n * P₀))) * ENNReal.ofReal (s ^ P₀)) s ≤
      ENNReal.ofReal ((s ^ a * F s / l) ^ (P₀ / a) * (1 - Real.exp (-P₀))⁻¹) := by
  have heq (n : ℤ) : (Iic (t n)).indicator
      (fun s ↦ ENNReal.ofReal (Real.exp (-(n * P₀))) * ENNReal.ofReal (s ^ P₀)) s =
      ENNReal.ofReal (s ^ P₀) *
        {n | s ≤ t n}.indicator (fun n : ℤ ↦ ENNReal.ofReal (Real.exp (-(n * P₀)))) n := by
    by_cases h : s ≤ t n <;> simp [indicator, h, mul_comm]
  have hle (n : ℤ) (hn : n ∈ {n | s ≤ t n}) : l * Real.exp (-(n * a)) ≤ F s :=
    (hFt n (hs.trans_le hn)).trans (hF hs (hs.trans_le hn) hn)
  simp_rw [heq, ENNReal.tsum_mul_left]
  rcases le_or_gt (F s) 0 with hFs | hFs
  · have hempty : {n | s ≤ t n} = ∅ := eq_empty_iff_forall_notMem.2 fun n hn ↦ by
      nlinarith [hle n hn, mul_pos hl (Real.exp_pos (-(n * a)))]
    simp [hempty]
  · calc ENNReal.ofReal (s ^ P₀) *
          ∑' n, {n | s ≤ t n}.indicator (fun n : ℤ ↦ ENNReal.ofReal (Real.exp (-(n * P₀)))) n
        ≤ ENNReal.ofReal (s ^ P₀) *
            ENNReal.ofReal ((F s / l) ^ (P₀ / a) * (1 - Real.exp (-P₀))⁻¹) := by
          gcongr
          exact tsum_indicator_ofReal_exp_le ha hP₀ (div_pos hFs hl)
            fun n hn ↦ (le_div_iff₀' hl).2 (hle n hn)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← mul_assoc, mul_div_assoc,
            Real.mul_rpow (Real.rpow_nonneg hs.le _) (div_pos hFs hl).le,
            ← Real.rpow_mul hs.le, mul_div_cancel₀ _ ha.ne']

/-- **Summing over level points.** Let `a, l, P₀ > 0`, let `F` be antitone on `(0, ∞)` and let
`t n`, `n ∈ ℤ`, be points at which `F` is at least `l e ^ (-n a)` whenever `t n > 0`. Then
`∑ₙ (t n e ^ (-n)) ^ P₀ ≤ 2 ^ P₀ ∫⁻ ENNReal.ofReal ((s ^ a F(s) / l) ^ (P₀ / a)) ds / s`, a lower
integral against `ds / s`: each `t n ^ P₀` is an integral over `(0, t n]`, and at a point `s` only
the levels `l e ^ (-n a) ≤ F(s)` contribute. -/
theorem tsum_ofReal_mul_exp_rpow_le {t : ℤ → ℝ} {F : ℝ → ℝ} {a l P₀ : ℝ} (ha : 0 < a)
    (hl : 0 < l) (hP₀ : 0 < P₀) (hF : AntitoneOn F (Ioi 0))
    (hFt : ∀ n : ℤ, 0 < t n → l * Real.exp (-(n * a)) ≤ F (t n)) :
    ∑' n, ENNReal.ofReal (t n * Real.exp (-n)) ^ P₀ ≤
      ENNReal.ofReal (2 ^ P₀) * ∫⁻ s, ENNReal.ofReal ((s ^ a * F s / l) ^ (P₀ / a)) ∂multHaar := by
  set g : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (-(n * P₀)))
  set D : ℝ := (1 - Real.exp (-P₀))⁻¹
  have hD : 0 ≤ D := inv_nonneg.2 (Real.one_sub_exp_neg_pos hP₀).le
  -- `(t n e ^ (-n)) ^ P₀ = P₀ e ^ (-n P₀) ∫_{s ≤ t n} s ^ P₀ ds / s`; both vanish if `t n ≤ 0`
  have hterm (n : ℤ) : ENNReal.ofReal (t n * Real.exp (-n)) ^ P₀ = ENNReal.ofReal P₀ *
      ∫⁻ s, (Iic (t n)).indicator (fun s ↦ g n * ENNReal.ofReal (s ^ P₀)) s ∂multHaar := by
    rw [lintegral_indicator measurableSet_Iic, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rcases le_or_gt (t n) 0 with htn | htn
    · rw [setLIntegral_measure_zero _ _ (measure_mono_null (Iic_subset_Iic.2 htn)
        multHaar_Iic_zero), ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg htn
          (Real.exp_pos _).le), ENNReal.zero_rpow_of_pos hP₀, mul_zero, mul_zero]
    rw [lintegral_Iic_multHaar_rpow hP₀ htn, ENNReal.ofReal_rpow_of_nonneg
        (mul_pos htn (Real.exp_pos _)).le hP₀.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hP₀.le, Real.mul_rpow htn.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 1
    field_simp
  have hpt (s : ℝ) (hs : 0 < s) := tsum_indicator_Iic_le ha hl hP₀ hF hFt hs
  calc ∑' n, ENNReal.ofReal (t n * Real.exp (-n)) ^ P₀
      = ENNReal.ofReal P₀ * ∫⁻ s, ∑' n,
          (Iic (t n)).indicator (fun s ↦ g n * ENNReal.ofReal (s ^ P₀)) s ∂multHaar := by
        simp_rw [hterm]
        rw [ENNReal.tsum_mul_left]
        exact congrArg _ (lintegral_tsum fun n ↦
          (Measurable.indicator (by fun_prop) measurableSet_Iic).aemeasurable).symm
    _ ≤ ENNReal.ofReal P₀ *
          ∫⁻ s, ENNReal.ofReal ((s ^ a * F s / l) ^ (P₀ / a) * D) ∂multHaar :=
        by
          gcongr ENNReal.ofReal P₀ * ?_
          exact lintegral_mono_ae (ae_pos_multHaar.mono hpt)
    _ = ENNReal.ofReal (P₀ * D) *
          ∫⁻ s, ENNReal.ofReal ((s ^ a * F s / l) ^ (P₀ / a)) ∂multHaar := by
        simp_rw [ENNReal.ofReal_mul' hD]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul hP₀.le]
        gcongr
        rw [← ENNReal.ofReal_mul hP₀.le]
        exact ENNReal.ofReal_le_ofReal (mul_inv_one_sub_exp_neg_le hP₀)

end TauCeti
