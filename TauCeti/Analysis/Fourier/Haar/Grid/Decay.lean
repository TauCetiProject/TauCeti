/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Average
import TauCeti.MeasureTheory.Function.Lp.Dilation
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Absolute convergence of coarse Haar-shift generations

For a bounded generator on the unit cell and an input in finite-exponent Bochner `Lᵖ`, the
norm of a grid generation of length `s` is bounded by `M s^(-1/p) ‖f‖ₚ`. Consequently the
coarse generations have an absolutely convergent sum at every spatial point, uniformly in
the grid digits. No martingale bound or cancellation of the generator is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (large-scale tails of dyadic shifts).
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {k : ℝ → ℝ} {M r : ℝ} {p : ℝ≥0∞} {f : ℝ → X}

/-- Hölder's inequality bounds a random-grid generation uniformly in its offset and spatial
point, with the decay given by its cell length. -/
theorem eNorm_randomHaarShiftGeneration_le (hM : ∀ t, ‖k t‖ ≤ M)
    (hks : Function.support k ⊆ Ico 0 1) (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f volume) (hr : 0 < r)
    (j : ℤ) (ω : ℤ → Fin 2) (x : ℝ) :
    ‖randomHaarShiftGeneration k f r j ω x‖ₑ ≤
      ENNReal.ofReal M * ENNReal.ofReal (((2 : ℝ) ^ j * r) ^ (-p.toReal⁻¹)) *
        eLpNorm f p volume := by
  have hs : 0 < (2 : ℝ) ^ j * r := by positivity
  have hfs : AEStronglyMeasurable (fun y ↦ f (((2 : ℝ) ^ j * r) * y)) volume := by
    simpa only [smul_eq_mul, Function.comp_def] using hf.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume hs.ne')
  have hb := eNorm_haarShiftGeneration_le hM hks hp
    hfs (randomDyadicOffset ω j / (2 : ℝ) ^ j)
    (x / ((2 : ℝ) ^ j * r))
  have hscale := Measure.eLpNorm_comp_inv_smul volume f
    (inv_ne_zero hs.ne') p
  simp only [inv_inv, smul_eq_mul, Module.finrank_self, Nat.cast_one, one_div,
    abs_of_pos (inv_pos.mpr hs), Real.inv_rpow hs.le] at hscale
  rw [← Real.rpow_neg hs.le] at hscale
  rw [hscale] at hb
  simpa only [randomHaarShiftGeneration_def, mul_assoc] using hb

/-- For every finite-exponent `Lᵖ` input, the norms of the nonnegative random-grid generations
are summable at every point. The grid realization is arbitrary. -/
theorem summable_norm_randomHaarShiftGeneration_nat (hM : ∀ t, ‖k t‖ ≤ M)
    (hks : Function.support k ⊆ Ico 0 1) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : MemLp f p volume) (hr : 0 < r) (ω : ℤ → Fin 2) (x : ℝ) :
    Summable (fun n : ℕ ↦ ‖randomHaarShiftGeneration k f r n ω x‖) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hM0 : 0 ≤ M := (norm_nonneg (k 0)).trans (hM 0)
  have hratio : (2 : ℝ) ^ (-p.toReal⁻¹) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (inv_pos.mpr hq))
  have hs := (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hratio).mul_right
    (M * r ^ (-p.toReal⁻¹) * (eLpNorm f p volume).toReal)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs
  have hb := eNorm_randomHaarShiftGeneration_le hM hks hp hf.aestronglyMeasurable hr (n : ℤ) ω x
  have hbt := ENNReal.toReal_mono (by finiteness) hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0, zpow_natCast,
    Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ) ^ n) hr.le,
    ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)] at hbt
  simp only [toReal_eNorm, ENNReal.toReal_ofReal (by positivity :
    0 ≤ ((2 : ℝ) ^ (-p.toReal⁻¹)) ^ n * r ^ (-p.toReal⁻¹))] at hbt
  convert hbt using 1
  ring

end TauCeti
