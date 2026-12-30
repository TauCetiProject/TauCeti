/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Symmetric
import TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Randomized
import TauCeti.Analysis.SpecialFunctions.Log.MulExpLtOne
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.RandomSums.Gaussian.Maximum

/-!
# Gaussian comparison at cotype two

For a space of Gaussian cotype two with constant `C`, the Gaussian norm of a finite tuple
is at most `4 √(log (2 C))` times its unit random norm at moment two. The same multiplier
bounds unit cotype by Gaussian cotype at moment two. This improves the general logarithmic
comparison of `TauCeti.Analysis.Normed.Module.TypeCotype.Gaussian` at this exponent.

The converse estimates are `MeasureTheory.Measure.eLpNorm_one_mul_lawNorm_le` for random
norms and `TauCeti.TypeCotype.eLpNorm_mul_cot_le_cot` for cotype two, since a standard
Gaussian has second moment one.

We extend the real-sign argument of Tau Ceti PR #69980 to both scalar fields.
`MeasureTheory.Measure.lawNorm_le_add_excess` splits the Gaussian moduli at a threshold `t`.
Randomized synthesis bounds the excess contribution by `C exp (-t² / 4)` times the
Gaussian norm. Taking `t = 2 √(log (2 C))` lets us absorb half of that norm.
`TauCeti.Analysis.Normed.Module.GaussianSum.Cotype.LogarithmicComparison` specializes
these bounds to real signs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 71–73.
-/

public section

open MeasureTheory MeasureTheory.Measure Real
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {g u : Measure 𝕜} [IsProbabilityMeasure u] {C : ℝ≥0}

/-- **Gaussian comparison at a threshold.** If the Gaussian cotype-two constant times
the `L²` norm of the excess above `t` is at most one half, the Gaussian norm is bounded
by `2t` times the unit random norm. -/
theorem lawNorm_two_le_of_excess (hg : IsStandardGaussianLaw g) (hu : IsUnitLaw u)
    {t : ℝ} (ht : 0 ≤ t)
    (hsmall : cot E g 2 2 * eLpNorm (fun z ↦ max (‖z‖ - t) 0) 2 g ≤ 1 / 2) (x : ι → E) :
    lawNorm g 2 x ≤ ENNReal.ofReal (2 * t) * lawNorm u 2 x := by
  have := hg.isProbabilityMeasure
  let f (z : 𝕜) := max (‖z‖ - t) 0
  have hf : eLpNorm f 2 g ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hg.eLpNorm_excess_two_le ht)
  have hA (i : ι) : eLpNorm (fun z : ι → 𝕜 ↦ (f (z i) : 𝕜)) 2
      (Measure.pi fun _ ↦ g) ≤ (eLpNorm f 2 g).toNNReal := by
    rw [← RCLike.ofRealLI_apply, LinearIsometry.eLpNorm_comp, ENNReal.coe_toNNReal hf]
    exact (eLpNorm_comp_measurePreserving (g := f) (by unfold f; fun_prop)
      (measurePreserving_eval (fun _ : ι ↦ g) i)).le
  have he := hg.eLpNorm_lawNorm_smul_le_cot_mul_lawNorm (hu.memLp_id 2) hu.integral_id hA x
  rw [hu.eLpNorm_id two_ne_zero, mul_one, ENNReal.coe_toNNReal hf] at he
  have hfin := (hg.memLp_id (p := 2) ENNReal.ofNat_ne_top).lawNorm_ne_top x
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc, mul_comm 2]
  refine ENNReal.le_mul_two_of_le_add_div_two hfin ?_
  refine (lawNorm_le_add_excess hu hg.symmetricLaw one_le_two x ht).trans (add_le_add le_rfl ?_)
  rw [one_div] at hsmall
  rw [ENNReal.div_eq_inv_mul]
  exact he.trans (mul_le_mul' hsmall le_rfl)

/-- **Gaussian comparison at cotype two.** For real signs or complex phases, a Gaussian
cotype-two bound `C` gives the multiplier `4 √(log (2 C))` at moment two. -/
theorem lawNorm_two_le_four_mul_sqrt_log_mul (hg : IsStandardGaussianLaw g) (hu : IsUnitLaw u)
    (hC : cot E g 2 2 ≤ C) (x : ι → E) :
    lawNorm g 2 x ≤ ENNReal.ofReal (4 * √(log (2 * C))) * lawNorm u 2 x := by
  let t := 2 * √(log (2 * C))
  have ht : 0 ≤ t := by unfold t; positivity
  have hhalf : (C : ℝ) * exp (-t ^ 2 / 4) ≤ 1 / 2 := by
    rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2), ← mul_assoc,
      show -t ^ 2 / 4 = -√(log (2 * C)) * √(log (2 * C)) by unfold t; ring]
    exact mul_exp_neg_mul_sqrt_log_le_one (sqrt_nonneg _) (by rw [sq_sqrt']; exact le_max_left _ _)
  rw [show 4 * √(log (2 * C)) = 2 * t by unfold t; ring]
  refine lawNorm_two_le_of_excess hg hu ht ?_ x
  refine (mul_le_mul' hC (hg.eLpNorm_excess_two_le ht)).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hhalf

/-- At moment two and any sequence exponent, the unit cotype constant is at most
`4 √(log (2 C))` times the Gaussian one if Gaussian cotype two is bounded by `C`. -/
theorem cot_two_le_four_mul_sqrt_log_mul (hg : IsStandardGaussianLaw g) (hu : IsUnitLaw u)
    (hC : cot E g 2 2 ≤ C) {q : ℝ≥0∞} :
    cot E u q 2 ≤ ENNReal.ofReal (4 * √(log (2 * C))) * cot E g q 2 := by
  rcases subsingleton_or_nontrivial E with h | h
  · simp
  have := hg.isProbabilityMeasure
  have h1 : (1 : ℝ≥0∞) ≤ C := by
    simpa only [hg.eLpNorm_id_two, inv_one] using (inv_eLpNorm_le_cot two_ne_zero).trans hC
  have hC' : 1 ≤ (C : ℝ) := by exact_mod_cast h1
  have hlog : 0 < log (2 * C) := log_pos (by linarith)
  exact cot_le_mul_of_lawNorm_le (by positivity) ENNReal.ofReal_ne_top fun _ ↦
    lawNorm_two_le_four_mul_sqrt_log_mul hg hu hC

end TauCeti.TypeCotype
