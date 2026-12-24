/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness.Sobolev
public import TauCeti.Analysis.Sobolev.GraphStep.Couple

/-!
# The modulus of smoothness as a lower bound for the Sobolev `K`-functional

For `1 ≤ p ≤ ∞` and `0 ≤ t ≤ 1` on a finite-dimensional real normed space with Haar measure,

`ωᵣ(f, t)ₚ + t^r ‖f‖ₚ ≤ (2^r + 1) K(t^r, f; Lᵖ, W^{r,p})`.

This is one direction of the Johnen–Scherer comparison. The modulus alone is controlled at
all scales. The additional term accounts for the use of the full Sobolev norm rather than the
seminorm of the highest derivative. We use `TauCeti.CompatibleCouple.lpSobolevGraph` so the
bounds apply to Banach-valued functions.

## References

* H. Johnen and K. Scherer, *On the equivalence of the K-functional and moduli of continuity*,
  Lecture Notes in Mathematics 571 (1977), 119–140.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {r : ℕ} {t : ℝ}

/-- A Sobolev approximant controls the modulus by its error and its highest weak derivative.
The factor `2^r` applies only to the error. -/
theorem modulusOfSmoothness_le_mul_eLpNorm_sub_add_mul_eNorm_highest (f : E → F)
    (u : (sobolevGraph μ ⊤ p F r).Carrier) (t : ℝ) :
    μ.modulusOfSmoothness p r f t ≤
      2 ^ r * eLpNorm (f - ⇑((sobolevGraph μ ⊤ p F r).value u)) p μ +
        ENNReal.ofReal t ^ r * ‖(sobolevGraph μ ⊤ p F r).highest u‖ₑ := by
  let g : E → F := (sobolevGraph μ ⊤ p F r).value u
  have hp : min 1 p = 1 := min_eq_left Fact.out
  calc
    μ.modulusOfSmoothness p r f t ≤
        μ.modulusOfSmoothness p r (f - g) t + μ.modulusOfSmoothness p r g t := by
      simpa only [hp, ENNReal.toReal_one, ENNReal.rpow_one, sub_add_cancel] using
        Measure.modulusOfSmoothness_add_rpow_min_le (μ := μ) (p := p) (r := r) (f - g) g t
    _ ≤ _ := by
      refine add_le_add ?_ (modulusOfSmoothness_sobolevGraph_value_le u t)
      simpa only [hp, ENNReal.toReal_one, ENNReal.rpow_one] using
        Measure.modulusOfSmoothness_rpow_min_le_two_pow_mul (μ := μ) (p := p) (f - g) r t

namespace CompatibleCouple

/-- **Lower bound for the Sobolev `K`-functional at every scale.** The modulus of order `r`
is at most `2^r K(t^r, f; Lᵖ, W^{r,p})` for every `t ≥ 0`. -/
theorem modulusOfSmoothness_le_kFunctional_lpSobolevGraph (r : ℕ) (ht : 0 ≤ t) (f : Lp F p μ) :
    μ.modulusOfSmoothness p r f t ≤ 2 ^ r * ENNReal.ofReal
      ((lpSobolevGraph F μ p r).kFunctional (t ^ r) ((lpSobolevGraph F μ p r).fstToSum f)) := by
  rw [kFunctional_lpSobolevGraph_fstToSum r (pow_nonneg ht r), ENNReal.ofReal_iInf,
    ENNReal.mul_iInf_of_ne (by positivity) (by finiteness)]
  refine le_iInf fun u ↦
    (modulusOfSmoothness_le_mul_eLpNorm_sub_add_mul_eNorm_highest f u t).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), mul_add]
  simp only [ENNReal.ofReal_mul (pow_nonneg ht r), ENNReal.ofReal_pow ht, ofReal_norm]
  refine add_le_add (le_of_eq ?_) (le_trans ?_ (le_mul_of_one_le_left' (one_le_pow₀ one_le_two)))
  · rw [Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _), coeFn_lpSobolevGraph_embed₁]
  · exact mul_le_mul_right (eNorm_le_iff_norm_le.mpr (norm_sobolevGraph_highest_apply_le u)) _

/-- **Inhomogeneous lower bound for the Sobolev `K`-functional.** For `0 ≤ t ≤ 1` the same
functional also controls the low-order term `t^r ‖f‖ₚ` with constant one. -/
theorem modulusOfSmoothness_add_le_kFunctional_lpSobolevGraph (r : ℕ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (f : Lp F p μ) :
    μ.modulusOfSmoothness p r f t + ENNReal.ofReal t ^ r * ‖f‖ₑ ≤
      (2 ^ r + 1) * ENNReal.ofReal
        ((lpSobolevGraph F μ p r).kFunctional (t ^ r) ((lpSobolevGraph F μ p r).fstToSum f)) := by
  rw [add_mul, one_mul]
  refine add_le_add (modulusOfSmoothness_le_kFunctional_lpSobolevGraph r ht f) ?_
  have h := min_one_mul_norm_le_kFunctional (pow_nonneg ht r) ((lpSobolevGraph F μ p r).fstToSum f)
  rw [min_eq_right (pow_le_one₀ ht ht'), norm_lpSobolevGraph_fstToSum] at h
  simpa only [ENNReal.ofReal_mul (pow_nonneg ht r), ENNReal.ofReal_pow ht, ofReal_norm] using
    ENNReal.ofReal_le_ofReal h

end CompatibleCouple

end TauCeti
