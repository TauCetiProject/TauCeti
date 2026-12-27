/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness.Sobolev
public import TauCeti.Analysis.Sobolev.GraphStep.Couple
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.MeasureTheory.Function.LpSeminorm.Restrict

/-!
# The modulus of smoothness as a lower bound for the Sobolev `K`-functional

For `1 ≤ p ≤ ∞` and `t ≥ 0` on a finite-dimensional real normed space with Haar measure,

`ωᵣ(f, t)ₚ + min(1, t^r) ‖f‖ₚ ≤ (2^r + 1) K(t^r, f; Lᵖ, W^{r,p})`.

This is one direction of the Johnen–Scherer comparison. The additional term, `t^r ‖f‖ₚ` for
`t ≤ 1`, accounts for the use of the full Sobolev norm rather than the seminorm of the highest
derivative. We use `TauCeti.CompatibleCouple.lpSobolevGraph` at `Ω = ⊤`, transporting the
input to `Lᵖ(μ.restrict ⊤)` by `TauCeti.castLpₗᵢ`. The bounds apply to Banach-valued functions.

## References

* H. Johnen and K. Scherer, *On the equivalence of the K-functional and moduli of continuity*,
  Lecture Notes in Mathematics 571 (1977), 119–140.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {t : ℝ}

/-- **Lower bound for the Sobolev `K`-functional at every scale.** The modulus of order `r`
is at most `2^r K(t^r, f; Lᵖ, W^{r,p})` for every `t ≥ 0`. -/
theorem modulusOfSmoothness_le_kFunctional_lpSobolevGraph (r : ℕ) (ht : 0 ≤ t) (f : Lp F p μ) :
    μ.modulusOfSmoothness p r f t ≤ 2 ^ r * ENNReal.ofReal
      ((lpSobolevGraph F μ ⊤ p r).kFunctional (t ^ r) ((lpSobolevGraph F μ ⊤ p r).fstToSum
        (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm f))) := by
  rw [kFunctional_lpSobolevGraph_fstToSum r (pow_nonneg ht r), ENNReal.ofReal_iInf,
    ENNReal.mul_iInf_of_ne (by positivity) (by finiteness)]
  refine le_iInf fun u ↦
    (modulusOfSmoothness_le_mul_eLpNorm_sub_add_mul_eNorm_highest f u t).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), mul_add]
  simp only [ENNReal.ofReal_mul (pow_nonneg ht r), ENNReal.ofReal_pow ht, ofReal_norm]
  refine add_le_add (le_of_eq ?_) (le_trans ?_ (le_mul_of_one_le_left' (one_le_pow₀ one_le_two)))
  · have hf : ⇑(castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm f) = f :=
      funext (coeFn_castLpₗᵢ _ f)
    rw [Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _), eLpNorm_restrict_coe_opens_top,
      hf]
  · exact mul_le_mul_right (eNorm_le_iff_norm_le.mpr (norm_sobolevGraph_highest_apply_le u)) _

/-- **Inhomogeneous lower bound for the Sobolev `K`-functional.** For `t ≥ 0` the same
functional also controls the low-order term `min(1, t^r) ‖f‖ₚ` with constant one. -/
theorem modulusOfSmoothness_add_mul_eNorm_le_kFunctional_lpSobolevGraph (r : ℕ) (ht : 0 ≤ t)
    (f : Lp F p μ) :
    μ.modulusOfSmoothness p r f t + min 1 (ENNReal.ofReal t ^ r) * ‖f‖ₑ ≤
      (2 ^ r + 1) * ENNReal.ofReal
        ((lpSobolevGraph F μ ⊤ p r).kFunctional (t ^ r) ((lpSobolevGraph F μ ⊤ p r).fstToSum
          (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm f))) := by
  rw [add_mul, one_mul]
  refine add_le_add (modulusOfSmoothness_le_kFunctional_lpSobolevGraph r ht f) ?_
  have h := min_one_mul_norm_le_kFunctional (pow_nonneg ht r) ((lpSobolevGraph F μ ⊤ p r).fstToSum
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm f))
  rw [norm_lpSobolevGraph_fstToSum, LinearIsometryEquiv.norm_map] at h
  simpa only [ENNReal.ofReal_mul (le_min zero_le_one (pow_nonneg ht r)),
    ENNReal.ofReal_mono.map_min, ENNReal.ofReal_one, ENNReal.ofReal_pow ht, ofReal_norm] using
    ENNReal.ofReal_le_ofReal h

/-- **Johnen–Scherer lower bound on the whole space.** For `0 ≤ t ≤ 1`, the Sobolev
`K`-functional controls `ωᵣ(f, t)ₚ + t^r ‖f‖ₚ`. -/
theorem modulusOfSmoothness_add_mul_eNorm_le_kFunctional_lpSobolevGraph_of_le_one (r : ℕ)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (f : Lp F p μ) :
    μ.modulusOfSmoothness p r f t + ENNReal.ofReal t ^ r * ‖f‖ₑ ≤
      (2 ^ r + 1) * ENNReal.ofReal
        ((lpSobolevGraph F μ ⊤ p r).kFunctional (t ^ r) ((lpSobolevGraph F μ ⊤ p r).fstToSum
          (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm f))) := by
  simpa only [min_eq_right (pow_le_one₀ (n := r) bot_le (ENNReal.ofReal_le_one.2 ht₁))] using
    modulusOfSmoothness_add_mul_eNorm_le_kFunctional_lpSobolevGraph r ht f

end TauCeti.CompatibleCouple
