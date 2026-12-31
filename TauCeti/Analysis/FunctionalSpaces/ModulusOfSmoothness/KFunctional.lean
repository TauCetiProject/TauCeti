/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness.Sobolev.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.Couple
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness.Marchaud
import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness.Sobolev.Approximation
import TauCeti.MeasureTheory.Function.LpSeminorm.Restrict

/-!
# The Sobolev `K`-functional and the modulus of smoothness

For `1 ≤ p ≤ ∞` on a finite-dimensional real normed space with Haar measure, the `K`-functional of
`(Lᵖ, W^{r,p})` is equivalent to the modulus of smoothness of order `r` (Johnen–Scherer): there is
a constant `C`, independent of `f` and `t`, with

`ωᵣ(f, t)ₚ + min(1, t^r) ‖f‖ₚ ≤ (2^r + 1) K(t^r, f; Lᵖ, W^{r,p})` for `t ≥ 0`, and
`K(t^r, f; Lᵖ, W^{r,p}) ≤ C (ωᵣ(f, t)ₚ + min(1, t^r) ‖f‖ₚ)` for `t > 0`.

The additional term, `t^r ‖f‖ₚ` for `t ≤ 1`, accounts for the use of the full Sobolev norm rather
than the seminorm of the highest derivative. We use `TauCeti.CompatibleCouple.lpSobolevGraph` at
`Ω = ⊤`, transporting the input to `Lᵖ(μ.restrict ⊤)` by `TauCeti.castLpₗᵢ`. The bounds apply to
Banach-valued functions.

The upper bound at `t = 0` would say that every `f ∈ Lᵖ` is a limit in `Lᵖ` of Sobolev functions,
which fails for `p = ∞`.

## Main results

* `TauCeti.CompatibleCouple.modulusOfSmoothness_add_mul_eNorm_le_kFunctional_lpSobolevGraph`: the
  lower bound.
* `TauCeti.CompatibleCouple.exists_kFunctional_lpSobolevGraph_le_modulusOfSmoothness_add_mul_eNorm`:
  the upper bound.

## References

* H. Johnen and K. Scherer, *On the equivalence of the K-functional and moduli of continuity*,
  Lecture Notes in Mathematics 571 (1977), 119–140.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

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

private theorem ofReal_kFunctional_lpSobolevGraph_le (r : ℕ) (ht : 0 ≤ t) (f : Lp F p μ)
    (u : (sobolevGraph μ ⊤ p F r).Carrier) :
    ENNReal.ofReal ((lpSobolevGraph F μ ⊤ p r).kFunctional (t ^ r)
        ((lpSobolevGraph F μ ⊤ p r).fstToSum
          (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm f))) ≤
      eLpNorm (⇑f - ⇑((sobolevGraph μ ⊤ p F r).value u)) p μ + ENNReal.ofReal t ^ r * ‖u‖ₑ := by
  have hf : ⇑(castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm f) = f :=
    funext (coeFn_castLpₗᵢ _ f)
  rw [kFunctional_lpSobolevGraph_fstToSum r (pow_nonneg ht r), ENNReal.ofReal_iInf]
  refine (iInf_le _ u).trans_eq ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), ENNReal.ofReal_mul (pow_nonneg ht r),
    ENNReal.ofReal_pow ht, ofReal_norm, ofReal_norm, Lp.eNorm_def,
    eLpNorm_congr_ae (Lp.coeFn_sub _ _), eLpNorm_restrict_coe_opens_top, hf]

variable (F p μ) in
/-- **Johnen–Scherer upper bound on the whole space.** For `t > 0`, the Sobolev `K`-functional is at
most a constant multiple of `ωᵣ(f, t)ₚ + t^r ‖f‖ₚ`. The constant does not depend on `f` or `t`. For
`t > 1` the factor `t^r` can be replaced by `1`; see
`exists_kFunctional_lpSobolevGraph_le_modulusOfSmoothness_add_mul_eNorm`. -/
theorem exists_kFunctional_lpSobolevGraph_le_modulusOfSmoothness_add_pow_mul_eNorm (r : ℕ) :
    ∃ C : ℝ≥0, ∀ (f : Lp F p μ) {t : ℝ}, 0 < t →
      ENNReal.ofReal ((lpSobolevGraph F μ ⊤ p r).kFunctional (t ^ r)
        ((lpSobolevGraph F μ ⊤ p r).fstToSum
          (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm f))) ≤
      C * (μ.modulusOfSmoothness p r f t + ENNReal.ofReal t ^ r * ‖f‖ₑ) := by
  obtain ⟨C, hC⟩ := exists_sobolevGraph_eLpNorm_sub_le_modulusOfSmoothness F μ p r
  refine ⟨C * (1 + ∑ n ∈ Finset.range (r + 1), (2 ^ (r + 1)) ^ (r - n) * 2 ^ n),
    fun f t ht ↦ ?_⟩
  obtain ⟨u, hfu, hu⟩ := hC f ht
  set X := μ.modulusOfSmoothness p r f t + ENNReal.ofReal t ^ r * ‖f‖ₑ with hX
  have hterm {n : ℕ} (hn : n ∈ Finset.range (r + 1)) :
      ENNReal.ofReal t ^ r * (ENNReal.ofReal t⁻¹ ^ n * μ.modulusOfSmoothness p n f t) ≤
        (2 ^ (r + 1)) ^ (r - n) * 2 ^ n * X := by
    have hn' : n ≤ r := Finset.mem_range_succ_iff.1 hn
    have hpow : ENNReal.ofReal t ^ r * ENNReal.ofReal t⁻¹ ^ n = ENNReal.ofReal t ^ (r - n) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn'
      rw [Nat.add_sub_cancel, pow_add, mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul ht.le,
        mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one, one_pow, mul_one]
    rw [← mul_assoc, hpow]
    obtain rfl | hlt := hn'.eq_or_lt
    · simpa using le_mul_of_one_le_of_le (one_le_pow₀ one_le_two) (le_self_add (b := _))
    · refine (Measure.ofReal_pow_mul_modulusOfSmoothness_le (f : E → F) Fact.out hlt t).trans ?_
      rw [mul_assoc, ← Lp.eNorm_def, hX, mul_add (2 ^ n)]
      gcongr
      exact le_mul_of_one_le_left' (one_le_pow₀ one_le_two)
  calc _ ≤ _ := ofReal_kFunctional_lpSobolevGraph_le r ht.le f u
    _ ≤ C * X + ENNReal.ofReal t ^ r * (C * ∑ n ∈ Finset.range (r + 1),
        ENNReal.ofReal t⁻¹ ^ n * μ.modulusOfSmoothness p n f t) := by
      gcongr
      exact hfu.trans (by gcongr; exact le_self_add)
    _ ≤ C * X + C * ∑ n ∈ Finset.range (r + 1), (2 ^ (r + 1)) ^ (r - n) * 2 ^ n * X := by
      rw [mul_left_comm, Finset.mul_sum]
      gcongr _ + _ * ?_
      exact Finset.sum_le_sum fun n hn ↦ hterm hn
    _ = _ := by
      rw [← Finset.sum_mul]
      push_cast
      ring

variable (F p μ) in
/-- **Upper bound for the Sobolev `K`-functional at every positive scale.** For `t > 0` the
functional is at most a constant multiple of `ωᵣ(f, t)ₚ + min(1, t^r) ‖f‖ₚ`. The constant does not
depend on `f` or `t`. -/
theorem exists_kFunctional_lpSobolevGraph_le_modulusOfSmoothness_add_mul_eNorm (r : ℕ) :
    ∃ C : ℝ≥0, ∀ (f : Lp F p μ) {t : ℝ}, 0 < t →
      ENNReal.ofReal ((lpSobolevGraph F μ ⊤ p r).kFunctional (t ^ r)
        ((lpSobolevGraph F μ ⊤ p r).fstToSum
          (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm f))) ≤
      C * (μ.modulusOfSmoothness p r f t + min 1 (ENNReal.ofReal t ^ r) * ‖f‖ₑ) := by
  obtain ⟨C, hC⟩ :=
    exists_kFunctional_lpSobolevGraph_le_modulusOfSmoothness_add_pow_mul_eNorm F μ p r
  refine ⟨max C 1, fun f t ht ↦ ?_⟩
  obtain ht₁ | ht₁ := le_total t 1
  · rw [min_eq_right (pow_le_one₀ bot_le (ENNReal.ofReal_le_one.2 ht₁))]
    exact (hC f ht).trans (by gcongr; exact le_max_left _ _)
  · rw [min_eq_left (one_le_pow₀ (ENNReal.one_le_ofReal.2 ht₁)), one_mul]
    calc _ ≤ ‖f‖ₑ := (ENNReal.ofReal_le_ofReal
          (kFunctional_fstToSum_le _ (pow_nonneg ht.le r) _)).trans_eq (by
            rw [ofReal_norm, LinearIsometryEquiv.eNorm_map])
      _ ≤ (max C 1 : ℝ≥0) * ‖f‖ₑ :=
        le_mul_of_one_le_left' (by exact_mod_cast le_max_right C 1)
      _ ≤ _ := by gcongr; exact le_add_self

end TauCeti.CompatibleCouple
