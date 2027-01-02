/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.Probability.Process.JohnNirenberg.UnitSum
import TauCeti.Probability.RandomSums.Gaussian.ExpSquare

/-!
# Existence of moment multipliers over a real or complex scalar field

Unit laws (real signs or uniform phases) and standard Gaussian laws over `ℝ` or `ℂ` have a finite
moment multiplier `TauCeti.MomentBound` from any nonzero order to any finite order. The statement is
uniform in the scalar field, and its constant is not explicit. Explicit multipliers are in
`TauCeti.Probability.RandomSums.MomentBound.Real` and
`TauCeti.Probability.RandomSums.MomentBound.Complex`.

Multipliers from the second moment to all higher ones are known for both laws
(`MeasureTheory.Measure.IsUnitLaw.momentBound_mul_div` and
`MeasureTheory.Measure.IsStandardGaussianLaw.momentBound_two_mul`). Lower moments on the right-hand
side follow by extrapolation (`MeasureTheory.eLpNorm_le_rpow_mul_eLpNorm_of_eLpNorm_le_mul`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1–6.2, pp. 10–26.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- For a unit or standard Gaussian probability law over `ℝ` or `ℂ`, there is a finite multiplier
from the moment norms of any order `p ≠ 0`, possibly infinite, to those of any order `q ≠ ∞`,
possibly zero, of random sums in a seminormed space over the same field. -/
theorem exists_momentBound_of_isUnitLaw_or_isStandardGaussianLaw
    {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ ∞) :
    ∃ K : ℝ≥0, MomentBound ν E q p K := by
  -- Compare the second moment with the moment of order `q + 3`, which is larger than `2` and `q`.
  -- Work in the separation quotient, since `MemLp.sum_smul_pi` below needs a normed space.
  have hr : q + 3 ≠ ∞ := by finiteness
  have h2r : 2 < q + 3 := (by norm_num : (2 : ℝ≥0∞) < 3).trans_le le_add_self
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, MomentBound ν (SeparationQuotient E) (q + 3) 2 K := by
    rcases hν with hν | hν
    · exact ⟨_, (hν.momentBound_mul_div one_le_two (le_max_left 2 (q + 3).toReal)).mono_exponent
        ((ENNReal.le_ofReal_iff_toReal_le hr (by positivity)).2 (le_max_right _ _)) (by simp)⟩
    · obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hr
      exact ⟨_, (hν.momentBound_two_mul k).mono_exponent
        (hk.le.trans (by exact_mod_cast (by omega : k ≤ 2 * k))) le_rfl⟩
  -- A nonzero constant commutes with the coercion to `ℝ≥0∞` under every real power.
  have hK₁ := hK.mono (le_add_of_nonneg_right zero_le_one : K ≤ K + 1)
  -- Extrapolate this comparison down to the order `min p 2`.
  have hmem : MemLp id (q + 3) ν := hν.elim (·.memLp_id _) (·.memLp_id hr)
  have hmin : min p 2 ≤ 2 := min_le_right p 2
  have hmin₀ : min p 2 ≠ 0 := by simp [hp]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, ∀ (n : ℕ) (x : Fin n → SeparationQuotient E),
      eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) (q + 3) (.pi fun _ ↦ ν) ≤
        ((K + 1 : ℝ≥0) : ℝ≥0∞) ^ θ *
          eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) (min p 2) (.pi fun _ ↦ ν) :=
    ⟨_, fun n x ↦ eLpNorm_le_rpow_mul_eLpNorm_of_eLpNorm_le_mul hmin₀ hmin h2r
      (hmin.trans h2r.le) le_rfl (hmem.sum_smul_pi x).eLpNorm_ne_top (momentBound_iff.1 hK₁ n x)⟩
  have h : MomentBound ν (SeparationQuotient E) (q + 3) (min p 2) ((K + 1) ^ θ) :=
    momentBound_iff.2 fun n x ↦ by
      simpa only [ENNReal.coe_rpow_of_ne_zero (by positivity : K + 1 ≠ 0)] using hθ n x
  exact ⟨_, h.of_separationQuotient.mono_exponent le_self_add (min_le_left p 2)⟩

end TauCeti
