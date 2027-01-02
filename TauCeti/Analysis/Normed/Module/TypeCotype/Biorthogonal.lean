/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Basic
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Product

/-!
# Cotype and mask inequalities from biorthogonal tests

For coordinates with biorthogonal tests, the optimal constants defined by ratios give
multiplicative bounds on every tuple. Biorthogonality recovers the coefficients when the
denominator vanishes. For double sums the products of the tests do the same for arrays.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {ν : Measure 𝕜} {n : ℕ} {s : ℝ≥0∞} [Fact (1 ≤ s)]
  {β : Fin n → (Fin n → 𝕜) → 𝕜}

/-- The fixed-length cotype inequality needs no separate finiteness hypothesis when the
coordinates have biorthogonal tests. A zero random norm then forces every coefficient to vanish. -/
theorem ofReal_norm_toLp_le_cotypeAt_mul_of_biorthogonalAt {q : ℝ≥0∞}
    (h : BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) β s (Measure.pi fun _ ↦ ν))
    (x : Fin n → E) :
    ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ cotypeAt E ν q s n * lawNorm ν s x := by
  rcases eq_or_ne (lawNorm ν s x) 0 with h0 | h0
  · rw [lawNorm_def] at h0
    have hx : ‖WithLp.toLp q x‖ = 0 :=
      PiLp.norm_eq_zero_iff.mpr (by simp [h.eq_zero_of_eLpNorm_sum_smul_eq_zero h0])
    simp [hx]
  · refine (ENNReal.div_le_iff_le_mul (.inl h0) (.inl ?_)).1 (div_le_cotypeAt x)
    rw [lawNorm_def]
    exact (memLp_sum_smul_const h.memLp_left x).eLpNorm_ne_top

/-- Biorthogonal tests for the coordinates suffice for the mask inequality, without symmetry
or a restriction on the moduli of the coordinates. -/
theorem doubleNorm_smul_le_maskConst_mul_of_biorthogonalAt
    [SFinite (Measure.pi fun _ : Fin n ↦ ν)]
    (h : BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) β s (Measure.pi fun _ ↦ ν))
    {M : Mask} {a : Fin n × Fin n → 𝕜} (ha : M.Allowed a) (x : Fin n × Fin n → E) :
    doubleNorm ν s (a • x) ≤ maskConst E M ν s * doubleNorm ν s x := by
  rcases eq_or_ne (doubleNorm ν s x) 0 with h0 | h0
  · rw [doubleNorm_eq_eLpNorm_sum] at h0
    simp [(h.prod h).eq_zero_of_eLpNorm_sum_smul_eq_zero h0]
  · refine (ENNReal.div_le_iff_le_mul (.inl h0) (.inl ?_)).1 (div_le_maskConst x ha)
    rw [doubleNorm_eq_eLpNorm_sum]
    exact (memLp_sum_smul_const (h.prod h).memLp_left x).eLpNorm_ne_top

end TauCeti.TypeCotype
