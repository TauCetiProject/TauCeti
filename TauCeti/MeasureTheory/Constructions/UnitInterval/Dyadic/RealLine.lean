/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
public import TauCeti.MeasureTheory.Integral.ComapSubtype
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dyadic cells as intervals of the real line

The image of a unit-interval dyadic cell of level `k` and position `i` agrees almost
everywhere with the half-open real interval `[i / 2^k, (i + 1) / 2^k)`. The possible
discrepancy is the null endpoint `1`. Consequently the Bochner integral over the cell
is the integral over that real interval. This identifies coefficients computed using
the unit-interval dyadic filtration with coefficients computed on the real line.
-/

public section

open MeasureTheory Set
open scoped unitInterval

namespace TauCeti.unitInterval

/-- The real image of a dyadic cell agrees almost everywhere with the corresponding
half-open interval. Only the right endpoint of the unit interval can differ. -/
theorem image_dyadicCell_two_pow_add_ae_eq_Ico {k i : ℕ} (hi : i < 2 ^ k) :
    ((↑) '' dyadicCell (2 ^ k + i) : Set ℝ) =ᵐ[volume]
      Ico ((i : ℝ) / 2 ^ k) (((i : ℝ) + 1) / 2 ^ k) := by
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hi' : (i : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast hi
  have hne : ∀ᵐ x : ℝ, x ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 hx
    have h := (mem_dyadicCell_two_pow_add_iff hi ht1).1 ht
    exact ⟨(div_le_iff₀ hpow).2 (by simpa [mul_comm] using h.1),
      (lt_div_iff₀ hpow).2 (by simpa [mul_comm] using h.2)⟩
  · intro h
    have h0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg i) hpow.le).trans h.1
    have h1 : x < 1 := h.2.trans_le ((div_le_one hpow).2 hi')
    refine ⟨⟨x, h0, h1.le⟩, ?_, rfl⟩
    exact (mem_dyadicCell_two_pow_add_iff hi h1).2
      ⟨by simpa [mul_comm] using (div_le_iff₀ hpow).1 h.1,
        by simpa [mul_comm] using (lt_div_iff₀ hpow).1 h.2⟩

/-- Integrating the restriction of a real-line function over a unit-interval dyadic cell
is the same as integrating it over the corresponding half-open real interval. No
integrability assumption is needed. -/
theorem setIntegral_dyadicCell_two_pow_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k i : ℕ} (hi : i < 2 ^ k) (f : ℝ → E) :
    ∫ t in dyadicCell (2 ^ k + i), f (t : ℝ) =
      ∫ t in Ico ((i : ℝ) / 2 ^ k) (((i : ℝ) + 1) / 2 ^ k), f t := by
  rw [_root_.unitInterval.volume_def, setIntegral_subtype measurableSet_Icc]
  exact setIntegral_congr_set (image_dyadicCell_two_pow_add_ae_eq_Ico hi)

end TauCeti.unitInterval
