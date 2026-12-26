/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Discrete.NormalizedTrace
public import TauCeti.RingTheory.Valuation.Spectral

/-!
# Spectral norm bounds for normalized traces from the different

For a finite extension of a complete discretely normed ultrametric field of characteristic
zero, the different exponent, ramification rounding loss and extension degree give a bound
on the spectral norm of the normalized trace. A real exponent is obtained by normalizing
the discrete order using a scalar of norm strictly below one, especially the residue
characteristic `p`. This permits summable losses in towers.

## References

* O. Brinon and B. Conrad, *CMI Summer School Notes on p-adic Hodge Theory*, §13.1,
  Lemmas 13.1.6, 13.1.8, Proposition 13.1.9 and Lemma 13.1.10 (pp. 201–205).
* J.-P. Serre, *Local Fields*, Chapter III, §3, Proposition 7.
-/

open scoped NNReal
open IsLocalRing

public section

namespace TauCeti

variable (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field L] [Algebra K L] [FiniteDimensional K L] [CharZero K]
  [(NormedField.valuation (K := K)).IsRankOneDiscrete]

local notation "v" => (NormedField.valuation (K := K))
local notation "w" => spectralValuation K L

local notation "d" =>
  multiplicity (maximalIdeal (Valuation.valuationSubring (spectralValuation K L)))
    (differentIdeal (Valuation.valuationSubring (NormedField.valuation (K := K)))
      (Valuation.valuationSubring (spectralValuation K L)))
local notation "e" => Valuation.ramificationIdx (spectralValuation K L) K

/-- The different and rounding loss bound the norm of the normalized trace via the inverse
norm of any nonzero scalar whose valuation absorbs that loss. -/
theorem norm_normalizedTrace_le_of_different_loss (c : K) (hc : c ≠ 0)
    (h : (w).normalizedRealAddVal (algebraMap K L (Module.finrank K L : K)) + (e - 1 : ℕ) ≤
      (d : WithTop ℝ) + (w).normalizedRealAddVal (algebraMap K L c)) (x : L) :
    ‖Algebra.normalizedTrace K L x‖ ≤ ‖c‖⁻¹ * spectralNorm K L x := by
  have hv := Valuation.mul_normalizedTrace_le_of_different_loss v w c h x
  rw [← NNReal.coe_le_coe, coe_spectralValuation, coe_spectralValuation,
    spectralNorm_extends, norm_mul] at hv
  rw [mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ (norm_pos_iff.mpr hc)).2 (by simpa only [mul_comm] using hv)

/-- A real-valued loss bound in the normalization in which b has valuation one yields a
norm estimate for the normalized trace. The real exponent is useful for summable losses
across a tower of finite extensions. -/
theorem norm_normalizedTrace_le_rpow_of_different_loss {b : K} (hb : b ≠ 0) (hb1 : ‖b‖ < 1)
    (B : ℝ)
    (h : (Valuation.ord (w).discreteNormalization
        (algebraMap K L (Module.finrank K L : K)) : ℝ) + (e - 1 : ℕ) ≤
      (d : ℝ) + B * (Valuation.ord (w).discreteNormalization (algebraMap K L b) : ℝ))
    (x : L) : ‖Algebra.normalizedTrace K L x‖ ≤ ‖b‖ ^ (-B) * spectralNorm K L x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [spectralNorm_zero]
  rcases eq_or_ne (Algebra.normalizedTrace K L x) 0 with ht0 | ht0
  · rw [ht0, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (spectralNorm_nonneg x)
  set a := algebraMap K L b with ha_def
  set z := algebraMap K L (Algebra.normalizedTrace K L x) with hz_def
  have hz : z ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr ht0
  have ha : a ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hb
  have horder := Valuation.ord_add_different_le_normalizedTrace_add v w ht0
  have hv : (Valuation.ord (w).discreteNormalization x : ℝ) + d ≤
      (Valuation.ord (w).discreteNormalization (algebraMap K L (Module.finrank K L : K)) : ℝ) +
        (Valuation.ord (w).discreteNormalization z : ℝ) + (e - 1 : ℕ) := by
    rw [hz_def]
    exact_mod_cast horder
  have hanorm : spectralNorm K L a < 1 := by rwa [ha_def, spectralNorm_extends]
  have hp : (0 : ℝ) < Valuation.ord (w).discreteNormalization a := by
    exact_mod_cast ord_discreteNormalization_pos_of_spectralNorm_lt_one K L ha hanorm
  have hle : (Valuation.ord (w).discreteNormalization x : ℝ) -
      B * Valuation.ord (w).discreteNormalization a ≤
        Valuation.ord (w).discreteNormalization z := by
    linarith
  have hdiv : (Valuation.ord (w).discreteNormalization x : ℝ) /
      Valuation.ord (w).discreteNormalization a - B ≤
        (Valuation.ord (w).discreteNormalization z : ℝ) /
          Valuation.ord (w).discreteNormalization a := by
    apply (le_div_iff₀ hp).mpr
    rwa [sub_mul, div_mul_cancel₀ _ hp.ne']
  rw [← spectralNorm_extends (K := K) (L := L) (Algebra.normalizedTrace K L x),
    ← spectralNorm_extends (K := K) (L := L) b, ← hz_def, ← ha_def]
  have hnormpos : 0 < spectralNorm K L a := by
    rw [ha_def, spectralNorm_extends]
    exact norm_pos_iff.mpr hb
  rw [spectralNorm_eq_rpow_ord_div_ord K L ha hanorm hz,
    spectralNorm_eq_rpow_ord_div_ord K L ha hanorm hx, ← Real.rpow_add hnormpos]
  exact Real.rpow_le_rpow_of_exponent_ge hnormpos hanorm.le (by linarith)

/-- The real loss estimate for the normalized trace, in p-normalization, expressed in terms
of the p-adic valuation of the extension degree. -/
theorem norm_normalizedTrace_le_rpow_of_padicValNat_loss (p : ℕ) [Fact p.Prime]
    (hpK : ‖(p : K)‖ < 1) (B : ℝ)
    (h : (padicValNat p (Module.finrank K L) : ℝ) *
        (Valuation.ord (w).discreteNormalization (algebraMap K L (p : K)) : ℝ) + (e - 1 : ℕ) ≤
      (d : ℝ) + B * (Valuation.ord (w).discreteNormalization (algebraMap K L (p : K)) : ℝ))
    (x : L) :
    ‖Algebra.normalizedTrace K L x‖ ≤ ‖(p : K)‖ ^ (-B) * spectralNorm K L x := by
  apply norm_normalizedTrace_le_rpow_of_different_loss K L
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hpK B _ x
  rw [ord_discreteNormalization_algebraMap_natCast_eq_padicValNat_mul K L p hpK
    Module.finrank_pos.ne']
  exact_mod_cast h

end TauCeti
