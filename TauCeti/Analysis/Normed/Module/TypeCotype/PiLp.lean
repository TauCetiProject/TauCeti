/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Probability.RandomSums.Norm.PiLp

/-!
# Type and cotype lower bounds from isometric copies of `ℓʳₙ`

Let `1 ≤ r < ∞` and let `n ≠ 0` vectors of a normed space `F` span `ℓʳₙ` isometrically. Their
random sum with coefficient law `ν` has `r`-th moment `n ^ (1 / r)` times the scalar `r`-th moment
`‖ξ‖ᵣ` (`MeasureTheory.Measure.lawNorm_eq_of_norm_sum_smul_eq`), and their `ℓᵖ` norm is
`n ^ (1 / p)` (`PiLp.ofReal_norm_toLp_eq_of_norm_sum_smul_eq`). So the type constant of `F` at
length `n` is at least `‖ξ‖ᵣ n ^ (1/r - 1/p)`, and the cotype constant at least
`n ^ (1/q - 1/r) / ‖ξ‖ᵣ`. If such copies exist for every `n`, these bounds make the optimal type
constant infinite for `p > r`, moments `s ≥ r` and `‖ξ‖ᵣ ≠ 0`, and the optimal cotype constant
infinite for `q < r`, moments `s ≤ r` and `‖ξ‖ᵣ < ∞`. Without these moment conditions the bounds
are vacuous: for `ν = dirac 0` every random sum vanishes and the type constant is `0`.

## Main results

* `TauCeti.TypeCotype.eLpNorm_mul_rpow_le_typeAt_of_norm_sum_smul_eq`: the type lower bound, at
  every moment `s ≥ r`.
* `TauCeti.TypeCotype.rpow_mul_inv_eLpNorm_le_cotypeAt_of_norm_sum_smul_eq`: the cotype lower
  bound, at every moment `s ≤ r`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.1.6, p. 58.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {p q r s : ℝ≥0∞} [Fact (1 ≤ r)] {n : ℕ}

/-- **Type lower bound from an isometric copy of `ℓʳₙ`.** If `n ≠ 0` vectors of `F` span `ℓʳₙ`
isometrically, then the type constant of `F` at length `n`, sequence exponent `p` and every
moment `s ≥ r` is at least `‖ξ‖ᵣ n ^ (1/r - 1/p)`. -/
theorem eLpNorm_mul_rpow_le_typeAt_of_norm_sum_smul_eq [Fact (1 ≤ p)] {y : Fin n → F}
    (hy : ∀ c : Fin n → 𝕜, ‖∑ i, c i • y i‖ = ‖WithLp.toLp r c‖) (hn : n ≠ 0) (hrs : r ≤ s) :
    eLpNorm id r ν * (n : ℝ≥0∞) ^ (r.toReal⁻¹ - p.toReal⁻¹) ≤ typeAt F ν p s n := by
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc
    eLpNorm id r ν * (n : ℝ≥0∞) ^ (r.toReal⁻¹ - p.toReal⁻¹) =
        lawNorm ν r y / ENNReal.ofReal ‖WithLp.toLp p y‖ := by
      rw [lawNorm_eq_of_norm_sum_smul_eq hy hn, PiLp.ofReal_norm_toLp_eq_of_norm_sum_smul_eq hy hn,
        ENNReal.rpow_sub _ _ hn₀ (ENNReal.natCast_ne_top n), mul_div_assoc]
    _ ≤ typeAt F ν p r n := div_le_typeAt y
    _ ≤ typeAt F ν p s n := typeAt_mono_moment hrs

/-- **Cotype lower bound from an isometric copy of `ℓʳₙ`.** If `n ≠ 0` vectors of `F` span `ℓʳₙ`
isometrically, then the cotype constant of `F` at length `n`, sequence exponent `q` and every
moment `s ≤ r` is at least `n ^ (1/q - 1/r) / ‖ξ‖ᵣ`. -/
theorem rpow_mul_inv_eLpNorm_le_cotypeAt_of_norm_sum_smul_eq [Fact (1 ≤ q)] {y : Fin n → F}
    (hy : ∀ c : Fin n → 𝕜, ‖∑ i, c i • y i‖ = ‖WithLp.toLp r c‖) (hn : n ≠ 0) (hsr : s ≤ r) :
    (n : ℝ≥0∞) ^ (q.toReal⁻¹ - r.toReal⁻¹) * (eLpNorm id r ν)⁻¹ ≤ cotypeAt F ν q s n := by
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hn₁ : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  calc
    (n : ℝ≥0∞) ^ (q.toReal⁻¹ - r.toReal⁻¹) * (eLpNorm id r ν)⁻¹ =
        ENNReal.ofReal ‖WithLp.toLp q y‖ / lawNorm ν r y := by
      rw [lawNorm_eq_of_norm_sum_smul_eq hy hn, PiLp.ofReal_norm_toLp_eq_of_norm_sum_smul_eq hy hn,
        div_eq_mul_inv, ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_ne_zero hn₀ hn₁))
          (Or.inr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hn₀) hn₁).ne'),
        ENNReal.rpow_sub _ _ hn₀ hn₁, div_eq_mul_inv]
      ring
    _ ≤ cotypeAt F ν q r n := div_le_cotypeAt y
    _ ≤ cotypeAt F ν q s n := cotypeAt_anti_moment hsr

end TauCeti.TypeCotype
