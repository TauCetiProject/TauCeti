/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Semicircle.LocationScale
public import TauCeti.Probability.FreeProbability.FreeConvolution.Additive.Power
public import TauCeti.Probability.FreeProbability.Semicircular.Law

/-!
# Free additive convolution of Wigner semicircle laws

The location-scale Wigner semicircle laws `TauCeti.Probability.semicircleReal m v` on `ℝ` form a
two-parameter semigroup under `MeasureTheory.Measure.freeConv`: both centres and variances
add, including in the degenerate zero-variance Dirac cases. Consequently, taking the `n`-fold free
additive convolution power scales both the centre and the variance by `n`, including `n = 0`.

## Main results

* `TauCeti.Probability.rSeries_semicircleReal`:
  `(semicircleReal m v).rSeries = PowerSeries.C m + PowerSeries.C (v : ℝ) * PowerSeries.X`.
* `TauCeti.Probability.freeCumulant_semicircleReal`,
  `TauCeti.Probability.freeCumulant_semicircleReal_two`,
  `TauCeti.Probability.freeCumulant_semicircleReal_of_three_le`: free cumulants of order
  `n ≥ 2` of `semicircleReal m v`.
* `TauCeti.Probability.semicircleReal_freeConv_semicircleReal`:
  `(semicircleReal m₁ v₁).freeConv (semicircleReal m₂ v₂) = semicircleReal (m₁ + m₂) (v₁ + v₂)`.
* `TauCeti.Probability.semicircleReal_freeConvPow`:
  `(semicircleReal m v).freeConvPow n = semicircleReal (n * m) (n • v)`.

## References

* D. Voiculescu, *Addition of certain noncommuting random variables*, J. Funct. Anal. 66 (1986),
  323–346.
* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Cambridge University
  Press (2006), Lectures 2, 11, and 12.
-/

public section

noncomputable section

open MeasureTheory
open scoped ComplexOrder NNReal

namespace TauCeti.Probability

/-- **Formal R-series of a Wigner semicircle law.** For any centre `m : ℝ` and variance
`v : ℝ≥0` (including the degenerate Dirac case `v = 0`), the formal R-series of
`semicircleReal m v` is `m + v z`. -/
@[simp] theorem rSeries_semicircleReal (m : ℝ) (v : ℝ≥0) :
    (semicircleReal m v).rSeries = PowerSeries.C m + PowerSeries.C (v : ℝ) * PowerSeries.X := by
  obtain ⟨A, _, _, _, φ, a, -, ha, -, hlaw, -⟩ :=
    TauCeti.exists_isFreelyIndependentElements_law_eq (fun _ : Unit => semicircleReal m v)
      fun _ => isCompact_support_semicircleReal m v
  have hsc := (PositiveLinearMap.law_eq_semicircleReal_iff_freeCumulant φ (ha ()) m v).mp (hlaw ())
  apply PowerSeries.map_injective (Complex.ofRealHom : ℝ →+* ℂ) Complex.ofReal_injective
  rw [← hlaw (), φ.map_ofReal_rSeries_law (ha ())]
  ext n
  rw [TauCeti.coeff_rSeries, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X]
  rcases n with _ | n
  · simpa [Finset.univ_unique, TauCeti.freeCumulant_singleton] using hsc.2.1
  · have hκ := hsc.2.2 (n + 2) (by omega)
    rcases n with _ | k
    · simpa using hκ
    · simpa [PowerSeries.coeff_succ_C, PowerSeries.coeff_X] using hκ

/-- For `n ≥ 2`, the `n`-th free cumulant of `semicircleReal m v` is `v` when `n = 2` and `0`
otherwise (including `v = 0`). -/
theorem freeCumulant_semicircleReal (m : ℝ) (v : ℝ≥0) {n : ℕ} (hn : 2 ≤ n) :
    (semicircleReal m v).freeCumulant n = if n = 2 then (v : ℝ) else 0 := by
  rcases n with _ | _ | k
  · omega
  · omega
  · rw [← Measure.coeff_rSeries, rSeries_semicircleReal]
    rcases k with _ | k
    · simp
    · simp [PowerSeries.coeff_succ_C]

/-- The second free cumulant of `semicircleReal m v` is `v`. -/
@[simp] theorem freeCumulant_semicircleReal_two (m : ℝ) (v : ℝ≥0) :
    (semicircleReal m v).freeCumulant 2 = v := by
  simpa using freeCumulant_semicircleReal m v le_rfl

/-- All free cumulants of order `n ≥ 3` of `semicircleReal m v` vanish. -/
@[simp] theorem freeCumulant_semicircleReal_of_three_le (m : ℝ) (v : ℝ≥0) {n : ℕ}
    (hn : 3 ≤ n) : (semicircleReal m v).freeCumulant n = 0 := by
  rw [freeCumulant_semicircleReal m v (by omega)]
  simp [show n ≠ 2 by omega]

/-- **Free additive convolution of Wigner semicircle laws.** Both centres and variances add, for all
`m₁, m₂ : ℝ` and `v₁, v₂ : ℝ≥0` (including the degenerate zero-variance Dirac cases). -/
@[simp] theorem semicircleReal_freeConv_semicircleReal (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    (semicircleReal m₁ v₁).freeConv (semicircleReal m₂ v₂) =
      semicircleReal (m₁ + m₂) (v₁ + v₂) := by
  rw [eq_comm, Measure.eq_freeConv_iff_rSeries_eq (isCompact_support_semicircleReal _ _)
    (isCompact_support_semicircleReal _ _) (isCompact_support_semicircleReal _ _)]
  simp only [rSeries_semicircleReal, NNReal.coe_add, map_add]
  ring

/-- **Free convolution powers of Wigner semicircle laws.** -/
@[simp] theorem semicircleReal_freeConvPow (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    (semicircleReal m v).freeConvPow n = semicircleReal (n * m) (n • v) := by
  rw [eq_comm, Measure.eq_freeConvPow_iff_rSeries_eq (isCompact_support_semicircleReal _ _)
    (isCompact_support_semicircleReal _ _) n]
  simp only [rSeries_semicircleReal, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    map_mul, map_natCast]
  ring

end TauCeti.Probability
