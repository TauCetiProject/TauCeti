/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FreeProbability.Law.AdditiveConvolution
public import TauCeti.Probability.FreeProbability.Law.FreeProduct
public import TauCeti.Probability.FreeProbability.Law.Series

/-!
# Canonical realizations, R-series, and cumulants of free additive convolution

Building on `MeasureTheory.Measure.freeConv` in
`TauCeti.Probability.FreeProbability.Law.AdditiveConvolution`, this file establishes canonical C⋆-
and concrete von Neumann realizations (`TauCeti.FreeLawRealization`) for free additive convolution,
together with additivity and determinacy of the formal R-series, free cumulants, mean, and
variance.

## Main results

* `TauCeti.FreeLawRealization.law_add_generator`,
  `TauCeti.FreeLawRealization.law_add_vonNeumannGenerator`: canonical C⋆- and concrete von Neumann
  transport for free additive convolution.
* `MeasureTheory.Measure.rSeries_freeConv`,
  `MeasureTheory.Measure.freeCumulant_freeConv`,
  `MeasureTheory.Measure.eq_freeConv_iff_rSeries_eq`,
  `MeasureTheory.Measure.eq_freeConv_iff_forall_freeCumulant_eq`,
  `MeasureTheory.Measure.integral_id_freeConv`,
  `MeasureTheory.Measure.variance_id_freeConv`: additivity of the formal R-series, free
  cumulants, mean, and variance, and cumulant determinacy of `μ.freeConv ν`.

## References

* D. Voiculescu, *Addition of certain noncommuting random variables*, J. Funct. Anal. 66 (1986),
  323–346.
* D. V. Voiculescu, K. J. Dykema, A. Nica, *Free Random Variables*, CRM Monograph Ser. 1,
  Amer. Math. Soc. (1992), §3.2.
* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Cambridge University
  Press (2006), Lectures 12 and 16.
-/

public section

noncomputable section

open MeasureTheory PowerSeries ProbabilityTheory

/-! ### Canonical C⋆- and von Neumann realizations -/

namespace TauCeti.FreeLawRealization

variable {ι : Type*} (μ : ι → Measure ℝ)
  [∀ i, IsProbabilityMeasure (μ i)] [∀ i, CompactSpace (μ i).support]

/-- In `algebra μ`, the sum of distinct generators `i ≠ j` has law `(μ i).freeConv (μ j)`. -/
@[simp] theorem law_add_generator {i j : ι} (hij : i ≠ j) :
    (state μ).law (generator μ i + generator μ j) = (μ i).freeConv (μ j) := by
  simpa using (isFreelyIndependentElements_generator μ).law_add (state_one μ) hij
    (isSelfAdjoint_generator μ i) (isSelfAdjoint_generator μ j)

/-- In `vonNeumannAlgebra μ`, the sum of distinct generators `i ≠ j` has law
`(μ i).freeConv (μ j)`. -/
@[simp] theorem law_add_vonNeumannGenerator {i j : ι} (hij : i ≠ j) :
    (vonNeumannState μ).law (vonNeumannGenerator μ i + vonNeumannGenerator μ j) =
      (μ i).freeConv (μ j) := by
  simpa using (isFreelyIndependentElements_vonNeumannGenerator μ).law_add (vonNeumannState_one μ)
    hij (isSelfAdjoint_vonNeumannGenerator μ i) (isSelfAdjoint_vonNeumannGenerator μ j)

end TauCeti.FreeLawRealization

/-! ### Formal R-series, free cumulants, mean, and variance -/

namespace MeasureTheory.Measure

/-- **Additivity of the formal R-series under free additive convolution.** -/
theorem rSeries_freeConv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsCompact μ.support) (hν : IsCompact ν.support) :
    (μ.freeConv ν).rSeries = μ.rSeries + ν.rSeries := by
  let ρ : Fin 2 → Measure ℝ := ![μ, ν]
  have : ∀ i, IsProbabilityMeasure (ρ i) := Fin.forall_fin_two.2 ⟨‹_›, ‹_›⟩
  have : ∀ i, CompactSpace (ρ i).support :=
    Fin.forall_fin_two.2 ⟨isCompact_iff_compactSpace.mp hμ, isCompact_iff_compactSpace.mp hν⟩
  have hadd := TauCeti.FreeLawRealization.law_add_generator ρ (by decide : (0 : Fin 2) ≠ 1)
  dsimp [ρ] at hadd
  apply PowerSeries.map_injective (Complex.ofRealHom : ℝ →+* ℂ) Complex.ofReal_injective
  rw [map_add, ← hadd,
    (TauCeti.FreeLawRealization.state ρ).map_ofReal_rSeries_law
      ((TauCeti.FreeLawRealization.isSelfAdjoint_generator ρ 0).add
        (TauCeti.FreeLawRealization.isSelfAdjoint_generator ρ 1))]
  refine ((TauCeti.FreeLawRealization.isFreelyIndependentElements_generator ρ).rSeries_add
    (TauCeti.FreeLawRealization.state_one ρ) (by decide : (0 : Fin 2) ≠ 1)).trans ?_
  have h0 := (TauCeti.FreeLawRealization.state ρ).map_ofReal_rSeries_law
    (TauCeti.FreeLawRealization.isSelfAdjoint_generator ρ 0)
  have h1 := (TauCeti.FreeLawRealization.state ρ).map_ofReal_rSeries_law
    (TauCeti.FreeLawRealization.isSelfAdjoint_generator ρ 1)
  simp only [TauCeti.FreeLawRealization.law_generator, ρ, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  exact congrArg₂ (· + ·) h0.symm h1.symm

/-- **Additivity of free cumulants under free additive convolution.** -/
theorem freeCumulant_freeConv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    {n : ℕ} (hn : n ≠ 0) :
    (μ.freeConv ν).freeCumulant n = μ.freeCumulant n + ν.freeCumulant n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp_rw [freeCumulant_succ_eq_coeff_rSeries, rSeries_freeConv hμ hν, map_add]

/-- A compactly supported probability measure `ρ` equals `μ.freeConv ν` iff its formal R-series
equals the sum of those of `μ` and `ν`. -/
theorem eq_freeConv_iff_rSeries_eq {ρ μ ν : Measure ℝ} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hρ : IsCompact ρ.support) (hμ : IsCompact μ.support) (hν : IsCompact ν.support) :
    ρ = μ.freeConv ν ↔ ρ.rSeries = μ.rSeries + ν.rSeries := by
  have := isProbabilityMeasure_freeConv hμ hν
  rw [eq_iff_rSeries_eq hρ (isCompact_support_freeConv μ ν), rSeries_freeConv hμ hν]

/-- A compactly supported probability measure `ρ` equals `μ.freeConv ν` iff all positive-order free
cumulants of `ρ` equal the sums of those of `μ` and `ν`. -/
theorem eq_freeConv_iff_forall_freeCumulant_eq {ρ μ ν : Measure ℝ} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hρ : IsCompact ρ.support) (hμ : IsCompact μ.support) (hν : IsCompact ν.support) :
    ρ = μ.freeConv ν ↔ ∀ n : ℕ, n ≠ 0 →
      ρ.freeCumulant n = μ.freeCumulant n + ν.freeCumulant n := by
  have := isProbabilityMeasure_freeConv hμ hν
  rw [eq_iff_forall_freeCumulant_eq hρ (isCompact_support_freeConv μ ν)]
  exact forall₂_congr fun n hn => by rw [freeCumulant_freeConv hμ hν hn]

/-- The mean is additive under free additive convolution. -/
theorem integral_id_freeConv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) :
    ∫ x, x ∂(μ.freeConv ν) = (∫ x, x ∂μ) + ∫ x, x ∂ν := by
  simpa [coeff_zero_rSeries] using congrArg (PowerSeries.coeff 0) (rSeries_freeConv hμ hν)

/-- The variance is additive under free additive convolution. -/
theorem variance_id_freeConv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) :
    variance id (μ.freeConv ν) = variance id μ + variance id ν := by
  have := isProbabilityMeasure_freeConv hμ hν
  simpa [coeff_one_rSeries_eq_variance (isCompact_support_freeConv μ ν),
    coeff_one_rSeries_eq_variance hμ, coeff_one_rSeries_eq_variance hν] using
    congrArg (PowerSeries.coeff 1) (rSeries_freeConv hμ hν)

end MeasureTheory.Measure
