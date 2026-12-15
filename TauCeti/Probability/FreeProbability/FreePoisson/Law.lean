/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.FreePoisson.Basic
public import TauCeti.Probability.FreeProbability.FreePoisson.Basic
public import TauCeti.Probability.FreeProbability.Law.Cumulant
import TauCeti.Probability.Distributions.FreePoisson.Moments

/-!
# The free Poisson law in free probability

The free Poisson law `π_{r, c}` (`TauCeti.Probability.freePoisson`) of rate `r ≥ 0` and jump size
`c ∈ ℝ` is the compactly supported probability measure on `ℝ` whose free cumulants are
`κ_n = r * c ^ n` for every `n ≥ 1`. Its moments
`∫ x ^ n dπ_{r, c} = c ^ n * ∑_{π ∈ NC(n)} r ^ |π|` (`TauCeti.Probability.integral_pow_freePoisson`)
make it the law of a selfadjoint free Poisson element (`TauCeti.IsFreePoisson`) of a
C⋆-probability space, and a compactly supported probability measure is `π_{r, c}` exactly when it
has these free cumulants.

Since free cumulants linearize free additive convolution, the free Poisson laws with a common jump
form a convolution semigroup in the rate: `π_{r, c} ⊞ π_{r', c} = π_{r + r', c}`.

## Main results

* `MeasureTheory.Measure.freeCumulant_freePoisson`: the free cumulants `κ_n(π_{r, c}) = r c ^ n`.
* `MeasureTheory.Measure.eq_freePoisson_iff_freeCumulant`: a compactly supported probability
  measure is `π_{r, c}` if and only if its free cumulants are `r c ^ n`.
* `PositiveLinearMap.law_eq_freePoisson_iff`: a selfadjoint element has the law `π_{r, c}` if and
  only if it is a free Poisson element of rate `r` and jump size `c`.
* `MeasureTheory.Measure.freePoisson_freeConv_freePoisson` and
  `MeasureTheory.Measure.freeConvPow_freePoisson`: free convolutions of free Poisson laws.
* `TauCeti.Probability.integral_id_freePoisson`: the mean of `π_{r, c}` is `r c`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 12, for free
  Poisson laws, their free cumulants and their free convolutions.
-/

public section

noncomputable section

open Finset MeasureTheory NNReal TauCeti TauCeti.Probability
open scoped ComplexOrder ENNReal

namespace PositiveLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ)
  {a : A}

/-- **The law of a free Poisson element.** A selfadjoint element `a` of a C⋆-algebra has the free
Poisson law of rate `r` and jump size `c` with respect to `φ` if and only if it is free Poisson of
rate `r` and jump size `c` for `φ`. -/
theorem law_eq_freePoisson_iff (ha : IsSelfAdjoint a) (r : ℝ≥0) (c : ℝ) :
    law φ a = TauCeti.Probability.freePoisson r c ↔
      IsFreePoisson φ.toLinearMap a ((r : ℝ) : ℂ) (c : ℂ) := by
  rw [eq_comm, eq_law_iff_forall_integral_pow ha isCompact_uIcc
    (TauCeti.Probability.freePoisson_compl_uIcc r c), isFreePoisson_iff_apply_pow]
  refine forall_congr' fun n ↦ ?_
  rw [TauCeti.Probability.integral_pow_freePoisson, coe_toLinearMap, eq_comm]
  simp

end PositiveLinearMap

namespace MeasureTheory.Measure

/-- **The free cumulants of the free Poisson law.** For `n ≥ 1`, the `n`-th free cumulant of the
free Poisson law of rate `r` and jump size `c` is `r * c ^ n`. -/
@[simp]
theorem freeCumulant_freePoisson (r : ℝ≥0) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (freePoisson r c).freeCumulant n = r * c ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [← coeff_freeCumulantSeries_eq_freeCumulant, coeff_freeCumulantSeries,
    freeCumulant_const_eq_of_forall_apply_pow _ (fun k ↦ (r : ℝ) * c ^ k) univ_nonempty,
    card_univ, Fintype.card_fin]
  intro t _ _
  simpa using integral_pow_card_freePoisson_eq_sum_prod r c t

/-- **Free cumulants determine the free Poisson law.** A compactly supported probability measure
is the free Poisson law of rate `r` and jump size `c` if and only if its free cumulants are
`κ_n = r * c ^ n` for every `n ≥ 1`. -/
theorem eq_freePoisson_iff_freeCumulant {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (r : ℝ≥0) (c : ℝ) :
    μ = freePoisson r c ↔ ∀ n, n ≠ 0 → μ.freeCumulant n = r * c ^ n := by
  refine ⟨fun h n hn ↦ h ▸ freeCumulant_freePoisson r c hn, fun h ↦ ?_⟩
  refine ext_of_forall_freeCumulant_eq hμ (isCompact_support_freePoisson r c) fun n hn ↦ ?_
  rw [h n hn, freeCumulant_freePoisson r c hn]

/-- **Free Poisson laws form a semigroup under free convolution.** For a common jump size `c`,
`π_{r, c} ⊞ π_{r', c} = π_{r + r', c}`. -/
@[simp]
theorem freePoisson_freeConv_freePoisson (r r' : ℝ≥0) (c : ℝ) :
    (freePoisson r c).freeConv (freePoisson r' c) = freePoisson (r + r') c := by
  have hr := isCompact_support_freePoisson r c
  have hr' := isCompact_support_freePoisson r' c
  have := isProbabilityMeasure_freeConv hr hr'
  refine (eq_freePoisson_iff_freeCumulant (isCompact_support_freeConv _ _) _ _).2 fun n hn ↦ ?_
  rw [freeCumulant_freeConv hr hr' hn, freeCumulant_freePoisson _ _ hn,
    freeCumulant_freePoisson _ _ hn]
  push_cast
  ring

/-- The free convolution powers of a free Poisson law are free Poisson laws:
`π_{r, c}^{⊞N} = π_{N r, c}`. -/
@[simp]
theorem freeConvPow_freePoisson (r : ℝ≥0) (c : ℝ) (N : ℕ) :
    (freePoisson r c).freeConvPow N = freePoisson (N * r) c := by
  have hr := isCompact_support_freePoisson r c
  have := isProbabilityMeasure_freeConvPow hr N
  refine (eq_freePoisson_iff_freeCumulant (isCompact_support_freeConvPow _ _) _ _).2
    fun n hn ↦ ?_
  rw [freeCumulant_freeConvPow hr hn, freeCumulant_freePoisson _ _ hn]
  push_cast
  ring

end MeasureTheory.Measure

namespace TauCeti.Probability

/-- The mean of the free Poisson law of rate `r` and jump size `c` is `r * c`. -/
theorem integral_id_freePoisson (r : ℝ≥0) (c : ℝ) : ∫ x, x ∂freePoisson r c = r * c := by
  rw [← Measure.freeCumulant_one, Measure.freeCumulant_freePoisson r c one_ne_zero, pow_one]

end TauCeti.Probability
