/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Admissible.ClassC
public import TauCeti.NumberTheory.Padics.Measure.MahlerDuality

/-!
# Distributions of order zero are the bounded measures

Let `K` be a complete ultrametric nontrivially normed field with a contractive `ℤ_p`-algebra
structure. Every measure on `ℤ_p` with values in `K` (a continuous linear functional on
`C(ℤ_p, K)`, automatically bounded) restricts to a locally analytic distribution
`TauCeti.LocallyAnalyticDistribution.ofMeasure μ` of order `0`. This file proves the converse:

`D₀(ℤ_p, K) = {bounded measures}`.

A distribution has order `0` exactly when its moments `bₙ = μ(x ↦ (x choose n))` are bounded,
and a power series with bounded coefficients is the Amice transform of a measure, by Mahler
duality (`AbstractMeasure.mem_range_amiceTransform_iff`). Since the Amice transform of
distributions is injective and agrees with that of measures, an order-`0` distribution is the
restriction of a measure, which is unique because the locally analytic functions are dense.
Consequently the Amice transforms of the distributions of order `0` are exactly the power series
with bounded coefficients.

Colmez defines `D₀` as the continuous dual of the space `C⁰(ℤ_p, K)` of functions of class `C⁰`,
which is the space of continuous functions (`TauCeti.ClassC.zeroLinearIsometryEquiv`). Under this
identification the restriction of a functional on `C⁰` is the restriction of the corresponding
measure (`TauCeti.LocallyAnalyticDistribution.ofClassCDual_zero_eq_ofMeasure`). The description
of measures by their masses on residue classes and Riemann sums is in
`TauCeti.NumberTheory.Padics.Measure.RiemannSum`.

## Main definitions

* `TauCeti.LocallyAnalyticDistribution.measureEquiv`: the linear equivalence between the measures
  on `ℤ_p` and the distributions of order `0`.

## Main results

* `TauCeti.LocallyAnalyticDistribution.mem_admissible_zero_iff_bddAbove`: a distribution has order
  `0` exactly when its moments are bounded.
* `TauCeti.LocallyAnalyticDistribution.range_ofMeasure`: the distributions of order `0` are exactly
  the restrictions of measures.
* `TauCeti.LocallyAnalyticDistribution.mem_map_amiceTransform_admissible_zero_iff`: the Amice
  transforms of the distributions of order `0` are the power series with bounded coefficients.
* `TauCeti.LocallyAnalyticDistribution.ofClassCDual_zero_eq_ofMeasure`: a functional on `C⁰`
  restricts to the distribution of the corresponding measure.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §II.3.2.
-/

public noncomputable section

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

namespace LocallyAnalyticDistribution

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- **The moment criterion in order zero.** A distribution has order `0` exactly when its moments
`bₙ = μ(x ↦ (x choose n))`, the coefficients of its Amice transform, are bounded. -/
theorem mem_admissible_zero_iff_bddAbove {μ : LocallyAnalyticDistribution p K} :
    μ ∈ admissible p K 0 ↔ BddAbove (Set.range fun n ↦ ‖(amiceTransform μ).coeff n‖) := by
  simp [mem_admissible_iff_norm_coeff_amiceTransform_le le_rfl, bddAbove_def]

/-- A distribution of order `0` is the restriction of a measure: its Amice transform has bounded
coefficients, so it is the Amice transform of a measure. -/
theorem exists_ofMeasure_eq {μ : LocallyAnalyticDistribution p K}
    (hμ : μ ∈ admissible p K 0) : ∃ ν : AbstractMeasure ℤ_[p] K K, ofMeasure ν = μ := by
  obtain ⟨ν, hν⟩ := (AbstractMeasure.mem_range_amiceTransform_iff (p := p) (amiceTransform μ)).2
    (mem_admissible_zero_iff_bddAbove.1 hμ)
  exact ⟨ν, amiceTransform_injective (by rw [amiceTransform_ofMeasure, hν])⟩

variable (p K) in
/-- **`D₀` is the space of bounded measures.** The distributions of order `0` are exactly the
restrictions of the measures on `ℤ_p` to the locally analytic functions. -/
theorem range_ofMeasure :
    LinearMap.range (ofMeasure (p := p) (K := K)) = admissible p K 0 :=
  le_antisymm (LinearMap.range_le_iff_comap.2 <| eq_top_iff.2 fun ν _ ↦
      ofMeasure_mem_admissible_zero ν)
    fun _ hμ ↦ exists_ofMeasure_eq hμ

variable (p K) in
/-- **The distributions of order `0` are the measures.** Restriction to the locally analytic
functions is a linear equivalence from the measures on `ℤ_p` onto the distributions of order `0`.
-/
def measureEquiv : AbstractMeasure ℤ_[p] K K ≃ₗ[K] admissible p K 0 :=
  (LinearEquiv.ofInjective _ ofMeasure_injective).trans
    (LinearEquiv.ofEq _ _ (range_ofMeasure p K))

@[simp]
theorem coe_measureEquiv_apply (ν : AbstractMeasure ℤ_[p] K K) :
    (measureEquiv p K ν : LocallyAnalyticDistribution p K) = ofMeasure ν := by
  rw [measureEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]

/-- The measure attached to a distribution of order `0` restricts to that distribution. -/
@[simp]
theorem ofMeasure_measureEquiv_symm_apply (μ : admissible p K 0) :
    ofMeasure ((measureEquiv p K).symm μ) = μ := by
  rw [← coe_measureEquiv_apply, LinearEquiv.apply_symm_apply]

/-- **Amice transforms in order zero.** A power series is the Amice transform of a distribution of
order `0` exactly when its coefficients are bounded. -/
theorem mem_map_amiceTransform_admissible_zero_iff (F : PowerSeries K) :
    F ∈ (admissible p K 0).map (amiceTransform (p := p) (K := K)) ↔
      BddAbove (Set.range fun n ↦ ‖F.coeff n‖) := by
  rw [← range_ofMeasure, ← LinearMap.range_comp,
    ← AbstractMeasure.mem_range_amiceTransform_iff (p := p)]
  congr! 2
  ext ν
  simp

/-- **`C⁰′` is the space of measures.** Under the identification of `C⁰(ℤ_p, K)` with the
continuous functions, a continuous linear functional on `C⁰` restricts to the distribution of the
corresponding measure. -/
theorem ofClassCDual_zero_eq_ofMeasure (L : ClassC p K 0 →L[K] K) :
    ofClassCDual 0 L = ofMeasure (AbstractMeasure.toCLMEquiv.symm
      (L ∘L ((ClassC.zeroLinearIsometryEquiv (p := p) (E := K) K).symm.toContinuousLinearEquiv :
        C(ℤ_[p], K) →L[K] ClassC p K 0))) := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ ?_
  rw [coe_ofClassCDual_apply, coe_ofMeasure_apply, AbstractMeasure.coe_symm_toCLMEquiv,
    ContinuousLinearMap.comp_apply]
  congr 1
  exact ClassC.toContinuousMap_injective (by simp)

end LocallyAnalyticDistribution

end TauCeti
