/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Slope.Basic
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Frozen.Basic
public import TauCeti.MeasureTheory.Measure.Dirac

/-!
# The corners of the slope triangle

The three frozen tilings `M₁`, `M₂`, `M₃` by a single type of lozenge, the configurations
`fun e => decide (e.k = k)` of all edges of direction `k = 0, 1, 2`, have point masses with edge
density `1` in their own direction and `0` in the others
(`TauCeti.lozengeEdgeDensity_dirac_decide_k_eq`).

They are the only translation-invariant probability measures carried by plane tilings with an edge
density equal to one (`TauCeti.lozengeEdgeDensity_eq_one_iff`): density one puts every edge of
direction `k` in the tiling almost surely, by invariance, and `M_{k+1}` is the only plane tiling
containing them all (`TauCeti.IsTiling.eq_decide_k_eq_of_forall`). Hence the corners `(1, 0)`,
`(0, 1)` and `(0, 0)` of the slope triangle are the slopes of `δ_{M₁}`, `δ_{M₂}` and `δ_{M₃}` only
(`TauCeti.lozengeSlope_eq_one_zero_iff`, `TauCeti.lozengeSlope_eq_zero_one_iff`,
`TauCeti.lozengeSlope_eq_zero_zero_iff`).

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Exercises 13.3 and 13.9.
* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Exercise 13.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-! ### The frozen point masses -/

/-- The edge densities of the point mass at a frozen tiling: `1` in its direction, `0` in the
others. -/
@[simp] theorem lozengeEdgeDensity_dirac_decide_k_eq (k j : Fin 3) :
    lozengeEdgeDensity (Measure.dirac fun e : TriEdge => decide (e.k = k)) j =
      if j = k then 1 else 0 := by
  rw [lozengeEdgeDensity_def, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_setOf_apply_eq_true _)]
  by_cases h : j = k <;> simp [h]

/-! ### The corners -/

section Corner

variable {μ : Measure (TriEdge → Bool)} [IsProbabilityMeasure μ]
  [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ]

/-- **Density one forces a frozen tiling.** A translation-invariant probability measure carried by
plane tilings in which the edge `⟨0, k⟩` is present almost surely is the point mass at the tiling
of all edges of direction `k`. -/
theorem lozengeEdgeDensity_eq_one_iff (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true})
    (k : Fin 3) :
    lozengeEdgeDensity μ k = 1 ↔ μ = Measure.dirac fun e : TriEdge => decide (e.k = k) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hv : ∀ v : ℤ × ℤ, ∀ᵐ ω ∂μ, ω ⟨v, k⟩ = true := fun v => by
      have hd := measureReal_setOf_apply_eq_true_eq_lozengeEdgeDensity μ ⟨v, k⟩
      rw [h, measureReal_def, ENNReal.toReal_eq_one_iff] at hd
      rw [ae_iff_measure_eq (measurableSet_setOf_apply_eq_true _).nullMeasurableSet,
        measure_univ]
      exact hd
    have hae : ∀ᵐ ω ∂μ, ω = fun e : TriEdge => decide (e.k = k) := by
      filter_upwards [hμ, ae_all_iff.2 hv] with ω hω hk using hω.eq_decide_k_eq_of_forall hk
    refine Measure.eq_dirac_of_measure_singleton_eq_one ?_
    rw [← measure_univ (μ := μ)]
    exact (ae_iff_measure_eq (measurableSet_singleton _).nullMeasurableSet).1 hae
  · rintro rfl
    simp

/-- **The corner `(1, 0)`.** A translation-invariant probability measure carried by plane tilings
has slope `(1, 0)` if and only if it is the point mass at the tiling `M₁` by lozenges of type `1`.
-/
theorem lozengeSlope_eq_one_zero_iff (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) :
    lozengeSlope μ = (1, 0) ↔ μ = Measure.dirac fun e : TriEdge => decide (e.k = 0) := by
  refine ⟨fun h => (lozengeEdgeDensity_eq_one_iff hμ 0).1 (by simpa using congrArg Prod.fst h),
    ?_⟩
  rintro rfl
  simp [Prod.ext_iff]

/-- **The corner `(0, 1)`.** A translation-invariant probability measure carried by plane tilings
has slope `(0, 1)` if and only if it is the point mass at the tiling `M₂` by lozenges of type `2`.
-/
theorem lozengeSlope_eq_zero_one_iff (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) :
    lozengeSlope μ = (0, 1) ↔ μ = Measure.dirac fun e : TriEdge => decide (e.k = 1) := by
  refine ⟨fun h => (lozengeEdgeDensity_eq_one_iff hμ 1).1 (by simpa using congrArg Prod.snd h),
    ?_⟩
  rintro rfl
  simp [Prod.ext_iff]

/-- **The corner `(0, 0)`.** A translation-invariant probability measure carried by plane tilings
has slope `(0, 0)` if and only if it is the point mass at the tiling `M₃` by lozenges of type `3`:
the third density is `1 − s − t`. -/
theorem lozengeSlope_eq_zero_zero_iff (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) :
    lozengeSlope μ = (0, 0) ↔ μ = Measure.dirac fun e : TriEdge => decide (e.k = 2) := by
  refine ⟨fun h => (lozengeEdgeDensity_eq_one_iff hμ 2).1 ?_, ?_⟩
  · have hsum := sum_lozengeEdgeDensity hμ
    rw [Fin.sum_univ_three] at hsum
    have h0 : lozengeEdgeDensity μ 0 = 0 := by simpa using congrArg Prod.fst h
    have h1 : lozengeEdgeDensity μ 1 = 0 := by simpa using congrArg Prod.snd h
    linarith
  rintro rfl
  simp [Prod.ext_iff]

end Corner

end TauCeti
