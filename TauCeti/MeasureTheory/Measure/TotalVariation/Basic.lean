/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Measure.Smul
import TauCeti.Order.ConditionallyCompletePartialOrder.Indexed

/-!
# Total variation distance as a supremum over events

Mathlib's total variation distance `MeasureTheory.etvDist μ ν` between finite measures is the
variation of the signed measure `μ - ν` on the whole space. With this normalization the distance
between two probability measures lies in `[0, 2]`: it is the signed-measure norm `‖μ - ν‖`, twice
the distance `sup_A |μ A - ν A|` that some authors use instead.

This file expresses `etvDist` through measurable events. For finite measures it is the sum of the
largest excess `μ A - ν A` and the largest excess `ν A - μ A`, so eventwise bounds

```text
μ A ≤ ν A + c,    ν A ≤ μ A + d    (A measurable)
```

give `etvDist μ ν ≤ c + d`. For finite measures of the same total mass the two excesses agree,
so `etvDist μ ν ≤ 2 * c` exactly when every measurable event satisfies `μ A ≤ ν A + c`. These
statements pin down the factor of two relating the two conventions, and turn eventwise
estimates into total-variation estimates.

## Main declarations

* `MeasureTheory.abs_measureReal_sub_le_tvDist`: the real masses of a measurable event
  differ by at most `tvDist μ ν`;
* `MeasureTheory.abs_measureReal_sub_le_tvDist_div_two`: for measures of the same finite total
  mass, the masses of every set differ by at most half the total variation distance;
* `MeasureTheory.abs_measureReal_sub_add_abs_measureReal_compl_sub_le_tvDist`: for finite measures,
  the mass differences of a measurable event and of its complement add up, in absolute value, to at
  most `tvDist μ ν`;
* `MeasureTheory.sum_abs_measureReal_sub_le_tvDist`: the sum of the absolute differences
  over a finite measurable partition is at most `tvDist μ ν`;
* `MeasureTheory.tvDist_div_two_le_one`: the normalized distance between probability measures
  is at most one;
* `MeasureTheory.etvDist_add_right`, `MeasureTheory.etvDist_smul`: the distance is unchanged by
  adding a common finite measure and scales with a common finite factor; `tvDist_add_right` and
  `tvDist_smul` are their real-valued forms, the latter for every factor;
* `MeasureTheory.etvDist_eq_totalVariation_toSignedMeasure_sub_univ`: `etvDist μ ν` is the
  Hahn–Jordan total variation of the signed measure `μ - ν` on the whole space;
* `MeasureTheory.etvDist_eq_posPart_univ_add_negPart_univ`: `etvDist μ ν` is the total mass of
  the positive part of the Jordan decomposition of `μ - ν` plus that of its negative part;
* `MeasureTheory.iSup_measure_sub_eq_iSup_measurableSet`,
  `MeasureTheory.measure_le_add_of_iSup_sub_le`: the supremum of `μ A - ν A` over all sets agrees
  with the supremum over measurable events, so a measurable-event excess bound controls `μ A` on
  every set;
* `MeasureTheory.etvDist_eq_iSup_sub_add_iSup_sub`: `etvDist μ ν` is the largest excess of `μ`
  over `ν` on an event plus the largest excess of `ν` over `μ`;
* `Set.measure_le_add_etvDist`: the mass of any set under `μ` is at most its mass under `ν`
  plus `etvDist μ ν`;
* `MeasureTheory.iSup_measure_sub_eq_measure_univ_sub_inf`: for a finite measure `μ` and any
  measure `ν`, the largest excess of `μ` over `ν` is the mass of `μ` not shared with `ν`, the shared
  part being `μ ⊓ ν`;
* `MeasureTheory.etvDist_add_two_mul_measure_univ_inf`: for any two measures, `etvDist μ ν` plus
  twice the shared mass is the sum of the masses;
  `MeasureTheory.tvDist_eq_measureReal_univ_add_sub_two_mul_measureReal_inf` is its real-valued form
  for finite measures, with twice the shared mass subtracted;
* `MeasureTheory.etvDist_add_measure_univ_eq_two_mul_iSup_sub_add`: for any two measures,
  `etvDist μ ν` plus the mass of `μ` is twice the supremum of the excesses of `μ` over `ν` plus the
  mass of `ν`; `MeasureTheory.tvDist_eq_two_mul_iSup_measureReal_sub_add` is its real-valued form
  for finite measures, with the difference of the masses as a correction;
* `MeasureTheory.iSup_measure_sub_comm`, `MeasureTheory.etvDist_eq_two_mul_iSup_sub`: for finite
  measures of equal total mass, the two one-sided excesses agree and `etvDist μ ν` is twice either
  of them; `MeasureTheory.tvDist_eq_two_mul_iSup_measureReal_sub` and
  `MeasureTheory.tvDist_eq_two_mul_iSup_abs_measureReal_sub` are the real-valued forms, expressing
  `tvDist μ ν` as twice the supremum of `μ.real A - ν.real A` or `|μ.real A - ν.real A|` over
  measurable events;
* `MeasureTheory.IsHahnDecomposition.measureReal_sub_eq_tvDist_div_two`,
  `MeasureTheory.IsHahnDecomposition.measureReal_compl_sub_eq_tvDist_div_two` and
  `MeasureTheory.IsHahnDecomposition.abs_measureReal_sub_eq_tvDist_div_two`: for measures of the
  same finite total mass, a Hahn decomposition set and its complement attain `tvDist μ ν / 2`;
* `MeasureTheory.etvDist_eq_two_mul_measure_univ_sub_inf`: for a finite measure and a measure of
  the same total mass, `etvDist μ ν` is twice the mass of `μ` not shared with `ν`, the shared part
  being the infimum `μ ⊓ ν`; `MeasureTheory.tvDist_eq_two_mul_measureReal_univ_sub_inf` is its
  real-valued form;
* `MeasureTheory.etvDist_le_of_le_of_le`: if a finite measure `ρ` lies below both `μ` and `ν`, then
  `etvDist μ ν` is at most the mass `μ` has beyond `ρ` plus the mass `ν` has beyond `ρ`;
  `MeasureTheory.tvDist_le_of_le_of_le` is its real-valued form for finite `μ` and `ν`;
* `MeasureTheory.tvDist_div_two_le_of_smul_le`: if the probability measure `μ` dominates
  `(1 - s) • ν` for the probability measure `ν`, then half their distance is at most `s`;
* `MeasureTheory.tvDist_le_tanh_mul_of_smul_le_of_le_smul`: if `exp (-t) • ν ≤ μ ≤ exp t • ν`, then
  the distance is at most `tanh (t / 2)` times the sum of the masses;
* `MeasureTheory.etvDist_le_of_forall_le_add`: eventwise bounds in both directions bound the
  total variation distance;
* `MeasureTheory.etvDist_le_two_mul_iff`: for finite measures of equal total mass,
  `etvDist μ ν ≤ 2 * c` if and only if every measurable event satisfies `μ A ≤ ν A + c`;
  `MeasureTheory.tvDist_le_two_mul_iff` is its real-valued form;
* `MeasureTheory.tvDist_dirac_left`: the distance from a point mass to a probability measure
  is twice its mass outside the point.

## Provenance

The formula for measures of different masses, `etvDist_add_measure_univ_eq_two_mul_iSup_sub_add`,
is a form without subtraction of `etvDist_eq_two_mul_iSup_sub_add` in
Statlib (https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/Divergence/TotalVariation/Event.lean` by Rémy Degenne. The proof here is different.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- The total variation distance between probability measures, normalized by two, is at most one. -/
theorem tvDist_div_two_le_one [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν / 2 ≤ 1 := by
  apply (div_le_iff₀ (by norm_num)).mpr
  simpa [one_add_one_eq_two] using (tvDist_le_add (μ := μ) (ν := ν))

/-- Adding a common finite measure to both arguments does not change the total variation
distance. -/
@[simp] theorem etvDist_add_right (μ ν ρ : Measure α) [IsFiniteMeasure ρ] :
    etvDist (μ + ρ) (ν + ρ) = etvDist μ ν := by
  by_cases h : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := h
    simp_rw [etvDist_eq_iSup_finPartition_eNorm]
    congrm ⨆ P, ∑ p ∈ _, ?_
    rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _), add_sub_add_right_eq_sub]
  · rw [etvDist_of_not_isFiniteMeasure h, etvDist_of_not_isFiniteMeasure]
    rintro ⟨_, _⟩
    exact h ⟨isFiniteMeasure_of_le (μ + ρ) (Measure.le_add_right le_rfl),
      isFiniteMeasure_of_le (ν + ρ) (Measure.le_add_right le_rfl)⟩

/-- Adding a common finite measure to both arguments does not change the real total variation
distance. -/
@[simp] theorem tvDist_add_right (μ ν ρ : Measure α) [IsFiniteMeasure ρ] :
    tvDist (μ + ρ) (ν + ρ) = tvDist μ ν := by
  rw [tvDist, tvDist, etvDist_add_right]

/-- Scaling both arguments by a finite constant `a` scales the total variation distance by `a`. -/
theorem etvDist_smul {a : ℝ≥0∞} (ha : a ≠ ∞) (μ ν : Measure α) :
    etvDist (a • μ) (a • ν) = a * etvDist μ ν := by
  rcases eq_or_ne a 0 with rfl | ha₀
  · simp
  by_cases h : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := h
    have := μ.smul_finite ha
    have := ν.smul_finite ha
    simp_rw [etvDist_eq_iSup_finPartition_eNorm, ENNReal.mul_iSup, Finset.mul_sum,
      measureReal_ennreal_smul_apply, ← mul_sub, eNorm_mul,
      Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha]
  · rw [etvDist_of_not_isFiniteMeasure h, ENNReal.mul_top ha₀, etvDist_of_not_isFiniteMeasure]
    -- `μ = a⁻¹ • (a • μ)`, so `μ` is finite when `a • μ` is.
    have hfin (μ : Measure α) [IsFiniteMeasure (a • μ)] : IsFiniteMeasure μ := by
      have := (a • μ).smul_finite (ENNReal.inv_ne_top.2 ha₀)
      rwa [smul_smul, ENNReal.inv_mul_cancel ha₀ ha, one_smul] at this
    rintro ⟨_, _⟩
    exact h ⟨hfin μ, hfin ν⟩

/-- Scaling both arguments by a constant `a` scales the real total variation distance by
`a.toReal`. For `a = ∞` both sides vanish: a nonzero measure scaled by `∞` is infinite. -/
theorem tvDist_smul (a : ℝ≥0∞) (μ ν : Measure α) :
    tvDist (a • μ) (a • ν) = a.toReal * tvDist μ ν := by
  rcases eq_or_ne a ∞ with rfl | ha
  · rw [ENNReal.toReal_top, zero_mul]
    have hinf (μ : Measure α) (hμ : μ ≠ 0) : ¬ IsFiniteMeasure (∞ • μ) := fun _ ↦
      measure_ne_top (∞ • μ) Set.univ (by simp [Measure.measure_univ_ne_zero.2 hμ])
    rcases eq_or_ne μ 0 with rfl | hμ
    · rcases eq_or_ne ν 0 with rfl | hν
      · simp
      · exact tvDist_of_not_isFiniteMeasure_right (hinf ν hν)
    · exact tvDist_of_not_isFiniteMeasure_left (hinf μ hμ)
  · rw [tvDist, tvDist, etvDist_smul ha, ENNReal.toReal_mul]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- For arbitrary measures, the supremum of `μ A - ν A` over all sets equals its supremum over
measurable events. -/
theorem iSup_measure_sub_eq_iSup_measurableSet (μ ν : Measure α) :
    (⨆ A : Set α, μ A - ν A) = ⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A := by
  refine le_antisymm (iSup_le fun A => ?_) (iSup₂_le fun A _ => le_iSup (fun B => μ B - ν B) A)
  calc
    μ A - ν A ≤ μ (toMeasurable ν A) - ν (toMeasurable ν A) := by
      rw [measure_toMeasurable]
      exact tsub_le_tsub_right (measure_mono (subset_toMeasurable ν A)) _
    _ ≤ ⨆ (B : Set α) (_ : MeasurableSet B), μ B - ν B :=
      le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) => μ B - ν B)
        (toMeasurable ν A) (measurableSet_toMeasurable ν A)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- Bounding the supremum of the excesses `μ B - ν B` over measurable events `B` by `c` implies
`μ A ≤ ν A + c` for every set `A`, measurable or not. -/
theorem measure_le_add_of_iSup_sub_le {c : ℝ≥0∞}
    (h : (⨆ (B : Set α) (_ : MeasurableSet B), μ B - ν B) ≤ c) (A : Set α) :
    μ A ≤ ν A + c := by
  rw [← iSup_measure_sub_eq_iSup_measurableSet, iSup_le_iff] at h
  exact tsub_le_iff_left.1 (h A)

/-- For finite measures, total variation bounds the difference of the masses of each measurable
event. -/
theorem abs_measureReal_sub_le_tvDist {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ tvDist μ ν := by
  have h := (VectorMeasure.eNorm_measure_le_variation
    (μ.toSignedMeasure - ν.toSignedMeasure) s).trans (measure_mono (subset_univ s))
  rw [← VectorMeasure.etvDist, ← etvDist_eq_etvDist_toSignedMeasure] at h
  have hr := ENNReal.toReal_mono (etvDist_ne_top μ ν) h
  simpa only [_root_.sub_apply, Measure.toSignedMeasure_apply_measurable hs,
    toReal_eNorm, Real.norm_eq_abs, tvDist] using hr

/-- **Total variation and an event.** For finite measures, the mass differences of a measurable
event and of its complement add up, in absolute value, to at most the total variation distance. The
left side is the total variation distance between the laws of the indicator of the event under `μ`
and `ν`. For measures of the same total mass the two terms are equal; see
`abs_measureReal_sub_le_tvDist_div_two`. -/
theorem abs_measureReal_sub_add_abs_measureReal_compl_sub_le_tvDist {s : Set α}
    (hs : MeasurableSet s) :
    |μ.real s - ν.real s| + |μ.real sᶜ - ν.real sᶜ| ≤ tvDist μ ν := by
  rw [← tvDist_restrict_add_compl hs]
  simpa using add_le_add
    (abs_measureReal_sub_le_tvDist (μ := μ.restrict s) (ν := ν.restrict s) .univ)
    (abs_measureReal_sub_le_tvDist (μ := μ.restrict sᶜ) (ν := ν.restrict sᶜ) .univ)

/-- For finite measures, total variation bounds the sum of the absolute mass differences over a
finite measurable partition of the whole space. -/
theorem sum_abs_measureReal_sub_le_tvDist
    (P : Finpartition (⟨univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := α)))) :
    ∑ p ∈ P.parts, |μ.real p - ν.real p| ≤ tvDist μ ν := by
  rw [← ENNReal.ofReal_le_ofReal_iff tvDist_nonneg, ofReal_tvDist,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _), etvDist_eq_iSup_finPartition_eNorm]
  simp only [← Real.eNorm_eq_ofReal_abs]
  exact le_iSup_of_le P le_rfl

/-- The total variation distance between finite measures is the Hahn–Jordan total variation of
the signed measure `μ - ν` on the whole space, its signed-measure norm. -/
theorem etvDist_eq_totalVariation_toSignedMeasure_sub_univ :
    etvDist μ ν = (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation univ := by
  rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist,
    SignedMeasure.totalVariation_eq_variation]

/-- The total variation distance between finite measures is the total mass of the positive part
of the Jordan decomposition of `μ - ν` plus the total mass of its negative part. -/
theorem etvDist_eq_posPart_univ_add_negPart_univ :
    etvDist μ ν = (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart univ +
      (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart univ := by
  rw [etvDist_eq_totalVariation_toSignedMeasure_sub_univ, SignedMeasure.totalVariation,
    _root_.add_apply]

/-- The total variation distance between finite measures is the largest excess `μ A - ν A` over
measurable events plus the largest excess `ν A - μ A`. -/
theorem etvDist_eq_iSup_sub_add_iSup_sub :
    etvDist μ ν = (⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A) +
      ⨆ (A : Set α) (_ : MeasurableSet A), ν A - μ A := by
  rw [etvDist_eq_totalVariation_toSignedMeasure_sub_univ,
    Measure.totalVariation_toSignedMeasure_sub_univ_eq_iSup_add_iSup]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- The mass of any set, measurable or not, under one measure exceeds its mass under another by at
most their total variation distance, which is `∞` if one of the measures is infinite. For finite
measures of equal total mass, half the distance suffices: see `etvDist_le_two_mul_iff`. -/
theorem _root_.Set.measure_le_add_etvDist (A : Set α) : μ A ≤ ν A + etvDist μ ν := by
  by_cases h : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := h
    refine measure_le_add_of_iSup_sub_le ?_ A
    rw [etvDist_eq_iSup_sub_add_iSup_sub]
    exact le_self_add
  · simp [etvDist_of_not_isFiniteMeasure h]

omit [IsFiniteMeasure ν] in
/-- **Excess and overlap.** For a finite measure `μ` and any measure `ν`, the largest excess
`μ A - ν A` over measurable events is the mass of `μ` that is not shared with `ν`, the shared part
being the infimum `μ ⊓ ν`. Finiteness of `μ` is needed: if some measurable event contains `x` but
not `y`, then for `μ = δ_x + ∞ • δ_y` and `ν = ∞ • δ_y` the excess is `1` and the right side is
`∞ - ∞ = 0`. -/
theorem iSup_measure_sub_eq_measure_univ_sub_inf :
    (⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A) = μ univ - (μ ⊓ ν) univ := by
  rw [Measure.inf_apply .univ]
  refine le_antisymm (iSup₂_le fun A hA => ?_) (tsub_le_iff_tsub_le.1 (le_sInf ?_))
  · -- Splitting `univ` into `Aᶜ`, measured by `μ`, and `A`, measured by `ν`.
    calc μ A - ν A = μ univ - (μ Aᶜ + ν A) := by
          rw [← tsub_tsub, ← measure_compl hA.compl (measure_ne_top μ _), compl_compl]
      _ ≤ μ univ - sInf {m | ∃ t, m = μ (t ∩ univ) + ν (tᶜ ∩ univ)} :=
          tsub_le_tsub_left (sInf_le (by exact ⟨Aᶜ, by simp⟩)) _
  · rintro _ ⟨t, rfl⟩
    refine tsub_le_iff_tsub_le.1 ?_
    rw [inter_univ, inter_univ, ← iSup_measure_sub_eq_iSup_measurableSet, ← tsub_tsub]
    exact le_iSup_of_le tᶜ
      (tsub_le_tsub_right (tsub_le_iff_left.2 (measure_univ_le_add_compl t)) _)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- **Total variation and overlap.** For any two measures, the total variation distance plus twice
the shared mass `(μ ⊓ ν) univ` is the sum of the total masses. No equality of the masses is needed,
and if one of the measures is infinite, both sides are `∞`. -/
theorem etvDist_add_two_mul_measure_univ_inf (μ ν : Measure α) :
    etvDist μ ν + 2 * (μ ⊓ ν) univ = μ univ + ν univ := by
  by_cases h : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := h
    have hμ := iSup_measure_sub_eq_measure_univ_sub_inf (μ := μ) (ν := ν)
    have hν := iSup_measure_sub_eq_measure_univ_sub_inf (μ := ν) (ν := μ)
    rw [inf_comm] at hν
    rw [etvDist_eq_iSup_sub_add_iSup_sub, hμ, hν, two_mul, add_add_add_comm,
      tsub_add_cancel_of_le ((inf_le_left : μ ⊓ ν ≤ μ) univ),
      tsub_add_cancel_of_le ((inf_le_right : μ ⊓ ν ≤ ν) univ)]
  · rw [etvDist_of_not_isFiniteMeasure h, top_add]
    simp only [not_and_or, not_isFiniteMeasure_iff] at h
    rcases h with h | h <;> simp [h]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- For any two measures, the total variation distance plus the total mass of `μ` is twice the
supremum of the excesses `μ A - ν A` over measurable events plus the total mass of `ν`. If one of
the measures is infinite, both sides are `∞`. For equal finite masses see
`etvDist_eq_two_mul_iSup_sub`. -/
theorem etvDist_add_measure_univ_eq_two_mul_iSup_sub_add (μ ν : Measure α) :
    etvDist μ ν + μ univ =
      2 * (⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A) + ν univ := by
  by_cases hν : IsFiniteMeasure ν
  swap
  · rw [etvDist_of_not_isFiniteMeasure_right hν, not_isFiniteMeasure_iff.1 hν, top_add, add_top]
  by_cases hμ : IsFiniteMeasure μ
  swap
  · have htop : (⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A) = ∞ := by
      refine eq_top_iff.2 (le_iSup₂_of_le univ .univ ?_)
      rw [not_isFiniteMeasure_iff.1 hμ, ENNReal.top_sub (measure_ne_top ν univ)]
    rw [etvDist_of_not_isFiniteMeasure_left hμ, htop, top_add, ENNReal.mul_top two_ne_zero,
      top_add]
  have hinf : (μ ⊓ ν) univ ≤ μ univ := (inf_le_left : μ ⊓ ν ≤ μ) univ
  -- Add twice the shared mass to both sides.
  rw [← ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ne_top_of_le_ne_top (measure_ne_top μ univ) hinf) : 2 * (μ ⊓ ν) univ ≠ ∞), add_right_comm,
    etvDist_add_two_mul_measure_univ_inf, iSup_measure_sub_eq_measure_univ_sub_inf,
    add_right_comm (2 * _), ← mul_add, tsub_add_cancel_of_le hinf]
  ring

/-- The real-valued form of `etvDist_add_two_mul_measure_univ_inf`: the total variation distance
between finite measures is the sum of the total masses minus twice the shared mass. -/
theorem tvDist_eq_measureReal_univ_add_sub_two_mul_measureReal_inf :
    tvDist μ ν = μ.real univ + ν.real univ - 2 * (μ ⊓ ν).real univ := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have h := congrArg ENNReal.toReal (etvDist_add_two_mul_measure_univ_inf μ ν)
  rw [ENNReal.toReal_add (etvDist_ne_top μ ν) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofNat, ENNReal.toReal_add (by finiteness) (by finiteness)] at h
  exact eq_sub_of_add_eq h

omit [IsFiniteMeasure ν] in
/-- For a finite measure and a measure of the same total mass, the largest excess of `μ` over `ν`
equals the largest excess of `ν` over `μ`. -/
theorem iSup_measure_sub_comm (h : μ univ = ν univ) :
    (⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A) =
      ⨆ (A : Set α) (_ : MeasurableSet A), ν A - μ A := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  rw [iSup_measure_sub_eq_measure_univ_sub_inf, iSup_measure_sub_eq_measure_univ_sub_inf, h,
    inf_comm]

omit [IsFiniteMeasure ν] in
/-- For a finite measure and a measure of the same total mass (e.g. two probability measures), the
total variation distance is twice the largest excess `μ A - ν A` over measurable events. -/
theorem etvDist_eq_two_mul_iSup_sub (h : μ univ = ν univ) :
    etvDist μ ν = 2 * ⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A := by
  rw [← ENNReal.add_left_inj (measure_ne_top μ univ),
    etvDist_add_measure_univ_eq_two_mul_iSup_sub_add, h]

omit [IsFiniteMeasure ν] in
/-- For a finite measure `μ` and a measure `ν` of the same total mass (e.g. two probability
measures), the total variation distance is twice the mass of `μ` that is not shared with `ν`, the
shared part being the infimum `μ ⊓ ν`. -/
theorem etvDist_eq_two_mul_measure_univ_sub_inf (h : μ univ = ν univ) :
    etvDist μ ν = 2 * (μ univ - (μ ⊓ ν) univ) := by
  rw [etvDist_eq_two_mul_iSup_sub h, iSup_measure_sub_eq_measure_univ_sub_inf]

omit [IsFiniteMeasure ν] in
/-- The real-valued form of `etvDist_eq_two_mul_measure_univ_sub_inf`: for a finite measure `μ`
and a measure `ν` of the same total mass, `tvDist μ ν` is twice the real mass of `μ` not shared
with `ν`. -/
theorem tvDist_eq_two_mul_measureReal_univ_sub_inf (h : μ univ = ν univ) :
    tvDist μ ν = 2 * (μ.real univ - (μ ⊓ ν).real univ) := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  rw [tvDist_eq_measureReal_univ_add_sub_two_mul_measureReal_inf, measureReal_def ν, ← h,
    ← measureReal_def]
  ring

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- **Total variation from a common lower bound.** If a finite measure `ρ` lies below both `μ` and
`ν`, then `etvDist μ ν` is at most the mass that `μ` has beyond `ρ` plus the mass that `ν` has
beyond `ρ`. The measures `μ` and `ν` need not be finite, nor have the same total mass. -/
theorem etvDist_le_of_le_of_le {ρ : Measure α} [IsFiniteMeasure ρ] (hμ : ρ ≤ μ) (hν : ρ ≤ ν) :
    etvDist μ ν ≤ (μ univ - ρ univ) + (ν univ - ρ univ) := by
  calc etvDist μ ν ≤ etvDist μ ρ + etvDist ρ ν := etvDist_triangle μ ρ ν
    _ = (μ univ - ρ univ) + (ν univ - ρ univ) := by
      rw [etvDist_of_ge hμ, etvDist_of_le hν]

/-- **Total variation from a common lower bound**, real-valued form: if `ρ` lies below both of the
finite measures `μ` and `ν`, then `tvDist μ ν` is at most the real mass that `μ` has beyond `ρ`
plus the real mass that `ν` has beyond `ρ`. For probability measures and `ρ` of mass `1 - s` this
is the bound `2 * s`. -/
theorem tvDist_le_of_le_of_le {ρ : Measure α} (hμ : ρ ≤ μ) (hν : ρ ≤ ν) :
    tvDist μ ν ≤ (μ.real univ - ρ.real univ) + (ν.real univ - ρ.real univ) := by
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le μ hμ
  calc tvDist μ ν ≤ tvDist μ ρ + tvDist ρ ν := tvDist_triangle μ ρ ν
    _ = (μ.real univ - ρ.real univ) + (ν.real univ - ρ.real univ) := by
      rw [tvDist_of_ge hμ, tvDist_of_le hν]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- **Total variation from a minorization.** If the probability measure `μ` dominates
`(1 - s) • ν` for the probability measure `ν`, then half the total variation distance between `μ`
and `ν` is at most `s`: the common lower bound `(1 - s) • ν` has mass at least `1 - s`. The
hypothesis forces `0 ≤ s`. -/
theorem tvDist_div_two_le_of_smul_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℝ}
    (h : ENNReal.ofReal (1 - s) • ν ≤ μ) : tvDist μ ν / 2 ≤ s := by
  set c := ENNReal.ofReal (1 - s)
  -- Evaluating at `univ` gives `c ≤ 1`, so `c • ν` also lies below `ν`.
  have hc : c ≤ 1 := by simpa using h univ
  have hν : c • ν ≤ ν := Measure.le_iff'.2 fun A ↦ mul_le_of_le_one_left' hc
  -- The common lower bound `c • ν` bounds the distance by `2 * (1 - c.toReal)`.
  have hbound := tvDist_le_of_le_of_le (ρ := c • ν) h hν
  simp only [measureReal_ennreal_smul_apply, probReal_univ, mul_one] at hbound
  have hc' : 1 - s ≤ c.toReal := by
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  linarith

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- **Comparable measures are close in total variation.** If `exp (-t) • ν ≤ μ ≤ exp t • ν`,
then the total variation distance of `μ` and `ν` is at most `tanh (t / 2)` times the sum of their
masses. -/
theorem tvDist_le_tanh_mul_of_smul_le_of_le_smul {t : ℝ}
    (h₁ : ENNReal.ofReal (Real.exp (-t)) • ν ≤ μ) (h₂ : μ ≤ ENNReal.ofReal (Real.exp t) • ν) :
    tvDist μ ν ≤ Real.tanh (t / 2) * (μ.real univ + ν.real univ) := by
  rw [Measure.smul_le_iff_le_inv_smul (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg,
    ENNReal.ofReal, Measure.coe_nnreal_smul] at h₁
  rw [ENNReal.ofReal, Measure.coe_nnreal_smul] at h₂
  by_cases hν : IsFiniteMeasure ν
  swap
  · -- Both measures are infinite, and both sides are `0`.
    have hμ : ¬IsFiniteMeasure μ := fun _ ↦ hν (isFiniteMeasure_of_le _ h₁)
    rw [not_isFiniteMeasure_iff] at hμ
    simp [tvDist_of_not_isFiniteMeasure_right hν, measureReal_def, hμ,
      not_isFiniteMeasure_iff.1 hν]
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le _ h₂
  -- `x ≤ exp t * y` means `x - y ≤ tanh (t / 2) * (x + y)`.
  have key {x y : ℝ} (h : x ≤ Real.exp t * y) : x - y ≤ Real.tanh (t / 2) * (x + y) := by
    have hexp : Real.exp t * (1 - Real.tanh (t / 2)) = 1 + Real.tanh (t / 2) := by
      rw [Real.one_sub_tanh, Real.one_add_tanh, ← mul_div_assoc, ← Real.exp_add]
      ring_nf
    linear_combination mul_le_mul_of_nonneg_left h (sub_nonneg.2 (Real.tanh_lt_one (t / 2)).le) +
      y * hexp
  have hreal {m₁ m₂ : Measure α} [IsFiniteMeasure m₂] (h : m₁ ≤ (Real.exp t).toNNReal • m₂)
      (s : Set α) : m₁.real s ≤ Real.exp t * m₂.real s := by
    have := ENNReal.toReal_mono (measure_ne_top ((Real.exp t).toNNReal • m₂) s) (h s)
    rwa [← measureReal_def, ← measureReal_def, measureReal_nnreal_smul_apply,
      Real.coe_toNNReal _ (Real.exp_pos t).le] at this
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  rw [hs.tvDist_eq, ← measureReal_add_measureReal_compl hs.measurableSet (μ := μ),
    ← measureReal_add_measureReal_compl hs.measurableSet (μ := ν)]
  linarith [key (hreal h₁ s), key (hreal h₂ sᶜ)]

/-- **Total variation from eventwise bounds.** For finite measures, if every measurable event has
`μ`-mass at most its `ν`-mass plus `c`, and `ν`-mass at most its `μ`-mass plus `d`, then
`etvDist μ ν ≤ c + d`. -/
theorem etvDist_le_of_forall_le_add {c d : ℝ≥0∞}
    (h₁ : ∀ A, MeasurableSet A → μ A ≤ ν A + c) (h₂ : ∀ A, MeasurableSet A → ν A ≤ μ A + d) :
    etvDist μ ν ≤ c + d := by
  rw [etvDist_eq_iSup_sub_add_iSup_sub]
  gcongr
  · exact iSup₂_le fun A hA => tsub_le_iff_left.2 (h₁ A hA)
  · exact iSup₂_le fun A hA => tsub_le_iff_left.2 (h₂ A hA)

omit [IsFiniteMeasure ν] in
/-- **Total variation as an eventwise bound.** For a finite measure and a measure of the same total
mass (e.g. two probability measures), `etvDist μ ν ≤ 2 * c` if and only if every measurable event
has `μ`-mass at most its `ν`-mass plus `c`. In other words, `etvDist μ ν` is twice the distance
`sup_A |μ A - ν A|`. -/
theorem etvDist_le_two_mul_iff (h : μ univ = ν univ) {c : ℝ≥0∞} :
    etvDist μ ν ≤ 2 * c ↔ ∀ A, MeasurableSet A → μ A ≤ ν A + c := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  rw [etvDist_eq_totalVariation_toSignedMeasure_sub_univ,
    Measure.totalVariation_toSignedMeasure_sub_univ_le_two_mul_iff h]

omit [IsFiniteMeasure ν] in
/-- For a finite measure and a measure of the same total mass (e.g. two probability measures), the
real masses of a set, measurable or not, differ by at most half the total variation distance: this
is the statistical normalization `sup_A |μ A - ν A|` of the distance. -/
theorem abs_measureReal_sub_le_tvDist_div_two (h : μ univ = ν univ) (s : Set α) :
    |μ.real s - ν.real s| ≤ tvDist μ ν / 2 := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  have key : ∀ (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν], μ univ = ν univ →
      μ.real s ≤ ν.real s + tvDist μ ν / 2 := by
    intro μ ν _ _ h
    -- Each measurable excess is at most half the distance, hence so is the excess on `s`.
    have h2 : μ s ≤ ν s + etvDist μ ν / 2 := measure_le_add_of_iSup_sub_le (by
      rw [etvDist_eq_two_mul_iSup_sub h, mul_div_assoc,
        ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]) s
    have hc : etvDist μ ν / 2 ≠ ∞ := ENNReal.div_ne_top (etvDist_ne_top μ ν) two_ne_zero
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top ν s, hc⟩) h2
    rwa [ENNReal.toReal_add (measure_ne_top ν s) hc, ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ← tvDist, ← measureReal_def, ← measureReal_def] at h3
  have h₁ := key μ ν h
  have h₂ := key ν μ h.symm
  rw [tvDist_comm] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [IsFiniteMeasure ν] in
/-- **Total variation as a real eventwise bound.** For a finite measure and a measure of the same
total mass (e.g. two probability measures), `tvDist μ ν ≤ 2 * c` if and only if every measurable
event has real `μ`-mass at most its real `ν`-mass plus `c`. This is the real-valued form of
`etvDist_le_two_mul_iff`. -/
theorem tvDist_le_two_mul_iff (h : μ univ = ν univ) {c : ℝ} :
    tvDist μ ν ≤ 2 * c ↔ ∀ A, MeasurableSet A → μ.real A ≤ ν.real A + c := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  refine ⟨fun hc A _ ↦ ?_, fun hA ↦ ?_⟩
  · linarith [(abs_le.1 (abs_measureReal_sub_le_tvDist_div_two h A)).2]
  have hc : 0 ≤ c := by simpa using hA ∅ MeasurableSet.empty
  have key := (etvDist_le_two_mul_iff h (c := ENNReal.ofReal c)).2 fun A hA' ↦ by
    rw [← ofReal_measureReal (measure_ne_top μ A), ← ofReal_measureReal (measure_ne_top ν A),
      ← ENNReal.ofReal_add measureReal_nonneg hc]
    exact ENNReal.ofReal_le_ofReal (hA A hA')
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_tvDist,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact key

omit [IsFiniteMeasure ν] in
/-- For a finite measure and a measure of the same total mass (e.g. two probability measures), a
Hahn decomposition set `s` attains half the total variation distance:
`ν.real s - μ.real s = tvDist μ ν / 2`. -/
theorem IsHahnDecomposition.measureReal_sub_eq_tvDist_div_two {s : Set α}
    (hs : IsHahnDecomposition μ ν s) (h : μ univ = ν univ) :
    ν.real s - μ.real s = tvDist μ ν / 2 := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  have hμ := measureReal_compl (μ := μ) hs.measurableSet
  have hν := measureReal_compl (μ := ν) hs.measurableSet
  have huniv : μ.real univ = ν.real univ := by simp [measureReal_def, h]
  linarith [hs.tvDist_eq]

omit [IsFiniteMeasure ν] in
/-- For a finite measure and a measure of the same total mass (e.g. two probability measures), the
complement `sᶜ` of a Hahn decomposition set attains half the total variation distance:
`μ.real sᶜ - ν.real sᶜ = tvDist μ ν / 2`. -/
theorem IsHahnDecomposition.measureReal_compl_sub_eq_tvDist_div_two {s : Set α}
    (hs : IsHahnDecomposition μ ν s) (h : μ univ = ν univ) :
    μ.real sᶜ - ν.real sᶜ = tvDist μ ν / 2 := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  simpa [tvDist_comm] using hs.compl.measureReal_sub_eq_tvDist_div_two h.symm

omit [IsFiniteMeasure ν] in
/-- For a finite measure and a measure of the same total mass (e.g. two probability measures), a
Hahn decomposition set `s` attains the statistical total variation supremum:
`|μ.real s - ν.real s| = tvDist μ ν / 2`. -/
theorem IsHahnDecomposition.abs_measureReal_sub_eq_tvDist_div_two {s : Set α}
    (hs : IsHahnDecomposition μ ν s) (h : μ univ = ν univ) :
    |μ.real s - ν.real s| = tvDist μ ν / 2 := by
  rw [abs_sub_comm, hs.measureReal_sub_eq_tvDist_div_two h,
    abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)]

/-- The total variation distance between finite measures is twice the supremum of
`μ.real A - ν.real A` over measurable events `A`, corrected by the difference
`ν.real univ - μ.real univ` of the total masses, of either sign. This is the real-valued form of
`etvDist_add_measure_univ_eq_two_mul_iSup_sub_add`. -/
theorem tvDist_eq_two_mul_iSup_measureReal_sub_add :
    tvDist μ ν = 2 * (⨆ (A : Set α) (_ : MeasurableSet A), (μ.real A - ν.real A)) +
      (ν.real univ - μ.real univ) := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  -- An event and its complement share the total variation distance.
  have hle (A : Set α) (hA : MeasurableSet A) :
      μ.real A - ν.real A ≤ (tvDist μ ν + (μ.real univ - ν.real univ)) / 2 := by
    linarith [abs_measureReal_sub_add_abs_measureReal_compl_sub_le_tvDist (μ := μ) (ν := ν) hA,
      le_abs_self (μ.real A - ν.real A), neg_abs_le (μ.real Aᶜ - ν.real Aᶜ),
      measureReal_add_measureReal_compl (μ := μ) hA, measureReal_add_measureReal_compl (μ := ν) hA]
  rw [TauCeti.cbiSup_eq_of_forall_le_of_le (by simpa using hle ∅ .empty) hle
    hs.measurableSet.compl]
  · ring
  · linarith [hs.tvDist_eq, measureReal_add_measureReal_compl (μ := μ) hs.measurableSet,
      measureReal_add_measureReal_compl (μ := ν) hs.measurableSet]

omit [IsFiniteMeasure ν] in
/-- For a finite measure and a measure of the same total mass (e.g. two probability measures), the
total variation distance is twice the supremum of `μ.real A - ν.real A` over measurable events
`A`. This is the real-valued form of `etvDist_eq_two_mul_iSup_sub`. -/
theorem tvDist_eq_two_mul_iSup_measureReal_sub (h : μ univ = ν univ) :
    tvDist μ ν = 2 * ⨆ (A : Set α) (_ : MeasurableSet A), (μ.real A - ν.real A) := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  rw [tvDist_eq_two_mul_iSup_measureReal_sub_add, measureReal_def ν univ, ← h, ← measureReal_def,
    sub_self, add_zero]

omit [IsFiniteMeasure ν] in
/-- **Total variation distance, statistical form.** For a finite measure and a measure of the same
total mass (e.g. two probability measures), `tvDist μ ν` is twice the supremum of
`|μ.real A - ν.real A|` over measurable events `A`. -/
theorem tvDist_eq_two_mul_iSup_abs_measureReal_sub (h : μ univ = ν univ) :
    tvDist μ ν = 2 * ⨆ (A : Set α) (_ : MeasurableSet A), |μ.real A - ν.real A| := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  rw [TauCeti.cbiSup_eq_of_forall_le_of_le
    (by rw [Real.sSup_empty]; exact div_nonneg tvDist_nonneg zero_le_two)
    (fun A _ ↦ abs_measureReal_sub_le_tvDist_div_two h A)
    hs.measurableSet (hs.abs_measureReal_sub_eq_tvDist_div_two h).ge]
  ring

omit [IsFiniteMeasure ν] in
/-- The total variation distance from a point mass to a probability measure is twice the
probability of missing that point. The factor two is Mathlib's normalization. -/
@[simp] theorem etvDist_dirac_left (x : α) [IsProbabilityMeasure ν] :
    etvDist (Measure.dirac x) ν = 2 * (1 - ν {x}) := by
  rw [etvDist_eq_two_mul_iSup_sub (by simp)]
  congr 1
  apply le_antisymm
  · refine iSup₂_le fun A hA => ?_
    by_cases hx : x ∈ A
    · rw [Measure.dirac_apply' _ hA, Set.indicator_of_mem hx]
      exact tsub_le_tsub_left (measure_mono (Set.singleton_subset_iff.mpr hx)) 1
    · simp [Measure.dirac_apply' _ hA, hx]
  · have hT := measurableSet_toMeasurable ν {x}
    simpa [Measure.dirac_apply' _ hT, subset_toMeasurable ν {x} rfl] using
      le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) => Measure.dirac x A - ν A)
        (toMeasurable ν {x}) hT

omit [IsFiniteMeasure ν] in
/-- The real-valued total variation distance from a point mass to a probability measure. -/
@[simp] theorem tvDist_dirac_left (x : α) [IsProbabilityMeasure ν] :
    tvDist (Measure.dirac x) ν = 2 * (1 - ν.real {x}) := by
  rw [tvDist, etvDist_dirac_left, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le (prob_le_one) (by simp)]
  simp [Measure.real]

end MeasureTheory
