/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Finset
public import TauCeti.MeasureTheory.Measure.PointMeasure.Translate
public import TauCeti.Probability.PointProcess.Gibbs.LocalEnergy

/-!
# The local energy of a point in an infinite configuration

Let `H` be an energy on the finite configurations of a space `S`. For a measure `μ` on `S`, such
as a point measure with infinitely many points, `infLocalEnergy H R μ ξ` is the local energy of
the point `ξ` at the finite configuration of the atoms of `μ` in the closed ball `B(ξ, R)`. The
multiplicities of the atoms are forgotten, and a ball with infinitely many atoms counts as
empty, as for `MeasureTheory.Measure.localConfig`.

The number `R` is a cutoff. If `H` has finite range `R`, the cutoff does not matter: at a finite
configuration `x` of finite energy and a new point `ξ`, `infLocalEnergy` is `localEnergy H x ξ`.

## Main results

* `infLocalEnergy_ofFinset`: for the point measure of a finite configuration `x` it is the local
  energy at the points of `x` within distance `R` of `ξ`.
* `IsFiniteRange.localEnergy_localConfig`: for an energy of finite range `R`, the local energy of
  `ξ` may be computed in any window `Δ ⊇ B(ξ, R)` with finitely many atoms, not containing `ξ`,
  and finite energy.
* `IsFiniteRange.infLocalEnergy_ofFinset`: for an energy of finite range `R` and a new point,
  `infLocalEnergy` extends `localEnergy` from configurations of finite energy.
* `infLocalEnergy_congr`, `infLocalEnergy_restrict`: it depends only on the atoms in `B(ξ, R)`.
* `IsTranslationInvariant.infLocalEnergy_map_add_right`,
  `IsTranslationInvariant.infLocalEnergy_vadd`: for a translation-invariant energy it is
  translation invariant.

The cutoff must be at least the range of the energy:
`localEnergy_widomRowlinsonEnergy_lt_infLocalEnergy` in
`TauCeti.Probability.PointProcess.Gibbs.WidomRowlinson` shows that for the Widom–Rowlinson energy
with balls of radius `R`, of range `2R`, the cutoff `R` misses a neighbour.

All statements are in the namespace `TauCeti.Probability`.

## References

* D. Dereudre, Introduction to the theory of Gibbs point processes, in D. Coupier (ed.),
  *Stochastic Geometry*, Lecture Notes in Mathematics 2237, Springer, 2019, pp. 181–229:
  Definition 5.4, p. 192, and Definition 5.7, p. 198.

The definition is adapted from `MSSS/GibbsPointProcesses/InfiniteVolume.lean` of B. Braams,
`lean-MSSS`, <https://github.com/bjbraams/lean-MSSS>.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti.Probability

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [DecidableEq S]
  {H : Finset S → WithTop ℝ} {R : ℝ} {μ ν : Measure S} {ξ : S}

/-! ### Definition and locality -/

/-- The *local energy* of a point `ξ` in a possibly infinite configuration, given by a measure
`μ`: the local energy of `ξ` at the finite configuration of the atoms of `μ` within distance `R`
of `ξ`. -/
noncomputable def infLocalEnergy (H : Finset S → WithTop ℝ) (R : ℝ) (μ : Measure S) (ξ : S) :
    WithTop ℝ :=
  localEnergy H (μ.localConfig (closedBall ξ R)) ξ

theorem infLocalEnergy_def (H : Finset S → WithTop ℝ) (R : ℝ) (μ : Measure S) (ξ : S) :
    infLocalEnergy H R μ ξ = localEnergy H (μ.localConfig (closedBall ξ R)) ξ :=
  (rfl)

/-- The local energy of `ξ` depends only on which points of `B(ξ, R)` are atoms. -/
theorem infLocalEnergy_congr (H : Finset S → WithTop ℝ)
    (h : ∀ a ∈ closedBall ξ R, μ {a} = 0 ↔ ν {a} = 0) :
    infLocalEnergy H R μ ξ = infLocalEnergy H R ν ξ := by
  rw [infLocalEnergy_def, infLocalEnergy_def, Measure.localConfig_congr h]

/-- Restricting the measure to a set that contains `B(ξ, R)` does not change the local energy of
`ξ`. -/
theorem infLocalEnergy_restrict (H : Finset S → WithTop ℝ) (μ : Measure S) {Δ : Set S}
    (hΔ : closedBall ξ R ⊆ Δ) :
    infLocalEnergy H R (μ.restrict Δ) ξ = infLocalEnergy H R μ ξ :=
  infLocalEnergy_congr H fun a ha ↦ by
    rw [Measure.restrict_eq_self μ (singleton_subset_iff.2 (hΔ ha))]

/-- In a measure without atoms, such as the zero measure, the local energy is that at the empty
configuration. -/
@[simp]
theorem infLocalEnergy_of_nullSingletonClass [NullSingletonClass μ] (H : Finset S → WithTop ℝ)
    (R : ℝ) (ξ : S) : infLocalEnergy H R μ ξ = localEnergy H ∅ ξ := by
  rw [infLocalEnergy_def, Measure.localConfig_eq_empty_of_nullSingletonClass]

/-- For `0 ≤ R`, the local energy of an atom is `0` if its ball contains finitely many atoms. -/
theorem infLocalEnergy_of_measure_singleton_ne_zero (H : Finset S → WithTop ℝ) (hR : 0 ≤ R)
    (hfin : (closedBall ξ R ∩ μ.positiveSingletons).Finite) (hξ : μ {ξ} ≠ 0) :
    infLocalEnergy H R μ ξ = 0 :=
  localEnergy_of_mem H ((Measure.mem_localConfig hfin).2 ⟨mem_closedBall_self hR, hξ⟩)

/-! ### Finite configurations and finite range -/

/-- For measurable singletons, at the point measure of a finite configuration `x` the local
energy of `ξ` is its local energy at the points of `x` within distance `R`. -/
theorem infLocalEnergy_ofFinset [MeasurableSingletonClass S] (H : Finset S → WithTop ℝ) (R : ℝ)
    (x : Finset S) (ξ : S) :
    infLocalEnergy H R (PointMeasure.ofFinset x : Measure S) ξ =
      localEnergy H (x.filter fun η ↦ dist ξ η ≤ R) ξ := by
  classical
  rw [infLocalEnergy_def, PointMeasure.localConfig_ofFinset]
  simp only [mem_closedBall']

/-- Let `H` have finite range `R`, and let `Δ ⊇ B(ξ, R)` contain finitely many atoms of `μ`, not
`ξ` itself, with finite energy. Then the local energy of `ξ` at the atoms in `Δ` is
`infLocalEnergy H R μ ξ`. -/
theorem IsFiniteRange.localEnergy_localConfig (h : IsFiniteRange H R) {Δ : Set S}
    (hΔ : closedBall ξ R ⊆ Δ) (hfin : (Δ ∩ μ.positiveSingletons).Finite) (hξ : μ {ξ} = 0)
    (hH : H (μ.localConfig Δ) ≠ ⊤) :
    localEnergy H (μ.localConfig Δ) ξ = infLocalEnergy H R μ ξ := by
  rw [h.localEnergy_eq (fun hmem ↦ ((Measure.mem_localConfig hfin).1 hmem).2 hξ) hH,
    infLocalEnergy_def]
  congr 1
  ext a
  rw [Finset.mem_filter, Measure.mem_localConfig hfin,
    Measure.mem_localConfig (hfin.subset (inter_subset_inter_left _ hΔ)), mem_closedBall']
  exact ⟨fun ha ↦ ⟨ha.2, ha.1.2⟩, fun ha ↦ ⟨⟨hΔ (mem_closedBall'.2 ha.1), ha.2⟩, ha.1⟩⟩

/-- For an energy of finite range `R` and measurable singletons, at a finite configuration `x` of
finite energy the local energy `infLocalEnergy` of a new point is `localEnergy H x ξ`. -/
theorem IsFiniteRange.infLocalEnergy_ofFinset [MeasurableSingletonClass S]
    (h : IsFiniteRange H R) {x : Finset S} (hξ : ξ ∉ x) (hx : H x ≠ ⊤) :
    infLocalEnergy H R (PointMeasure.ofFinset x : Measure S) ξ = localEnergy H x ξ := by
  rw [Probability.infLocalEnergy_ofFinset, h.localEnergy_eq hξ hx]

/-! ### Translation invariance -/

section Translation

variable [AddGroup S] [IsIsometricVAdd Sᵃᵒᵖ S]

/-- For a translation-invariant energy, translating the measure and the point by the same vector
does not change the local energy. -/
theorem IsTranslationInvariant.infLocalEnergy_map_add_right [MeasurableAdd S]
    (h : IsTranslationInvariant H) (R : ℝ) (μ : Measure S) (ξ v : S) :
    infLocalEnergy H R (μ.map (· + v)) (ξ + v) = infLocalEnergy H R μ ξ := by
  have hconf : (μ.map (· + v)).localConfig (closedBall (ξ + v) R) =
      (μ.localConfig (closedBall ξ R)).image (· + v) := by
    rw [Measure.localConfig_map (measurableEmbedding_addRight v),
      preimage_add_right_closedBall, add_sub_cancel_right, Finset.map_eq_image,
      Function.Embedding.coeFn_mk]
  rw [infLocalEnergy_def, infLocalEnergy_def, hconf, h.localEnergy_image]

/-- For a translation-invariant energy, the local energy of `ξ` in the translate `v +ᵥ γ`, which
moves the points `η` of `γ` to `η - v`, is the local energy of `ξ + v` in `γ`. -/
theorem IsTranslationInvariant.infLocalEnergy_vadd [BorelSpace S] [IsTopologicalAddGroup S]
    (h : IsTranslationInvariant H) (R : ℝ) (γ : PointMeasure S) (ξ v : S) :
    infLocalEnergy H R (v +ᵥ γ : PointMeasure S) ξ = infLocalEnergy H R γ (ξ + v) := by
  have := h.infLocalEnergy_map_add_right R (γ : Measure S) (ξ + v) (-v)
  rw [add_neg_cancel_right] at this
  simpa only [PointMeasure.toMeasure_vadd, sub_eq_add_neg] using this

end Translation

end TauCeti.Probability
