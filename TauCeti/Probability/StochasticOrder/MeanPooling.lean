/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.Convex
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral

/-!
# Pooling the mass of a set at its mean

For a finite measure `μ` on `ℝ` and a set `s`, the map `TauCeti.meanPooling μ s` sends every point
of `s` to the mean `⨍ y in s, y ∂μ` of `μ` on `s` and fixes the other points. The image of `μ`
under it carries the mass of `s` as one atom at its mean. By Jensen's inequality on `s` this image
is below `μ` in the convex order (`TauCeti.convexOrderLE_map_meanPooling`), and it has the same
stop-loss transform `∫ (x - t)⁺` as `μ` at every `t` that `s` does not cross
(`TauCeti.integral_max_sub_zero_map_meanPooling`).

Pooling a tail gives approximations of a law by laws of bounded support that are monotone for the
convex order.

## Main declarations

* `TauCeti.meanPooling`: the map that pools the mass of `s` at its mean.
* `TauCeti.meanPooling_of_mem`, `TauCeti.meanPooling_of_notMem`, `TauCeti.meanPooling_empty`: its
  values.
* `TauCeti.abs_meanPooling_le`, `TauCeti.measurable_meanPooling`: a bound and measurability.
* `TauCeti.map_meanPooling`, `TauCeti.integral_map_meanPooling`: the pooled law and integrals
  against it.
* `TauCeti.convexOrderLE_map_meanPooling`: pooling decreases a law in the convex order.
* `TauCeti.integral_max_sub_zero_map_meanPooling`: the stop-loss transform at a point that `s` does
  not cross is unchanged.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Section 3.A.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {μ : Measure ℝ} {s : Set ℝ} {x t : ℝ}

open Classical in
/-- The map that sends every point of `s` to the mean `⨍ y in s, y ∂μ` of `μ` on `s` and fixes the
points outside `s`. -/
noncomputable def meanPooling (μ : Measure ℝ) (s : Set ℝ) (x : ℝ) : ℝ :=
  if x ∈ s then ⨍ y in s, y ∂μ else x

/-- Pooling sends the points of `s` to the mean of `μ` on `s`. -/
theorem meanPooling_of_mem (hx : x ∈ s) : meanPooling μ s x = ⨍ y in s, y ∂μ := by
  simp [meanPooling, hx]

/-- Pooling fixes the points outside `s`. -/
theorem meanPooling_of_notMem (hx : x ∉ s) : meanPooling μ s x = x := by
  simp [meanPooling, hx]

/-- Pooling the empty set is the identity. -/
@[simp]
theorem meanPooling_empty (μ : Measure ℝ) : meanPooling μ ∅ = id :=
  funext fun _ ↦ meanPooling_of_notMem (notMem_empty _)

/-- The pooling map is bounded by `C` at `x` if the mean of `μ` on `s` is bounded by `C` and `x` is
too, unless it is pooled. -/
theorem abs_meanPooling_le {C : ℝ} (hs : |⨍ y in s, y ∂μ| ≤ C) (hx : x ∉ s → |x| ≤ C) :
    |meanPooling μ s x| ≤ C := by
  by_cases h : x ∈ s
  · rwa [meanPooling_of_mem h]
  · rw [meanPooling_of_notMem h]
    exact hx h

/-- Pooling the mass of a measurable set is a measurable map. -/
@[fun_prop]
theorem measurable_meanPooling (hs : MeasurableSet s) : Measurable (meanPooling μ s) := by
  unfold meanPooling
  exact Measurable.ite hs measurable_const measurable_id

/-- The pooled law is `μ` outside `s` together with the mass of `s` as an atom at the mean of `μ` on
`s`. -/
theorem map_meanPooling (hs : MeasurableSet s) :
    μ.map (meanPooling μ s) = μ.restrict sᶜ + μ s • Measure.dirac (⨍ y in s, y ∂μ) := by
  ext u hu
  rw [Measure.map_apply (measurable_meanPooling hs) hu, add_apply,
    Measure.restrict_apply hu, smul_apply, Measure.dirac_apply' _ hu, smul_eq_mul,
    ← measure_inter_add_sdiff _ hs, add_comm]
  congr 1
  · congr 1
    ext x
    by_cases hx : x ∈ s <;> simp [hx, meanPooling_of_notMem]
  · by_cases hm : ⨍ y in s, y ∂μ ∈ u
    · rw [indicator_of_mem hm, Pi.one_apply, mul_one]
      congr 1
      ext x
      by_cases hx : x ∈ s <;> simp [hx, meanPooling_of_mem, hm]
    · rw [indicator_of_notMem hm, mul_zero, ← measure_empty (μ := μ)]
      congr 1
      ext x
      by_cases hx : x ∈ s <;> simp [hx, meanPooling_of_mem, hm]

variable [IsFiniteMeasure μ]

/-- The integral of `φ` against the pooled law is its integral outside `s` plus the mass of `s`
times the value of `φ` at the mean of `μ` on `s`. -/
theorem integral_map_meanPooling (hs : MeasurableSet s) {φ : ℝ → ℝ}
    (hφμ : IntegrableOn φ sᶜ μ) :
    ∫ x, φ x ∂μ.map (meanPooling μ s) =
      ∫ x in sᶜ, φ x ∂μ + μ.real s * φ (⨍ y in s, y ∂μ) := by
  rw [map_meanPooling hs, integral_add_measure hφμ
    ((integrable_dirac eNorm_lt_top).smul_measure (measure_ne_top μ s)), integral_smul_measure,
    integral_dirac, smul_eq_mul, measureReal_def]

/-- **Pooling decreases a law in the convex order.** Replacing the mass of a set by one atom at its
mean lowers the integral of every convex function, by Jensen's inequality on the set. -/
theorem convexOrderLE_map_meanPooling (hμ : Integrable id μ) (hs : MeasurableSet s) :
    ConvexOrderLE (μ.map (meanPooling μ s)) μ := by
  have hint : Integrable id (μ.map (meanPooling μ s)) := by
    rw [map_meanPooling hs]
    exact Integrable.add_measure hμ.integrableOn
      ((integrable_dirac eNorm_lt_top).smul_measure (measure_ne_top μ s))
  refine convexOrderLE_def.2 ⟨hint, hμ, fun φ hφ _ hφμ ↦ ?_⟩
  have hc : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  rw [integral_map_meanPooling hs hφμ.integrableOn, ← integral_add_compl hs hφμ, add_comm]
  gcongr
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [measureReal_def, h0, Measure.restrict_eq_zero.2 h0]
  · calc μ.real s * φ (⨍ y in s, y ∂μ) ≤ μ.real s * ⨍ y in s, φ y ∂μ := by
          gcongr
          exact hφ.map_set_average_le hc.continuousOn isClosed_univ h0 (measure_ne_top μ s)
            (by simp) hμ.integrableOn hφμ.integrableOn
      _ = ∫ y in s, φ y ∂μ := measure_smul_setAverage _ (measure_ne_top μ s)

/-- Pooling the mass of a set that lies on one side of `t` does not change the stop-loss transform
`∫ (x - t)⁺` at `t`. -/
theorem integral_max_sub_zero_map_meanPooling (hμ : Integrable id μ) (hs : MeasurableSet s)
    (hst : s ⊆ Ici t ∨ s ⊆ Iic t) :
    ∫ x, max (x - t) 0 ∂μ.map (meanPooling μ s) = ∫ x, max (x - t) 0 ∂μ := by
  have hint : Integrable (fun x ↦ max (x - t) 0) μ := (hμ.sub (integrable_const t)).pos_part
  rw [integral_map_meanPooling hs hint.integrableOn, ← integral_add_compl hs hint, add_comm]
  congr 1
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [measureReal_def, h0, Measure.restrict_eq_zero.2 h0]
  have hmem {u : Set ℝ} (hu : Convex ℝ u) (huc : IsClosed u) (hsu : s ⊆ u) :
      ⨍ y in s, y ∂μ ∈ u :=
    hu.set_average_mem huc h0 (measure_ne_top μ s) ((ae_restrict_mem hs).mono hsu) hμ.integrableOn
  rcases hst with hst | hst
  · rw [max_eq_left (sub_nonneg.2 (hmem (convex_Ici t) isClosed_Ici hst)),
      setIntegral_congr_fun hs fun x hx ↦ max_eq_left (sub_nonneg.2 (hst hx)),
      integral_sub (f := fun x ↦ x) hμ.integrableOn (integrable_const t), setIntegral_const,
      mul_sub, smul_eq_mul]
    exact congrArg (· - _) (measure_smul_setAverage _ (measure_ne_top μ s))
  · rw [max_eq_right (sub_nonpos.2 (hmem (convex_Iic t) isClosed_Iic hst)),
      setIntegral_congr_fun hs fun x hx ↦ max_eq_right (sub_nonpos.2 (hst hx))]
    simp

end TauCeti
