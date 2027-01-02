/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Map.MeanPooling
public import TauCeti.Probability.StochasticOrder.Convex
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral

/-!
# Pooling the mass of a set at its mean

For a finite measure `μ` on `ℝ` with finite first moment and a measurable set `s`,
the map `μ.meanPooling s` sends every point
of `s` to the mean `⨍ y in s, y ∂μ` of `μ` on `s` and fixes the other points. The image of `μ`
under it carries the mass of `s` as one atom at its mean. By Jensen's inequality on `s` this image
is below `μ` in the convex order (`TauCeti.convexOrderLE_map_meanPooling`), and it has the same
stop-loss transform `∫ (x - t)⁺` as `μ` at every `t` that `s` does not cross
(`MeasureTheory.Measure.integral_max_sub_zero_map_meanPooling`).

Pooling the mass outside a bounded interval, or pooling each tail in turn, gives a law of
bounded support below the original law in the convex order.

## Main declarations

* `TauCeti.convexOrderLE_map_meanPooling`: pooling decreases a law in the convex order.
* `TauCeti.ConvexOrderLE.exists_bounded_approx`: approximate two probability laws in convex
  order simultaneously by laws of bounded support while preserving the order.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Section 3.A.
-/

public section

open MeasureTheory Set

namespace TauCeti

open MeasureTheory.Measure

variable {μ ν : Measure ℝ} {s : Set ℝ}

variable [IsFiniteMeasure μ] in
/-- Replacing the mass of a measurable set by one atom at its mean does not increase the
integral of any convex function integrable under both laws. -/
theorem convexOrderLE_map_meanPooling (hμ : Integrable id μ) (hs : MeasurableSet s) :
    ConvexOrderLE (μ.map (μ.meanPooling s)) μ := by
  have hint : Integrable id (μ.map (μ.meanPooling s)) := by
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

/-- If a law `μ` carried by `[-R, R]` is below `ν` in the convex order, its stop-loss transform
stays below the one of `ν` when the mass of `ν` on `(R, ∞)` and then the mass on `(-∞, -R)` are
pooled at their means. -/
private theorem ConvexOrderLE.integral_max_sub_zero_le_map_meanPooling_tails [IsFiniteMeasure ν]
    (h : ConvexOrderLE μ ν) {R : ℝ} (hμR : ∀ᵐ x ∂μ, |x| ≤ R) (t : ℝ) :
    ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂((ν.map (ν.meanPooling (Ioi R))).map
      ((ν.map (ν.meanPooling (Ioi R))).meanPooling (Iio (-R)))) := by
  set ν₁ := ν.map (ν.meanPooling (Ioi R))
  have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map ν _
  have hle₁ : ConvexOrderLE ν₁ ν :=
    convexOrderLE_map_meanPooling h.integrable_right measurableSet_Ioi
  have hle₂ := convexOrderLE_map_meanPooling hle₁.integrable_left (measurableSet_Iio (a := -R))
  rcases lt_or_ge R t with ht | ht
  · -- Above `R` the smaller law has no mass.
    rw [integral_eq_zero_of_ae (f := fun x ↦ max (x - t) 0) (hμR.mono fun x hx ↦
      max_eq_right (sub_nonpos.2 ((abs_le.1 hx).2.trans ht.le)))]
    exact integral_nonneg fun x ↦ le_max_right _ _
  rcases lt_or_ge t (-R) with ht' | ht'
  · -- Below `-R` the stop-loss transform of the smaller law is `∫ (x - t)`, if `μ` is finite.
    by_cases hi : Integrable (fun x ↦ max (x - t) 0) μ
    · have : IsFiniteMeasure μ := by
        refine (integrable_const_iff_isFiniteMeasure (sub_pos.2 ht').ne').1
          (hi.mono' aestronglyMeasurable_const (hμR.mono fun x hx ↦ ?_))
        rw [Real.norm_of_nonneg (sub_pos.2 ht').le]
        exact (sub_le_sub_right (abs_le.1 hx).1 t).trans (le_max_left _ _)
      calc _ = ∫ x, (x - t) ∂μ :=
            integral_congr_ae (hμR.mono fun x hx ↦
              max_eq_left (by linarith [(abs_le.1 hx).1]))
        _ = ∫ x, (x - t) ∂ν₁.map (ν₁.meanPooling (Iio (-R))) := by
            rw [integral_sub (f := fun x ↦ x) h.integrable_left (integrable_const t),
              integral_sub (f := fun x ↦ x) hle₂.integrable_left (integrable_const t)]
            simp only [integral_const, h.integral_id_eq, hle₂.integral_id_eq,
              hle₁.integral_id_eq,
              h.measureReal_univ_eq, hle₂.measureReal_univ_eq,
              hle₁.measureReal_univ_eq]
        _ ≤ _ := integral_mono (hle₂.integrable_left.sub (integrable_const t))
            (hle₂.integrable_left.sub (integrable_const t)).pos_part fun x ↦ le_max_left _ _
    · rw [integral_undef hi]
      exact integral_nonneg fun x ↦ le_max_right _ _
  · -- In between, pooling the tails of `ν` does not change its stop-loss transform.
    rw [integral_max_sub_zero_map_meanPooling hle₁.integrable_left measurableSet_Iio
        (.inr (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 ht'))),
      integral_max_sub_zero_map_meanPooling h.integrable_right measurableSet_Ioi
        (.inl (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 ht)))]
    exact h.integral_max_sub_zero_le t

/-- Approximation of two laws in the convex order by laws of bounded support: for every `n` there
are measurable maps `S`, `T` of bounded range that fix the points of `[-n, n]`, such that the image
of `μ` under `S` and the image of `ν` under `T` are laws, the first is below the second, and the
second is below `ν`. -/
theorem ConvexOrderLE.exists_bounded_approx [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ConvexOrderLE μ ν) (n : ℕ) :
    ∃ S T : ℝ → ℝ, Measurable S ∧ Measurable T ∧
      (∀ x, |x| ≤ (n : ℝ) → S x = x) ∧ (∀ x, |x| ≤ (n : ℝ) → T x = x) ∧
      (∃ C, ∀ x, |S x| ≤ C ∧ |T x| ≤ C) ∧
      IsProbabilityMeasure (μ.map S) ∧ IsProbabilityMeasure (ν.map T) ∧
      ConvexOrderLE (μ.map S) (ν.map T) ∧ ConvexOrderLE (ν.map T) ν := by
  -- `S` pools the complement of `[-n, n]`; `T` pools `(R, ∞)` and then `(-∞, -R)`.
  set s : Set ℝ := (Icc (-n : ℝ) n)ᶜ
  have hsm : MeasurableSet s := measurableSet_Icc.compl
  set R : ℝ := max n |⨍ y in s, y ∂μ|
  have hnR : (n : ℝ) ≤ R := le_max_left _ _
  have hSR (x : ℝ) : |μ.meanPooling s x| ≤ R :=
    abs_meanPooling_le (le_max_right _ _) fun hx ↦ (abs_le.2 (notMem_compl_iff.1 hx)).trans hnR
  have hT₁ := measurable_meanPooling (μ := ν) (measurableSet_Ioi (a := R))
  set ν₁ := ν.map (ν.meanPooling (Ioi R))
  have hT₂ := measurable_meanPooling (μ := ν₁) (measurableSet_Iio (a := -R))
  have : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hT₁.aemeasurable).2 inferInstance
  have hT : ν.map (ν₁.meanPooling (Iio (-R)) ∘ ν.meanPooling (Ioi R)) =
      ν₁.map (ν₁.meanPooling (Iio (-R))) := (Measure.map_map hT₂ hT₁).symm
  have : IsProbabilityMeasure (μ.map (μ.meanPooling s)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_meanPooling hsm).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν₁.map (ν₁.meanPooling (Iio (-R)))) :=
    (Measure.isProbabilityMeasure_map_iff hT₂.aemeasurable).2 inferInstance
  have hle₁ : ConvexOrderLE ν₁ ν := convexOrderLE_map_meanPooling h.integrable_right
    measurableSet_Ioi
  have hle₂ := convexOrderLE_map_meanPooling hle₁.integrable_left (measurableSet_Iio (a := -R))
  have hSμ := convexOrderLE_map_meanPooling h.integrable_left hsm
  have hSν := hSμ.trans h
  refine ⟨μ.meanPooling s, ν₁.meanPooling (Iio (-R)) ∘ ν.meanPooling (Ioi R),
    measurable_meanPooling hsm, hT₂.comp hT₁, fun x hx ↦ ?_, fun x hx ↦ ?_,
    ⟨max R (max |⨍ y in Ioi R, y ∂ν| |⨍ y in Iio (-R), y ∂ν₁|), fun x ↦
      ⟨(hSR x).trans (le_max_left _ _), ?_⟩⟩, inferInstance, hT ▸ inferInstance, ?_,
    hT ▸ hle₂.trans hle₁⟩
  · exact meanPooling_of_notMem (notMem_compl_iff.2 (abs_le.1 hx))
  · have hx' := abs_le.1 (hx.trans hnR)
    rw [Function.comp_apply, meanPooling_of_notMem (s := Ioi R) (notMem_Ioi.2 hx'.2),
      meanPooling_of_notMem (notMem_Iio.2 hx'.1)]
  · refine abs_meanPooling_le (by simp) fun hx₂ ↦ abs_le.2 ⟨?_, ?_⟩
    · exact (neg_le_neg (le_max_left _ _)).trans (notMem_Iio.1 hx₂)
    · by_cases hx : x ∈ Ioi R
      · rw [meanPooling_of_mem hx]
        exact (le_abs_self _).trans (by simp)
      · rw [meanPooling_of_notMem hx]
        exact (notMem_Ioi.1 hx).trans (le_max_left _ _)
  · rw [hT]
    exact convexOrderLE_iff_stopLoss.2 ⟨hSμ.integrable_left, hle₂.integrable_left,
      hSν.integral_id_eq.trans (hle₂.trans hle₁).integral_id_eq.symm,
      hSν.integral_max_sub_zero_le_map_meanPooling_tails ((ae_map_iff
        (measurable_meanPooling hsm).aemeasurable (by measurability)).2 (ae_of_all _ hSR))⟩

end TauCeti
