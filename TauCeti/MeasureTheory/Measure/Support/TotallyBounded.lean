/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support

/-!
# Masses of balls about the points of a totally bounded subset of the support

Every ball about a point of the support of a measure has positive mass. On a totally bounded subset
of the support, for instance on a compact space whose measure charges every nonempty open set, the
masses of the balls of a given positive radius are bounded below by one positive constant.

## Main results

* `TotallyBounded.exists_pos_forall_le_measure_eball`: the uniform lower bound.

## References

* S. Athreya, W. Löhr and A. Winter, *The gap between Gromov-vague and Gromov–Hausdorff-vague
  topology*, Stochastic Process. Appl. 126 (2016), 2527–2553; read in arXiv:1407.6309v2,
  Lemma 3.4, p. 11, for the lower bound on the support of a finite measure on a compact space.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

/-- **Balls of a given radius have mass bounded below.** If `s` is a totally bounded set of points
of the support of `μ` and `r > 0`, then some `δ > 0` bounds from below the mass of every ball of
radius `r` about a point of `s`. -/
theorem TotallyBounded.exists_pos_forall_le_measure_eball {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {s : Set X} (hs : TotallyBounded s) (hsμ : s ⊆ μ.support)
    {r : ℝ≥0∞} (hr : r ≠ 0) : ∃ δ > 0, ∀ x ∈ s, δ ≤ μ (eball x r) := by
  have hr2 : 0 < r / 2 := ENNReal.half_pos hr
  obtain ⟨t, hts, ht, hst⟩ := EMetric.totallyBounded_iff'.1 hs (r / 2) hr2
  lift t to Finset X using ht
  refine ⟨t.inf fun y ↦ μ (eball y (r / 2)), (Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun y hy ↦
    Measure.mem_support_iff_forall y |>.1 (hsμ (hts hy)) _ (eball_mem_nhds y hr2), fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hst hx)
  refine (Finset.inf_le hy).trans (measure_mono fun z hz ↦ ?_)
  calc edist z x ≤ edist z y + edist x y := edist_triangle_right z x y
    _ < r / 2 + r / 2 := ENNReal.add_lt_add hz hxy
    _ = r := ENNReal.add_halves r
