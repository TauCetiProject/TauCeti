/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Ultra

/-!
# Measures on an ultrametric ball for which balls of equal radius have equal measure

Let `D` be a closed ball of radius `r` in a second-countable ultrametric space, and call a
measure *uniform on `D`* if the measure of a closed ball with centre in `D` and radius `t ≤ r`
depends only on `t`. Two finite measures that are uniform on `D` are proportional on `D`
(`MeasureTheory.Measure.smul_restrict_closedBall_eq_of_isUltrametricDist`).

The proof computes the measure of `{(y, z) ∈ D × D | dist y z ≤ t}` for the product of the two
measures in both orders. So the ratio of the measures of a ball of radius `t` does not depend
on `t`, and closed balls generate the Borel sets.

The case of interest is the comparison of the Haar measure of a Lie group over a nonarchimedean
field, read in a chart, with an additive Haar measure.

## References

This is a local form, for ultrametric spaces, of the classical theorem that uniformly distributed
measures on a separable metric space are proportional, and the argument with the product measure is
the classical one. There the balls of radius `t` are compared in the limit `t → 0`; here closed
balls form a π-system, so no limit is needed.

* J. P. R. Christensen, *On some measures analogous to Haar measure*, Math. Scand. 26 (1970),
  103-106.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press, 1995,
  Theorem 3.4.
-/

public section

open Set Metric
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} {x : X} {r : ℝ}

/-- If all closed balls of radius `t` with centre in `D` have the same measure for `μ` and for `ν`,
then these measures are in the ratio `μ D : ν D`. -/
private theorem measure_closedBall_mul_eq (hμr : μ (closedBall x r) ≠ ∞)
    (hνr : ν (closedBall x r) ≠ ∞) {t : ℝ} (htr : t ≤ r)
    (hμ : ∀ y ∈ closedBall x r, μ (closedBall y t) = μ (closedBall x t))
    (hν : ∀ y ∈ closedBall x r, ν (closedBall y t) = ν (closedBall x t)) :
    ν (closedBall x r) * μ (closedBall x t) = μ (closedBall x r) * ν (closedBall x t) := by
  set D := closedBall x r
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hμr.lt_top⟩
  have : IsFiniteMeasure (ν.restrict D) := ⟨by simpa using hνr.lt_top⟩
  have hS : MeasurableSet {p : X × X | dist p.1 p.2 ≤ t} := measurableSet_le (by fun_prop) (by simp)
  have hsub (y) (hy : y ∈ D) : closedBall y t ⊆ D :=
    (closedBall_subset_closedBall htr).trans (IsUltrametricDist.closedBall_eq_of_mem hy).symm.subset
  have h := (prod_apply (μ := μ.restrict D) (ν := ν.restrict D) hS).symm.trans
    (prod_apply_symm hS)
  have h₁ : ∫⁻ y in D, ν.restrict D (Prod.mk y ⁻¹' {p | dist p.1 p.2 ≤ t}) ∂μ =
      ν (closedBall x t) * μ D := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
    have hpre : Prod.mk y ⁻¹' {p : X × X | dist p.1 p.2 ≤ t} = closedBall y t := by
      ext z; simp [dist_comm]
    simp only [hpre]
    rw [restrict_eq_self _ (hsub y hy), hν y hy]
  have h₂ : ∫⁻ z in D, μ.restrict D ((fun y ↦ (y, z)) ⁻¹' {p | dist p.1 p.2 ≤ t}) ∂ν =
      μ (closedBall x t) * ν D := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun measurableSet_closedBall fun z hz ↦ ?_
    have hpre : (fun y ↦ (y, z)) ⁻¹' {p : X × X | dist p.1 p.2 ≤ t} = closedBall z t := by
      ext y; simp
    simp only [hpre]
    rw [restrict_eq_self _ (hsub z hz), hμ z hz]
  rw [h₁, h₂] at h
  rw [mul_comm, ← h, mul_comm]

/-- **Uniform measures on an ultrametric ball are proportional.** Let `D = closedBall x r`,
and let `μ` and `ν` be finite on `D`. If, for each of them, the closed balls with centre in `D` and
the same positive radius `t ≤ r` have the same measure, then `ν D • μ = μ D • ν` on `D`. -/
theorem smul_restrict_closedBall_eq_of_isUltrametricDist
    (hμr : μ (closedBall x r) ≠ ∞) (hνr : ν (closedBall x r) ≠ ∞)
    (hμ : ∀ y ∈ closedBall x r, ∀ t, 0 < t → t ≤ r → μ (closedBall y t) = μ (closedBall x t))
    (hν : ∀ y ∈ closedBall x r, ∀ t, 0 < t → t ≤ r → ν (closedBall y t) = ν (closedBall x t)) :
    ν (closedBall x r) • μ.restrict (closedBall x r) =
      μ (closedBall x r) • ν.restrict (closedBall x r) := by
  set D := closedBall x r with hD
  -- the two measures agree on the closed balls with centre in `D` and radius at most `r`
  have hball (y) (hy : y ∈ D) (t) (ht : 0 < t) (htr : t ≤ r) :
      ν D * μ (closedBall y t) = μ D * ν (closedBall y t) := by
    rw [hμ y hy t ht htr, hν y hy t ht htr]
    exact measure_closedBall_mul_eq hμr hνr htr (fun z hz ↦ hμ z hz t ht htr)
      fun z hz ↦ hν z hz t ht htr
  have : IsFiniteMeasure (ν D • μ.restrict D) :=
    ⟨by simpa using ENNReal.mul_lt_top hνr.lt_top hμr.lt_top⟩
  refine ext_of_generate_finite _
    (BorelSpace.measurable_eq.trans IsUltrametricDist.borel_eq_generateFrom_closedBall)
    IsUltrametricDist.isPiSystem_closedBall ?_ (by simp [mul_comm])
  rintro _ ⟨y, t, ht, rfl⟩
  simp only [smul_apply, smul_eq_mul, restrict_apply measurableSet_closedBall]
  -- the intersection of a closed ball with `D` is empty or a closed ball with centre in `D`
  by_cases hy : y ∈ D
  · have hinter : closedBall y t ∩ D = closedBall y (min t r) := by
      rw [hD, IsUltrametricDist.closedBall_eq_of_mem hy]
      ext z
      simp [mem_closedBall, le_min_iff]
    rw [hinter]
    rcases lt_or_ge 0 r with hr | hr
    · exact hball y hy _ (lt_min ht hr) (min_le_right t r)
    · rw [min_eq_right (hr.trans ht.le), ← IsUltrametricDist.closedBall_eq_of_mem hy, mul_comm]
  rcases IsUltrametricDist.closedBall_subset_trichotomy (x := y) (y := x) (r := t) (s := r)
    with h | h | h
  · exact absurd (h (mem_closedBall_self ht.le)) hy
  · rw [inter_eq_right.2 h, mul_comm]
  · simp [show closedBall y t ∩ D = ∅ from h.inter_eq]

end MeasureTheory.Measure
