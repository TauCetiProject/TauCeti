/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Analysis.Convex.Strip

/-!
# Gaussian measure and the centered inradius

A centered strip of half-width `w ≥ 0` has standard Gaussian measure `2 Φ(w) - 1`.
Every nonempty proper symmetric convex set admits an enclosing strip whose half-width
is its distance from zero to the complement. Consequently its Gaussian measure is at most
`2 Φ(w) - 1` at that radius. In particular a symmetric convex set with at least the mass of
a strip of half-width `a` has centered inradius at least `a`.

These estimates reduce comparisons between Gaussian width and perimeter to sets enclosed
between two parallel supporting hyperplanes. Convex sets may be unbounded or have empty
interior, and need not be closed.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 3.
-/

public section

open Set Metric MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A centered strip with unit normal and nonnegative half-width `w` has Gaussian mass
`2 Φ(w) - 1`, including the zero-width case. -/
theorem measureReal_stdGaussian_setOf_abs_inner_le {ν : E} (hν : ‖ν‖ = 1)
    {w : ℝ} (hw : 0 ≤ w) :
    (stdGaussian E).real {x | |⟪x, ν⟫| ≤ w} = 2 * cdf (gaussianReal 0 1) w - 1 := by
  have hset : {x : E | |⟪x, ν⟫| ≤ w} =
      {x | ⟪x, ν⟫ ≤ w} \ {x | ⟪x, ν⟫ < -w} := by
    ext x
    simp only [mem_ofPred_eq, mem_sdiff, not_lt, abs_le]
    tauto
  rw [hset, measureReal_sdiff (by intro x hx; dsimp at hx ⊢; linarith)
    (measurableSet_lt (by fun_prop) measurable_const),
    measureReal_stdGaussian_setOf_inner_le hν,
    measureReal_stdGaussian_setOf_inner_lt hν, cdf_gaussianReal_zero_one_neg]
  ring

/-- The Gaussian measure of a proper symmetric convex set is at most the measure of a
centered strip whose half-width is its distance from zero to the complement. -/
theorem measureReal_stdGaussian_le_two_mul_cdf_infDist_compl_sub_one {C : Set E}
    (hC : Convex ℝ C) (hneg : ∀ x ∈ C, -x ∈ C) (hproper : C ≠ univ) :
    (stdGaussian E).real C ≤
      2 * cdf (gaussianReal 0 1) (infDist (0 : E) Cᶜ) - 1 := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · rw [compl_empty, infDist_zero_of_mem (mem_univ (0 : E)),
      cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  obtain ⟨ν, hν, hstrip⟩ :=
    hC.exists_norm_eq_one_forall_abs_inner_le_infDist_compl hne hneg hproper
  exact (measureReal_mono (fun x hx ↦ hstrip x hx)).trans_eq
    (measureReal_stdGaussian_setOf_abs_inner_le hν infDist_nonneg)

/-- A proper symmetric convex set with at least the Gaussian mass of a centered strip of
half-width `a` has centered inradius at least `a`. -/
theorem le_infDist_compl_of_two_mul_cdf_le_measureReal_stdGaussian {C : Set E}
    (hC : Convex ℝ C) (hneg : ∀ x ∈ C, -x ∈ C) (hproper : C ≠ univ) {a : ℝ}
    (ha : 2 * cdf (gaussianReal 0 1) a - 1 ≤ (stdGaussian E).real C) :
    a ≤ infDist (0 : E) Cᶜ := by
  apply (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.1
  linarith [measureReal_stdGaussian_le_two_mul_cdf_infDist_compl_sub_one hC hneg hproper]

end TauCeti.Probability
