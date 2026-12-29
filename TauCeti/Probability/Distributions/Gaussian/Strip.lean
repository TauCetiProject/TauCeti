/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Analysis.Convex.Strip
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian measure and the centered inradius

A centered strip of half-width `w ≥ 0` has standard Gaussian measure `2 Φ(w) - 1`, and its
complement has measure `2 - 2 Φ(w)`.
Its Gaussian outer Minkowski content is twice the standard normal density at `w`.
For a nonzero functional `f`, the dilate by `t ≥ 0` of the strip `|f x| ≤ 1` has the measure of
a centered strip of half-width `t / ‖f‖`.
Every nonempty proper symmetric convex set admits an enclosing strip whose half-width
is its distance from zero to the complement. Consequently its Gaussian measure is at most
`2 Φ(w) - 1` at that radius. In particular a proper symmetric convex set with at least the mass of
a strip of half-width `a` has centered inradius at least `a`. If the set is also closed and
has exactly the mass of a strip of positive half-width, its distance from zero to the
complement is the radius of its largest centered ball.

These estimates reduce comparisons between Gaussian width and perimeter to sets enclosed
between two parallel supporting hyperplanes. Convex sets may be unbounded or have empty
interior, and only the statement about the largest ball needs them to be closed.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 3.
-/

public section

open Set Metric MeasureTheory ProbabilityTheory
open scoped Pointwise RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace TauCeti.Probability

/-- A centered strip with unit normal and nonnegative half-width `w` has Gaussian mass
`2 Φ(w) - 1`, including the zero-width case. -/
theorem measureReal_stdGaussian_setOf_abs_inner_le {ν : E} (hν : ‖ν‖ = 1)
    {w : ℝ} (hw : 0 ≤ w) :
    (stdGaussian E).real {x | |⟪x, ν⟫| ≤ w} = 2 * cdf (gaussianReal 0 1) w - 1 := by
  rw [← (gaussianReal 0 1).cdf_map_abs_of_isNegInvariant hw,
    Measure.cdf_map _ _ (by fun_prop), ← map_inner_stdGaussian_of_norm_eq_one hν,
    map_measureReal_apply (by fun_prop)
      (measurableSet_Iic.preimage continuous_abs.measurable)]
  simp only [← Iic_def, preimage_ofPred_eq]

/-- Outside a centered strip with unit normal and nonnegative half-width `M`, the standard
Gaussian mass is `2 - 2 Φ(M)`. -/
theorem measureReal_stdGaussian_setOf_lt_abs_inner {ν : E} (hν : ‖ν‖ = 1) {M : ℝ}
    (hM : 0 ≤ M) :
    (stdGaussian E).real {x | M < |⟪x, ν⟫|} = 2 - 2 * cdf (gaussianReal 0 1) M := by
  rw [show {x : E | M < |⟪x, ν⟫|} = {x | |⟪x, ν⟫| ≤ M}ᶜ by ext; simp,
    measureReal_compl (measurableSet_le (by fun_prop) (by fun_prop)), probReal_univ,
    measureReal_stdGaussian_setOf_abs_inner_le hν hM]
  ring

/-- Gaussian mass of a nonnegative dilate of the strip cut out by a nonzero functional.
For positive `t` its half-width is `t / ‖f‖`. At zero the dilate has measure zero. -/
theorem measureReal_stdGaussian_smul_setOf_abs_le {f : StrongDual ℝ E} (hf : f ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real (t • {x | |f x| ≤ 1}) =
      2 * cdf (gaussianReal 0 1) (t / ‖f‖) - 1 := by
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have hv : ‖v‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ _
  have hn := norm_pos_iff.mpr hf
  have hu : ‖‖f‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hv, inv_mul_cancel₀ hn.ne']
  rw [← measureReal_stdGaussian_setOf_abs_inner_le hu (div_nonneg ht hn.le)]
  rcases ht.eq_or_lt with rfl | ht
  · have hz := measureReal_stdGaussian_setOf_abs_inner_le hu (le_refl (0 : ℝ))
    rw [cdf_gaussianReal_self 0 one_ne_zero] at hz
    norm_num only at hz
    rw [zero_div, hz]
    refine measureReal_mono_null ?_ hz
    rintro _ ⟨x, _, rfl⟩
    simp
  congr 1
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_ofPred, mem_ofPred]
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ht),
    inv_mul_le_iff₀ ht, mul_one]
  rw [real_inner_smul_right, real_inner_comm v,
    InnerProductSpace.toDual_symm_apply, abs_mul, abs_of_pos (inv_pos.mpr hn),
    inv_mul_eq_div, div_le_div_iff_of_pos_right hn]

/-- The outer Gaussian Minkowski content of a strip of half-width `w` is twice the
normal density at `w`, including the two-sided neighborhood of a hyperplane at `w = 0`. -/
theorem hasDerivWithinAt_measureReal_stdGaussian_cthickening_setOf_abs_inner_le
    {ν : E} (hν : ‖ν‖ = 1) {w : ℝ} (hw : 0 ≤ w) :
    HasDerivWithinAt
      (fun r ↦ (stdGaussian E).real (cthickening r {x | |⟪x, ν⟫| ≤ w}))
      (2 * gaussianPDFReal 0 1 w) (Ici 0) 0 := by
  have hd := ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).comp_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).const_add w) (add_zero w).symm).const_mul 2
  have heq (r : ℝ) (hr : 0 ≤ r) :
      (stdGaussian E).real (cthickening r {x | |⟪x, ν⟫| ≤ w}) =
        2 * cdf (gaussianReal 0 1) (w + r) - 1 := by
    rw [cthickening_setOf_abs_inner_le hν hw hr,
      measureReal_stdGaussian_setOf_abs_inner_le hν (add_nonneg hw hr)]
  simpa only [mul_one, Function.comp_def] using
    (hd.sub_const 1).hasDerivWithinAt.congr (s := Ici 0) heq (heq 0 le_rfl)

end TauCeti.Probability

namespace Convex

open TauCeti.Probability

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
theorem le_infDist_compl_of_two_mul_cdf_sub_one_le_measureReal_stdGaussian {C : Set E}
    (hC : Convex ℝ C) (hneg : ∀ x ∈ C, -x ∈ C) (hproper : C ≠ univ) {a : ℝ}
    (ha : 2 * cdf (gaussianReal 0 1) a - 1 ≤ (stdGaussian E).real C) :
    a ≤ infDist (0 : E) Cᶜ := by
  apply (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.1
  linarith [hC.measureReal_stdGaussian_le_two_mul_cdf_infDist_compl_sub_one hneg hproper]

/-- For a closed symmetric convex set with the Gaussian mass of a centered strip of positive
half-width `a`, the distance from zero to the complement is at least `a` and is the radius of
the largest centered closed ball in the set. -/
theorem le_infDist_compl_and_isGreatest_of_measureReal_stdGaussian_eq {C : Set E}
    (hC : Convex ℝ C) (hc : IsClosed C) (hneg : ∀ x ∈ C, -x ∈ C) {a : ℝ} (ha : 0 < a)
    (hm : (stdGaussian E).real C = 2 * cdf (gaussianReal 0 1) a - 1) :
    a ≤ infDist (0 : E) Cᶜ ∧
      IsGreatest {r : ℝ | closedBall (0 : E) r ⊆ C} (infDist (0 : E) Cᶜ) := by
  have hproper : C ≠ univ := by
    rintro rfl
    rw [probReal_univ] at hm
    linarith [cdf_gaussianReal_lt_one 0 one_ne_zero a]
  have haw :=
    hC.le_infDist_compl_of_two_mul_cdf_sub_one_le_measureReal_stdGaussian hneg hproper hm.ge
  have h0 : (0 : E) ∈ C := ball_infDist_compl_subset (mem_ball_self (ha.trans_le haw))
  refine ⟨haw, (closedBall_infDist_compl_subset_closure h0).trans hc.closure_eq.subset,
    fun r hr ↦ (le_infDist (nonempty_compl.mpr hproper)).2 fun y hy ↦ ?_⟩
  exact le_of_not_gt fun h ↦ hy (hr (mem_closedBall'.2 h.le))

end Convex
