/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Euclidean.PerpBisector

/-!
# Weighted equidistant sets are null

Let `V` be a finite-dimensional real inner product space, let `u ≠ v` be two points of `V`, and
let `a` and `b` be real numbers that are not both zero. The set
`{y | b * dist y u ^ 2 = a * dist y v ^ 2}` is null for every additive Haar measure on `V`.

* If `a = b`, then `a ≠ 0` and the set is the perpendicular bisector of `u` and `v`, a proper
  affine subspace.
* If `a ≠ b`, then the set is contained in a sphere about the point
  `m = (b - a)⁻¹ • (b • u - a • v)`: for each point `y` of the set, `dist y m ^ 2` is the constant
  `(a * ‖m - v‖ ^ 2 - b * ‖m - u‖ ^ 2) / (b - a)`. The sphere can have radius zero.

In the upper half-space model of hyperbolic space, the set of points at equal hyperbolic distance
from two points has this form, with the two heights as weights.

## Main statements

* `MeasureTheory.Measure.addHaar_setOfPred_mul_dist_sq_eq_mul_dist_sq`: the set
  `{y | b * dist y u ^ 2 = a * dist y v ^ 2}` is null for every additive Haar measure, when
  `u ≠ v` and `a ≠ 0 ∨ b ≠ 0`.
-/

public section

open Metric Set
open scoped RealInnerProductSpace

namespace MeasureTheory.Measure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Weighted equidistant sets are null.** For distinct points `u` and `v` of a
finite-dimensional real inner product space and real weights `a` and `b` that are not both zero,
the set `{y | b * dist y u ^ 2 = a * dist y v ^ 2}` is null for every additive Haar measure. It is
a hyperplane if `a = b`, and it is contained in a sphere if `a ≠ b`. -/
theorem addHaar_setOfPred_mul_dist_sq_eq_mul_dist_sq (μ : Measure V) [μ.IsAddHaarMeasure]
    {u v : V} (huv : u ≠ v) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    μ {y | b * dist y u ^ 2 = a * dist y v ^ 2} = 0 := by
  have : Nontrivial V := nontrivial_of_ne u v huv
  rcases eq_or_ne a b with rfl | hne
  · -- Equal weights: the set is the perpendicular bisector of `u` and `v`.
    have ha : a ≠ 0 := hab.elim id id
    refine measure_mono_null (fun y hy ↦ ?_)
      (addHaar_affineSubspace μ (AffineSubspace.perpBisector u v) (by simpa using huv))
    rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq]
    rw [Set.mem_ofPred_eq] at hy
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (mul_left_cancel₀ ha hy)
  · -- Distinct weights: the set lies in a sphere about `m`.
    set m : V := (b - a)⁻¹ • (b • u - a • v)
    have hm : b • (m - u) - a • (m - v) = 0 := by
      rw [smul_sub, smul_sub, sub_sub_sub_comm, ← sub_smul,
        smul_inv_smul₀ (sub_ne_zero.2 hne.symm), sub_self]
    refine measure_mono_null (fun y hy ↦ ?_)
      (addHaar_sphere μ m √((a * ‖m - v‖ ^ 2 - b * ‖m - u‖ ^ 2) / (b - a)))
    have hy : b * ‖y - u‖ ^ 2 = a * ‖y - v‖ ^ 2 := by
      simpa only [Set.mem_ofPred_eq, dist_eq_norm] using hy
    have h1 := norm_add_sq_real (y - m) (m - u)
    have h2 := norm_add_sq_real (y - m) (m - v)
    rw [sub_add_sub_cancel] at h1 h2
    have hin : ⟪y - m, b • (m - u) - a • (m - v)⟫ = 0 := by rw [hm, inner_zero_right]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right] at hin
    have hX : ‖y - m‖ ^ 2 = (a * ‖m - v‖ ^ 2 - b * ‖m - u‖ ^ 2) / (b - a) := by
      rw [eq_div_iff (sub_ne_zero.2 hne.symm)]
      linear_combination hy - b * h1 + a * h2 - 2 * hin
    rw [mem_sphere, ← hX, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

end MeasureTheory.Measure
