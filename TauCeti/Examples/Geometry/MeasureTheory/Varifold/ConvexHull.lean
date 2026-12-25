/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.MeasureTheory.Varifold.Circle
public import TauCeti.Geometry.MeasureTheory.Varifold.ConvexHull
public import TauCeti.Geometry.MeasureTheory.Varifold.LineVarifold
public import TauCeti.Geometry.MeasureTheory.Varifold.Rectifiable.IsRectifiable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Examples.Geometry.MeasureTheory.Varifold.Weight
import TauCeti.MeasureTheory.Function.AreaFormula.Circle
import TauCeti.MeasureTheory.Measure.Support

/-!
# Checks for the convex hull property of stationary varifolds

Let `V` be a varifold of dimension `k ≥ 1` with compact support, stationary off a compact set `K`:
its total first variation `‖δV‖(E ∖ K)` is `0`. By `Euclidean.support_weight_subset_convexHull` the
support of its weight lies in the convex hull of `K`. This file checks the hypothesis and the
conclusion on three varifolds.

* *A segment* `[a - u, a + u]`, `u` a unit vector, with its own direction
  (`TauCeti.Examples.VarifoldConvexHull.segmentVarifold`), is stationary off its two endpoints
  (`firstVariationMass_segmentVarifold_compl`), and the convex hull property gives back that it
  lies in the segment they span (`support_weight_segmentVarifold_subset`).
* *The unit circle* of the plane is stationary off the closed unit disc
  (`firstVariationMass_circleVarifold_compl_closedBall`), which contains it. It does not lie in the
  convex hull `{0}` of its centre (`not_support_weight_circleVarifold_subset`), and it is not
  stationary off its centre (`firstVariationMass_circleVarifold_compl_zero_ne_zero`).
* *A point mass* `δ_{(x, P)}` is stationary off `{x}` (`firstVariationMass_dirac_compl`), and its
  support `{x}` is the convex hull of `{x}` (`support_weight_dirac_eq_convexHull`). For `k ≥ 1` it
  is not rectifiable (`not_isRectifiable_dirac`), so the convex hull property for rectifiable
  varifolds does not apply to it, and it is not stationary in the whole space
  (`not_isStationary_dirac`).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §19.
-/

open MeasureTheory Set TopologicalSpace Metric Euclidean
open scoped Distributions RealInnerProductSpace

public noncomputable section

namespace TauCeti.Examples.VarifoldConvexHull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

/-! ### A segment -/

/-- The varifold of the segment `[a - u, a + u]`, parametrized by Lebesgue measure on `[-1, 1]`,
with the line spanned by `u` at every point. -/
def segmentVarifold (a u : E) (hu : u ≠ 0) : Measure ((⊤ : Opens E) × grassmannian ℝ E 1) :=
  (volume.restrict (Icc (-1 : ℝ) 1)).map (lineVarifoldParam a u (grassmannian.spanLine ℝ u hu))

/-- The segment varifold has finite mass. -/
instance isFiniteMeasure_segmentVarifold (a u : E) (hu : u ≠ 0) :
    IsFiniteMeasure (segmentVarifold a u hu) := by
  rw [segmentVarifold]
  infer_instance

/-- **The segment is stationary off its endpoints.** The first variation of the segment at `X` is
`⟪u, X(a + u)⟫ - ⟪u, X(a - u)⟫`, which is `0` when `X` vanishes at the endpoints. -/
theorem firstVariationMass_segmentVarifold_compl (a : E) {u : E} (hu : u ≠ 0) (h1 : ‖u‖ = 1) :
    firstVariationMass (segmentVarifold a u hu) {a - u, a + u}ᶜ = 0 := by
  refine nonpos_iff_eq_zero.1 (firstVariationMass_le_iff.2 fun X hXU _ ↦ ?_)
  have hX (y : E) (hy : y ∈ ({a - u, a + u} : Set E)) : X y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hXU h hy
  have hXd : Differentiable ℝ (X : E → E) := X.contDiff.differentiable one_ne_zero
  -- Along the segment, the tangential divergence is the derivative of `t ↦ ⟪u, X(a + t u)⟫`.
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ⟪u, X (a + t • u)⟫)
      ⟪u, fderiv ℝ X (a + t • u) u⟫ t := by
    have hl : HasDerivAt (fun t : ℝ ↦ a + t • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add a
    exact (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t
      ((hXd _).hasFDerivAt.comp_hasDerivAt t hl)
  have hcont : Continuous fun t : ℝ ↦ ⟪u, fderiv ℝ X (a + t • u) u⟫ :=
    continuous_const.inner (((X.contDiff.continuous_fderiv one_ne_zero).comp
      (by fun_prop)).clm_apply continuous_const)
  have hm := (integrable_tangentialDivergence (V := segmentVarifold a u hu) X).aestronglyMeasurable
  rw [segmentVarifold] at hm
  rw [firstVariation_apply, segmentVarifold,
    integral_map (continuous_lineVarifoldParam a u _).aemeasurable hm]
  simp only [lineVarifoldParam_apply, tangentialDivergence_spanLine _ _ hu h1]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hcont.intervalIntegrable _ _),
    one_smul, neg_one_smul, ← sub_eq_add_neg, hX _ (by simp), hX _ (by simp)]
  simp

/-- The support of the weight of the segment varifold is compact. -/
theorem isCompact_support_weight_segmentVarifold (a u : E) (hu : u ≠ 0) :
    IsCompact (weight (segmentVarifold a u hu)).support := by
  have hc : IsCompact ((fun t : ℝ ↦ a + t • u) '' Icc (-1) 1) :=
    isCompact_Icc.image (by fun_prop)
  refine hc.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed hc.isClosed ?_)
  rw [segmentVarifold, weight_map_lineVarifoldParam]
  refine (ae_map_iff (by fun_prop) hc.measurableSet).2 ?_
  exact (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ mem_image_of_mem _ ht

/-- The convex hull property for the segment varifold: it lies in the segment spanned by its
endpoints. -/
theorem support_weight_segmentVarifold_subset (a : E) {u : E} (hu : u ≠ 0) (h1 : ‖u‖ = 1) :
    (weight (segmentVarifold a u hu)).support ⊆ segment ℝ (a - u) (a + u) := by
  rw [← convexHull_pair]
  exact support_weight_subset_convexHull one_ne_zero (toFinite _).isCompact
    (firstVariationMass_segmentVarifold_compl a hu h1)
    (isCompact_support_weight_segmentVarifold a u hu) fun _ _ ↦ Or.inl (mem_univ _)

/-! ### The unit circle -/

open CircleVarifold

/-- The weight of the circle varifold is supported in the unit circle. -/
theorem support_weight_circleVarifold_subset :
    (weight circleVarifold).support ⊆ sphere (0 : ℂ) 1 := by
  refine Measure.support_subset_of_isClosed isClosed_sphere ?_
  rw [weight_circleVarifold]
  exact ae_restrict_mem isClosed_sphere.measurableSet

/-- The unit circle is stationary off the closed unit disc. -/
theorem firstVariationMass_circleVarifold_compl_closedBall :
    firstVariationMass circleVarifold (closedBall (0 : ℂ) 1)ᶜ = 0 := by
  refine firstVariationMass_eq_zero_of_weight_eq_zero ?_
  rw [weight_circleVarifold, Measure.restrict_apply isClosed_closedBall.measurableSet.compl,
    (disjoint_compl_left.mono_right sphere_subset_closedBall).inter_eq, measure_empty]

/-- **The unit circle does not lie in the convex hull of its centre**, which is `{0}`. -/
theorem not_support_weight_circleVarifold_subset :
    ¬(weight circleVarifold).support ⊆ convexHull ℝ {0} := by
  intro hsub
  rw [convexHull_singleton] at hsub
  have hempty : (weight circleVarifold).support = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ by
      have h1 := support_weight_circleVarifold_subset hx
      rw [hsub hx] at h1
      simp at h1
  -- But the circle has length `2π`.
  have hzero := Measure.support_eq_empty_iff.1 hempty
  rw [weight_circleVarifold, Measure.restrict_eq_zero, Complex.euclideanHausdorffMeasure_sphere,
    ENNReal.ofReal_eq_zero] at hzero
  linarith [Real.pi_pos]

/-- **The unit circle is not stationary off its centre**: otherwise it would lie in the convex hull
of its centre. -/
theorem firstVariationMass_circleVarifold_compl_zero_ne_zero :
    firstVariationMass circleVarifold {0}ᶜ ≠ 0 := fun h ↦
  not_support_weight_circleVarifold_subset <| support_weight_subset_convexHull one_ne_zero
    isCompact_singleton h ((isCompact_sphere 0 1).of_isClosed_subset Measure.isClosed_support
      support_weight_circleVarifold_subset) fun _ _ ↦ Or.inl (mem_univ _)

/-! ### Point masses -/

/-- A point mass `δ_{(x, P)}` is stationary off `{x}`. -/
theorem firstVariationMass_dirac_compl (p : (⊤ : Opens E) × grassmannian ℝ E k) :
    firstVariationMass (Measure.dirac p) {(p.1 : E)}ᶜ = 0 :=
  firstVariationMass_eq_zero_of_weight_eq_zero <| by simp

/-- The support `{x}` of a point mass `δ_{(x, P)}` is the convex hull of `{x}`. -/
theorem support_weight_dirac_eq_convexHull (p : (⊤ : Opens E) × grassmannian ℝ E k) :
    (weight (Measure.dirac p)).support = convexHull ℝ {(p.1 : E)} := by
  rw [convexHull_singleton, VarifoldWeight.support_weight_dirac]

/-- For `k ≥ 1`, a point mass `δ_{(x, P)}` is not rectifiable. -/
theorem not_isRectifiable_dirac (hk : k ≠ 0) (p : (⊤ : Opens E) × grassmannian ℝ E k) :
    ¬IsRectifiable (Measure.dirac p) := fun h ↦ by
  have h₀ : μHE[k] {(p.1 : E)} = 0 :=
    (Measure.euclideanHausdorffMeasure_zero_or_top (Nat.pos_of_ne_zero hk) _).resolve_right
      (by simp)
  simpa using h.weight_absolutelyContinuous h₀

/-- For `k ≥ 1`, a point mass `δ_{(x, P)}` is not stationary in the whole space. -/
theorem not_isStationary_dirac (hk : k ≠ 0) (p : (⊤ : Opens E) × grassmannian ℝ E k) :
    ¬IsStationary (Measure.dirac p) := fun h ↦
  Measure.dirac_ne_zero <| h.eq_zero_of_isCompact_support_weight hk
    (isCompact_singleton.of_isClosed_subset Measure.isClosed_support
      (VarifoldWeight.support_weight_dirac p).subset) fun _ _ ↦ mem_univ _

end TauCeti.Examples.VarifoldConvexHull
