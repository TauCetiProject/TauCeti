/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.MeasureTheory.Varifold.Circle
public import TauCeti.Geometry.MeasureTheory.Varifold.ConvexHull
public import TauCeti.Geometry.MeasureTheory.Varifold.LineVarifold
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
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
  lies in the segment they span (`support_weight_segmentVarifold_subset_segment`).
* *The unit circle* of the plane is stationary off the closed unit disc
  (`firstVariationMass_circleVarifold_compl_closedBall`), which contains it. It does not lie in the
  convex hull `{0}` of its centre (`not_support_weight_circleVarifold_subset_convexHull`), and it is
  not stationary off its centre (`firstVariationMass_circleVarifold_compl_zero_ne_zero`), which is
  computed from its first variation and not from the convex hull property.
* *A point mass* `δ_{(x, P)}` is stationary off `{x}` (`firstVariationMass_dirac_compl`), and its
  support `{x}` is the convex hull of `{x}` (`support_weight_dirac_eq_convexHull`). For `k ≥ 1` it
  is not rectifiable (`TauCeti.Examples.VarifoldRectifiable.not_isRectifiable_dirac`), so the convex
  hull property for rectifiable varifolds does not apply to it, and it is not stationary in the
  whole space (`not_isStationary_dirac`).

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

/-- The image of Lebesgue measure on `[-1, 1]` under `t ↦ a + t u`, with the line spanned by `u` at
every point. When `‖u‖ = 1` this is the varifold of the segment `[a - u, a + u]`. In general its
weight is `‖u‖⁻¹` times the length measure on that segment. -/
def segmentVarifold (a u : E) (hu : u ≠ 0) : Measure ((⊤ : Opens E) × grassmannian ℝ E 1) :=
  (volume.restrict (Icc (-1 : ℝ) 1)).map (lineVarifoldParam a u (grassmannian.spanLine ℝ u hu))

omit [BorelSpace E] in
/-- The defining formula of `segmentVarifold`. -/
theorem segmentVarifold_def (a u : E) (hu : u ≠ 0) :
    segmentVarifold a u hu = (volume.restrict (Icc (-1 : ℝ) 1)).map
      (lineVarifoldParam a u (grassmannian.spanLine ℝ u hu)) := by
  rw [segmentVarifold]

/-- The weight of the segment varifold is Lebesgue measure on `[-1, 1]` transported to the
segment. -/
@[simp]
theorem weight_segmentVarifold (a u : E) (hu : u ≠ 0) :
    weight (segmentVarifold a u hu) =
      (volume.restrict (Icc (-1 : ℝ) 1)).map fun t ↦ a + t • u := by
  rw [segmentVarifold_def, weight_map_lineVarifoldParam]

/-- The segment varifold has finite mass. -/
instance isFiniteMeasure_segmentVarifold (a u : E) (hu : u ≠ 0) :
    IsFiniteMeasure (segmentVarifold a u hu) := by
  rw [segmentVarifold_def]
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
  rw [segmentVarifold_def] at hm
  rw [firstVariation_apply, segmentVarifold_def,
    integral_map (continuous_lineVarifoldParam a u _).aemeasurable hm]
  simp only [lineVarifoldParam_apply, tangentialDivergence_spanLine _ _ hu h1]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hcont.intervalIntegrable _ _),
    one_smul, neg_one_smul, ← sub_eq_add_neg, hX _ (by simp), hX _ (by simp)]
  simp

/-- The support of the weight of the segment varifold is compact. -/
theorem isCompact_support_weight_segmentVarifold (a u : E) (hu : u ≠ 0) :
    IsCompact (weight (segmentVarifold a u hu)).support := by
  rw [weight_segmentVarifold]
  exact Measure.isCompact_support_map _ Measure.support_mem_ae
    (isCompact_Icc.of_isClosed_subset Measure.isClosed_support
      (Measure.support_subset_of_isClosed isClosed_Icc (ae_restrict_mem measurableSet_Icc)))
    (by fun_prop)

/-- The convex hull property for the segment varifold: it lies in the segment spanned by its
endpoints. -/
theorem support_weight_segmentVarifold_subset_segment (a : E) {u : E} (hu : u ≠ 0) (h1 : ‖u‖ = 1) :
    (weight (segmentVarifold a u hu)).support ⊆ segment ℝ (a - u) (a + u) := by
  rw [← convexHull_pair]
  exact support_weight_subset_convexHull one_ne_zero (toFinite _).isCompact
    (firstVariationMass_segmentVarifold_compl a hu h1)
    (isCompact_support_weight_segmentVarifold a u hu) fun _ _ ↦ Or.inl (by simp)

/-! ### The unit circle -/

open CircleVarifold

/-- The weight of the circle varifold is supported in the unit circle. -/
theorem support_weight_circleVarifold_subset_sphere :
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
theorem not_support_weight_circleVarifold_subset_convexHull :
    ¬(weight circleVarifold).support ⊆ convexHull ℝ {0} := by
  intro hsub
  rw [convexHull_singleton] at hsub
  have hempty : (weight circleVarifold).support = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ by
      have h1 := support_weight_circleVarifold_subset_sphere hx
      rw [mem_singleton_iff.1 (hsub hx)] at h1
      simp at h1
  -- But the circle has length `2π`.
  have hzero := Measure.support_eq_empty_iff.1 hempty
  rw [weight_circleVarifold, Measure.restrict_eq_zero, Complex.euclideanHausdorffMeasure_sphere,
    ENNReal.ofReal_eq_zero] at hzero
  linarith [Real.pi_pos]

/-- **The unit circle is not stationary off its centre**: a field `X` that vanishes near the centre
and is `X(y) = y` on the circle has `δV(X) = 2π`. -/
theorem firstVariationMass_circleVarifold_compl_zero_ne_zero :
    firstVariationMass circleVarifold {0}ᶜ ≠ 0 := by
  intro h
  obtain ⟨χ, hχ1, hχ0⟩ := TestFunction.exists_eventually_eq_one_tsupport_subset (𝕜 := ℝ) (n := 1)
    (Ω := (⊤ : Opens ℂ)) (W := {0}ᶜ) (isCompact_sphere (0 : ℂ) 1)
    (isOpen_compl_singleton.mem_nhdsSet.2 (by simp)) (by simp)
  set X := smulTestField (b := fun y : ℂ ↦ y) contDiff_id.contDiffOn χ with hX
  have hX0 : tsupport X ⊆ {0}ᶜ := by
    rw [hX, coe_smulTestField]
    exact (tsupport_smul_subset_left _ _).trans hχ0
  have hint (θ : ℝ) : ⟪circleMap 0 1 θ, X (circleMap 0 1 θ)⟫ = 1 := by
    have hθ : χ (circleMap 0 1 θ) = 1 :=
      hχ1.self_of_nhdsSet _ (circleMap_mem_sphere 0 zero_le_one θ)
    simp [hX, hθ]
  have hzero := firstVariation_eq_zero_of_firstVariationMass_eq_zero h hX0
  simp only [firstVariation_circleVarifold_apply, hint] at hzero
  simp [Real.pi_pos.le, Real.pi_ne_zero] at hzero

/-! ### Point masses -/

/-- A point mass `δ_{(x, P)}` is stationary off `{x}`. -/
theorem firstVariationMass_dirac_compl (p : (⊤ : Opens E) × grassmannian ℝ E k) :
    firstVariationMass (Measure.dirac p) {(p.1 : E)}ᶜ = 0 :=
  firstVariationMass_eq_zero_of_weight_eq_zero <| by simp

/-- The support `{x}` of a point mass `δ_{(x, P)}` is the convex hull of `{x}`. -/
theorem support_weight_dirac_eq_convexHull (p : (⊤ : Opens E) × grassmannian ℝ E k) :
    (weight (Measure.dirac p)).support = convexHull ℝ {(p.1 : E)} := by
  rw [convexHull_singleton, VarifoldWeight.support_weight_dirac]

/-- For `k ≥ 1`, a point mass `δ_{(x, P)}` is not stationary in the whole space. -/
theorem not_isStationary_dirac (hk : k ≠ 0) (p : (⊤ : Opens E) × grassmannian ℝ E k) :
    ¬IsStationary (Measure.dirac p) := fun h ↦
  Measure.dirac_ne_zero <| h.eq_zero_of_isCompact_support_weight hk
    (isCompact_singleton.of_isClosed_subset Measure.isClosed_support
      (VarifoldWeight.support_weight_dirac p).subset) fun _ _ ↦ by simp

end TauCeti.Examples.VarifoldConvexHull
