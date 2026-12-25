/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
public import TauCeti.Geometry.Manifold.Complex.Orientation.Determinant

import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Complex.Beltrami.CoordinateChange
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.Comparison
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Chart.SelfModel
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Dilatation of maps between Riemann surfaces

At a differentiable point, holomorphic chart changes multiply the two Wirtinger coefficients
of the real derivative by factors of equal nonzero norm. Thus the norm of their ratio is the
same in every pair of holomorphic charts, with division by zero giving zero. For a `C¹` map,
a fixed pair of charts gives continuity where the complex-linear coefficient is nonzero. If
the map preserves orientation everywhere and the source is nonempty and compact, the norm
attains a maximum `m < 1` and the greatest pointwise dilatation is `(1 + m) / (1 - m)`.

## Main declarations

* `Function.beltramiNorm_eq_of_mem_maximalAtlas` computes the norm in any two holomorphic charts.
* `Function.continuousAt_beltramiNorm` and `Function.continuous_beltramiNorm` give pointwise and
  global continuity where the complex-linear coefficient is nonzero.
* `Function.beltramiNorm_eq_norm_beltramiCoeff` and
  `Function.pointwiseDilatation_eq_norm_div_minimalStretch` identify the quantities at an
  orientation-preserving point with the corresponding quantities of the real derivative.
* `Function.pointwiseDilatation_eq_innerDistortion` identifies the pointwise dilatation with the
  inner distortion of the real derivative at an orientation-preserving point.
* `Function.pointwiseDilatation_eq_one_iff` characterizes when an orientation-preserving point has
  dilatation one.
* `Function.sSup_range_beltramiNorm_lt_one` bounds the greatest coefficient ratio norm strictly
  below one.
* `Function.isGreatest_range_pointwiseDilatation` gives the attained maximal dilatation.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, Chapter 1, §1.4.
* The proof uses the fixed-chart and compactness arguments of Shuxue Zhuyi in
  [SmoothBeltrami.lean][smooth-beltrami] and [CompactSmoothDilatation.lean][compact-dilatation],
  distributed under the [Apache License 2.0][reference-license].

[smooth-beltrami]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/SmoothBeltrami.lean
[compact-dilatation]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/CompactSmoothDilatation.lean
[reference-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public noncomputable section

open Filter Function IsManifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace Function

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] (f : X → Y)

/-- The norm of the ratio of the conjugate-linear to the complex-linear coefficient of the
real derivative in the preferred charts, using totalized division. -/
def beltramiNorm (x : X) : ℝ :=
  let A := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap
  ‖A.conjCoeff / A.complexCoeff‖

theorem beltramiNorm_def (x : X) :
    f.beltramiNorm x = ‖(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.conjCoeff /
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.complexCoeff‖ :=
  (rfl)

theorem beltramiNorm_nonneg (x : X) : 0 ≤ f.beltramiNorm x := by
  rw [beltramiNorm_def]
  exact norm_nonneg _

/-- When the complex-linear coefficient is nonzero, the coefficient ratio norm vanishes exactly
when the conjugate-linear coefficient vanishes. -/
theorem beltramiNorm_eq_zero_iff {x : X}
    (hcoeff : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.complexCoeff ≠ 0) :
    f.beltramiNorm x = 0 ↔ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.conjCoeff = 0 := by
  rw [beltramiNorm_def, norm_eq_zero, div_eq_zero_iff, or_iff_left hcoeff]

/-- The quotient `(1 + b) / (1 - b)` for `b = f.beltramiNorm x`, which is the pointwise
dilatation at orientation-preserving points. -/
def pointwiseDilatation (x : X) : ℝ :=
  (1 + f.beltramiNorm x) / (1 - f.beltramiNorm x)

theorem pointwiseDilatation_def (x : X) :
    f.pointwiseDilatation x = (1 + f.beltramiNorm x) / (1 - f.beltramiNorm x) :=
  (rfl)

variable [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]

/-- At an orientation-preserving point, the coefficient ratio norm is the norm of the Beltrami
coefficient of the real derivative. -/
theorem beltramiNorm_eq_norm_beltramiCoeff {x : X}
    (hf : (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) :
    f.beltramiNorm x = ‖((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.beltramiCoeff
      (isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos.mp hf) : ℂ)‖ := by
  rw [beltramiNorm_def]
  exact congrArg norm (LinearMap.beltramiCoeff_def
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).toLinearMap
    (isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos.mp hf)).symm

/-- The norm of the Beltrami coefficient at an orientation-preserving point is less than one. -/
theorem beltramiNorm_lt_one {x : X}
    (hf : (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) : f.beltramiNorm x < 1 := by
  rw [f.beltramiNorm_eq_norm_beltramiCoeff hf]
  exact mem_ball_zero_iff.1 (LinearMap.beltramiCoeff _ _).property

/-- At an orientation-preserving point, the pointwise dilatation is the ratio of the operator norm
of the real derivative to its minimal stretch. -/
theorem pointwiseDilatation_eq_norm_div_minimalStretch {x : X}
    (hf : (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) :
    f.pointwiseDilatation x = ‖(show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x)‖ /
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.minimalStretch := by
  rw [pointwiseDilatation_def, f.beltramiNorm_eq_norm_beltramiCoeff hf]
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  have hdet := isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos.mp hf
  simpa only [LinearMap.toContinuousLinearMap_coe] using
    (A.toLinearMap.norm_div_minimalStretch_eq_of_det_pos hdet).symm

attribute [local instance] Complex.finrank_real_complex_fact

/-- At an orientation-preserving point, the pointwise dilatation is the inner distortion of the
real derivative with respect to the standard complex orientation. -/
theorem pointwiseDilatation_eq_innerDistortion {x : X}
    (hf : (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) :
    f.pointwiseDilatation x = Complex.orientation.innerDistortion Complex.orientation
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap := by
  let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  let A := D.toLinearMap
  have hdet : 0 < A.det := isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos.mp hf
  have hlt := LinearMap.norm_conjCoeff_lt_norm_complexCoeff hdet
  calc
    f.pointwiseDilatation x = ‖A.toContinuousLinearMap‖ / A.minimalStretch := by
      rw [LinearMap.toContinuousLinearMap_coe]
      exact f.pointwiseDilatation_eq_norm_div_minimalStretch hf
    _ = Complex.orientation.innerDistortion Complex.orientation A := by
      rw [A.eq_wirtingerPartsCLM, LinearMap.toContinuousLinearMap_coe, norm_wirtingerPartsCLM,
        minimalStretch_wirtingerPartsCLM, abs_of_pos (sub_pos.mpr hlt),
        Complex.orientation.innerDistortion_wirtingerPartsCLM_of_lt hlt]

/-- The pointwise dilatation at an orientation-preserving point is at least one. -/
theorem one_le_pointwiseDilatation {x : X}
    (hf : (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) :
    1 ≤ f.pointwiseDilatation x := by
  rw [f.pointwiseDilatation_eq_innerDistortion hf]
  apply Complex.orientation.one_le_innerDistortion Complex.orientation
  rw [Orientation.orientedJacobian_self]
  exact isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos.mp hf

/-- At an orientation-preserving point, the dilatation is one exactly when the conjugate-linear
coefficient of the real derivative vanishes. -/
theorem pointwiseDilatation_eq_one_iff {x : X}
    (hf : (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) :
    f.pointwiseDilatation x = 1 ↔ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.conjCoeff = 0 := by
  let A : ℂ →ₗ[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap
  have hJ : 0 < Complex.orientation.orientedJacobian Complex.orientation A := by
    rw [Orientation.orientedJacobian_self]
    exact isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos.mp hf
  rw [f.pointwiseDilatation_eq_innerDistortion hf]
  -- For the real self-model, the tangent fibres are definitionally ℂ, so both the inner
  -- distortion and the conjugate coefficient use the same linear map A.
  change Complex.orientation.innerDistortion Complex.orientation A = 1 ↔ A.conjCoeff = 0
  rw [Complex.orientation.innerDistortion_eq_one_iff_outerDistortion_eq_one, le_antisymm_iff,
    and_iff_left (Complex.orientation.one_le_outerDistortion Complex.orientation hJ)]
  simpa only [← A.eq_wirtingerPartsCLM, add_zero, sub_zero, div_one, ENNReal.ofReal_one, zero_mul,
    norm_le_zero_iff] using
    Complex.orientation.outerDistortion_wirtingerPartsCLM_le_iff (k := 0) zero_lt_one
      A.complexCoeff A.conjCoeff

/-- At a differentiable point, any pair of holomorphic charts computes the same norm of the
coefficient ratio of the real derivative. -/
theorem beltramiNorm_eq_of_mem_maximalAtlas {x : X} {e : OpenPartialHomeomorph X ℂ}
    {e' : OpenPartialHomeomorph Y ℂ} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x)
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 Y) (hx : x ∈ e.source) (hfx : f x ∈ e'.source) :
    f.beltramiNorm x = ‖(fderiv ℝ (e' ∘ f ∘ e.symm) (e x)).toLinearMap.conjCoeff /
      (fderiv ℝ (e' ∘ f ∘ e.symm) (e x)).toLinearMap.complexCoeff‖ := by
  let c := chartAt ℂ x
  let c' := chartAt ℂ (f x)
  let F : ℂ → ℂ := c' ∘ f ∘ c.symm
  let ψ : ℂ → ℂ := c ∘ e.symm
  let φ : ℂ → ℂ := e' ∘ c'.symm
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  have hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas x
  have hc' : c' ∈ maximalAtlas 𝓘(ℂ) 1 Y := chart_mem_maximalAtlas (f x)
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hc'fx : f x ∈ c'.source := mem_chart_source ℂ (f x)
  have hψx : ψ (e x) = c x := congrArg c (e.left_inv hx)
  have hφx : F (ψ (e x)) = c' (f x) := by
    rw [hψx]
    simp only [F, comp_apply, c.left_inv hcx]
  have hFdiff : DifferentiableAt ℝ F (c x) := hf.differentiableAt_chartAt_comp_comp_chartAt_symm
  have hF : HasFDerivAt F A (ψ (e x)) := by
    rw [hψx]
    exact hFdiff.hasFDerivAt.congr_fderiv hf.fderiv_chartAt_comp_comp_chartAt_symm
  have hψ : HasDerivAt ψ (deriv ψ (e x)) (e x) :=
    hasDerivAt_symm_trans he hc (e.toPartialEquiv.mem_symm_trans_source hx hcx)
  have hφ : HasDerivAt φ (deriv φ (c' (f x))) (F (ψ (e x))) := by
    rw [hφx]
    exact hasDerivAt_symm_trans hc' he' (c'.toPartialEquiv.mem_symm_trans_source hc'fx hfx)
  have hcont : Tendsto (fun z ↦ f (e.symm z)) (𝓝 (e x)) (𝓝 (f x)) :=
    hf.continuousAt.tendsto.comp (e.tendsto_symm hx)
  have hEq : (e' ∘ f ∘ e.symm) =ᶠ[𝓝 (e x)] φ ∘ F ∘ ψ := by
    filter_upwards [(e.tendsto_symm hx).eventually (c.open_source.mem_nhds hcx),
      hcont.eventually (c'.open_source.mem_nhds hc'fx)] with z hz hz'
    simp only [φ, F, ψ, comp_apply, c.left_inv hz, c'.left_inv hz']
  rw [beltramiNorm_def, hEq.fderiv_eq, hF.toLinearMap_fderiv_comp_hasDerivAt hψ hφ]
  exact (A.toLinearMap.norm_conjCoeff_div_complexCoeff_mul_comp_comp_mul
    (deriv_symm_trans_ne_zero he hc hx hcx) (deriv_symm_trans_ne_zero hc' he' hc'fx hfx)).symm

/-- The coefficient ratio norm is continuous at a point where the map is `C¹` and the
complex-linear coefficient of its real derivative is nonzero. -/
theorem continuousAt_beltramiNorm {x : X} (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x)
    (hcoeff : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.complexCoeff ≠ 0) :
    ContinuousAt f.beltramiNorm x := by
  let c := chartAt ℂ x
  let c' := chartAt ℂ (f x)
  let F : ℂ → ℂ := c' ∘ f ∘ c.symm
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hc'fx : f x ∈ c'.source := mem_chart_source ℂ (f x)
  have hF : ContDiffAt ℝ 1 F (c x) := hf.contDiffAt_chartAt_comp_comp_chartAt_symm
  have hnum : ContinuousAt (fun z ↦ (fderiv ℝ F z).toLinearMap.conjCoeff) (c x) := by
    simpa only [LinearMap.conjCoeff_eq_complexAntilinearPart, LinearMap.toContinuousLinearMap_coe,
      ← conjWirtingerDeriv_eq_complexAntilinearPart] using
      (hF.conjWirtingerDeriv_apply (m := 0) (by simp) 1).continuousAt
  have hden : ContinuousAt (fun z ↦ (fderiv ℝ F z).toLinearMap.complexCoeff) (c x) := by
    simpa only [LinearMap.complexCoeff_eq_complexLinearPart, LinearMap.toContinuousLinearMap_coe,
      ← wirtingerDeriv_eq_complexLinearPart] using
      (hF.wirtingerDeriv_apply (m := 0) (by simp) 1).continuousAt
  have hderiv : fderiv ℝ F (c x) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ) := by
    simpa only [F, c, c'] using
      (hf.mdifferentiableAt one_ne_zero).fderiv_chartAt_comp_comp_chartAt_symm
  have hne : (fderiv ℝ F (c x)).toLinearMap.complexCoeff ≠ 0 := by
    rwa [hderiv]
  refine ((hnum.div hden hne).norm.comp (c.continuousAt hcx)).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hcx,
    hf.continuousAt.eventually (c'.open_source.mem_nhds hc'fx),
    hf.eventually_mdifferentiableAt one_ne_zero] with y hy hy' hdiff
  exact f.beltramiNorm_eq_of_mem_maximalAtlas hdiff (chart_mem_maximalAtlas x)
    (chart_mem_maximalAtlas (f x)) hy hy'

/-- The coefficient ratio norm of a `C¹` map is continuous if the complex-linear coefficient
of its real derivative is nowhere zero. -/
theorem continuous_beltramiNorm (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f)
    (hcoeff : ∀ x, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.complexCoeff ≠ 0) :
    Continuous f.beltramiNorm :=
  continuous_iff_continuousAt.2 fun x ↦ f.continuousAt_beltramiNorm hf.contMDiffAt (hcoeff x)

variable [CompactSpace X] [Nonempty X]

/-- The coefficient ratio norm of a `C¹` map attains its supremum on a nonempty compact
source when the complex-linear coefficient is nowhere zero. -/
theorem isGreatest_range_beltramiNorm (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f)
    (hcoeff : ∀ x, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.complexCoeff ≠ 0) :
    IsGreatest (range f.beltramiNorm) (sSup (range f.beltramiNorm)) :=
  (isCompact_range (f.continuous_beltramiNorm hf hcoeff)).isGreatest_sSup
    (range_nonempty f.beltramiNorm)

/-- For a `C¹` map preserving orientation everywhere on a nonempty compact source, the
greatest value of the Beltrami coefficient norm is strictly less than one. -/
theorem sSup_range_beltramiNorm_lt_one (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f)
    (horient : ∀ x, (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) :
    sSup (range f.beltramiNorm) < 1 := by
  have hmax := f.isGreatest_range_beltramiNorm hf fun x ↦ LinearMap.complexCoeff_ne_zero
    (isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos.mp (horient x))
  obtain ⟨x, hx⟩ := hmax.1
  rw [← hx]
  exact f.beltramiNorm_lt_one (horient x)

/-- For a `C¹` map preserving orientation everywhere on a nonempty compact source, the
greatest pointwise dilatation is `(1 + m) / (1 - m)`, where `m` is the greatest value of
the Beltrami coefficient norm. -/
theorem isGreatest_range_pointwiseDilatation (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f)
    (horient : ∀ x, (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) :
    IsGreatest (range f.pointwiseDilatation)
      ((1 + sSup (range f.beltramiNorm)) / (1 - sSup (range f.beltramiNorm))) := by
  have hmax := f.isGreatest_range_beltramiNorm hf fun x ↦ LinearMap.complexCoeff_ne_zero
    (isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos.mp (horient x))
  have hband (y : X) : f.beltramiNorm y ∈ Ioo (-1 : ℝ) 1 :=
    ⟨neg_one_lt_zero.trans_le (f.beltramiNorm_nonneg y), f.beltramiNorm_lt_one (horient y)⟩
  have h := (Real.strictMonoOn_one_add_div_one_sub.monotoneOn.mono
    (range_subset_iff.2 hband)).map_isGreatest hmax
  simpa only [← range_comp, Function.comp_def, ← pointwiseDilatation_def] using h

end Function
