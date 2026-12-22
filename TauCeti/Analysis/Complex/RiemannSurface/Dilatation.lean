/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Coefficients
public import TauCeti.Geometry.Manifold.Complex.Orientation

import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Complex.Beltrami.CoordinateChange
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.Complex.Orientation.Determinant
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Dilatation of smooth Riemann surface diffeomorphisms

Holomorphic chart changes multiply the two Wirtinger coefficients of a real derivative by
factors of equal nonzero norm. Thus the norm of their ratio is the same in every pair of
holomorphic charts, with division by zero giving zero. A fixed pair of charts gives continuity
where the complex-linear coefficient is nonzero. For an orientation-preserving diffeomorphism
on a nonempty compact source, the norm attains a maximum `m < 1` and the greatest pointwise
dilatation is `(1 + m) / (1 - m)`.

## Main declarations

* `Diffeomorph.beltramiNorm_eq_chart` computes the norm in any two holomorphic charts.
* `Diffeomorph.continuous_beltramiNorm` gives continuity when the denominator is nowhere zero.
* `Diffeomorph.isGreatest_range_pointwiseDilatation` gives the attained maximal dilatation.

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

namespace Diffeomorph

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]
  (f : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y)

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

/-- The quotient `(1 + b) / (1 - b)` for `b = f.beltramiNorm x`, which is the pointwise
dilatation at orientation-preserving points. -/
def pointwiseDilatation (x : X) : ℝ :=
  (1 + f.beltramiNorm x) / (1 - f.beltramiNorm x)

theorem pointwiseDilatation_def (x : X) :
    f.pointwiseDilatation x = (1 + f.beltramiNorm x) / (1 - f.beltramiNorm x) :=
  (rfl)

private theorem writtenInExtChartAt_eq_chartAt_comp (x : X) :
    writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x f =
      chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm := by
  funext z
  simp only [writtenInExtChartAt, comp_apply, extChartAt_model_apply_eq_chartAt_apply,
    extChartAt_model_symm_eq_chartAt_symm]

private theorem contDiffAt_preferredChart (x : X) :
    ContDiffAt ℝ ∞ (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  simpa only [f.writtenInExtChartAt_eq_chartAt_comp, extChartAt_model_apply_eq_chartAt_apply] using
    (f.contMDiff.contMDiffAt (x := x)).contDiffAt_writtenInExtChartAt

private theorem fderiv_preferredChart (x : X) :
    fderiv ℝ (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x := by
  simpa only [f.writtenInExtChartAt_eq_chartAt_comp, extChartAt_model_apply_eq_chartAt_apply] using
    (f.mdifferentiable (by simp) x).fderiv_writtenInExtChartAt

private theorem norm_conjCoeff_div_complexCoeff_comp_mul
    (A : ℂ →ₗ[ℝ] ℂ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    let B := (LinearMap.mul ℝ ℂ b).comp (A.comp (LinearMap.mul ℝ ℂ a))
    ‖B.conjCoeff / B.complexCoeff‖ = ‖A.conjCoeff / A.complexCoeff‖ := by
  have hmul (c : ℂ) : LinearMap.mul ℝ ℂ c = (wirtingerPartsCLM c 0 : ℂ →ₗ[ℝ] ℂ) := by
    ext z
    simp [wirtingerPartsCLM_apply, mul_comm]
  dsimp only
  simp only [hmul, LinearMap.conjCoeff_comp, LinearMap.complexCoeff_comp,
    LinearMap.conjCoeff_wirtingerPartsCLM, LinearMap.complexCoeff_wirtingerPartsCLM,
    map_zero, zero_mul, mul_zero, zero_add, add_zero, norm_div, norm_mul, Complex.norm_conj]
  simpa only [mul_assoc, mul_comm ‖a‖] using
    mul_div_mul_left ‖A.conjCoeff‖ ‖A.complexCoeff‖
      (mul_ne_zero (norm_ne_zero_iff.2 hb) (norm_ne_zero_iff.2 ha))

variable [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]

private theorem det_mfderiv_pos {x : X}
    (hf : (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.det :=
  isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos.1 hf

/-- The norm of the Beltrami coefficient at an orientation-preserving point is less than one. -/
theorem beltramiNorm_lt_one {x : X}
    (hf : (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) : f.beltramiNorm x < 1 := by
  rw [beltramiNorm_def, ← LinearMap.beltramiCoeff_def _ (f.det_mfderiv_pos hf)]
  exact mem_ball_zero_iff.1 (LinearMap.beltramiCoeff _ _).property

/-- Any pair of holomorphic charts computes the same norm of the coefficient ratio
of the real derivative. -/
theorem beltramiNorm_eq_chart {x : X} {e : OpenPartialHomeomorph X ℂ}
    {e' : OpenPartialHomeomorph Y ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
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
  have hF : HasFDerivAt F A (ψ (e x)) := by
    rw [hψx, show A = _ from (f.fderiv_preferredChart x).symm]
    exact ((f.contDiffAt_preferredChart x).differentiableAt (by simp)).hasFDerivAt
  have hψ : HasDerivAt ψ (deriv ψ (e x)) (e x) :=
    hasDerivAt_symm_trans he hc (e.toPartialEquiv.mem_symm_trans_source hx hcx)
  have hφ : HasDerivAt φ (deriv φ (c' (f x))) (F (ψ (e x))) := by
    rw [hφx]
    exact hasDerivAt_symm_trans hc' he' (c'.toPartialEquiv.mem_symm_trans_source hc'fx hfx)
  have hcont : Tendsto (fun z ↦ f (e.symm z)) (𝓝 (e x)) (𝓝 (f x)) :=
    f.continuous.continuousAt.tendsto.comp (e.tendsto_symm hx)
  have hEq : (e' ∘ f ∘ e.symm) =ᶠ[𝓝 (e x)] φ ∘ F ∘ ψ := by
    filter_upwards [(e.tendsto_symm hx).eventually (c.open_source.mem_nhds hcx),
      hcont.eventually (c'.open_source.mem_nhds hc'fx)] with z hz hz'
    simp only [φ, F, ψ, comp_apply, c.left_inv hz, c'.left_inv hz']
  rw [beltramiNorm_def, hEq.fderiv_eq, hF.toLinearMap_fderiv_comp_hasDerivAt hψ hφ]
  exact (norm_conjCoeff_div_complexCoeff_comp_mul A.toLinearMap
    (deriv_symm_trans_ne_zero he hc hx hcx) (deriv_symm_trans_ne_zero hc' he' hc'fx hfx)).symm

/-- The coefficient ratio norm is continuous if the complex-linear coefficient of the
real derivative is nowhere zero. -/
theorem continuous_beltramiNorm
    (hcoeff : ∀ x, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.complexCoeff ≠ 0) :
    Continuous f.beltramiNorm := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  let c := chartAt ℂ x
  let c' := chartAt ℂ (f x)
  let F : ℂ → ℂ := c' ∘ f ∘ c.symm
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hc'fx : f x ∈ c'.source := mem_chart_source ℂ (f x)
  have hF : ContDiffAt ℝ ∞ F (c x) := f.contDiffAt_preferredChart x
  have hnum : ContinuousAt (fun z ↦ (fderiv ℝ F z).toLinearMap.conjCoeff) (c x) := by
    simpa only [LinearMap.conjCoeff_eq_complexAntilinearPart, LinearMap.toContinuousLinearMap_coe,
      ← conjWirtingerDeriv_eq_complexAntilinearPart] using
      (hF.conjWirtingerDeriv_apply (m := 0) (by simp) 1).continuousAt
  have hden : ContinuousAt (fun z ↦ (fderiv ℝ F z).toLinearMap.complexCoeff) (c x) := by
    simpa only [LinearMap.complexCoeff_eq_complexLinearPart, LinearMap.toContinuousLinearMap_coe,
      ← wirtingerDeriv_eq_complexLinearPart] using
      (hF.wirtingerDeriv_apply (m := 0) (by simp) 1).continuousAt
  have hne : (fderiv ℝ F (c x)).toLinearMap.complexCoeff ≠ 0 := by
    rw [show fderiv ℝ F (c x) = _ from f.fderiv_preferredChart x]
    exact hcoeff x
  refine ((hnum.div hden hne).norm.comp (c.continuousAt hcx)).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hcx,
    f.continuous.continuousAt.eventually (c'.open_source.mem_nhds hc'fx)] with y hy hy'
  exact f.beltramiNorm_eq_chart (chart_mem_maximalAtlas x) (chart_mem_maximalAtlas (f x))
    hy hy'

variable [CompactSpace X] [Nonempty X]

/-- The coefficient ratio norm attains its supremum on a nonempty compact source when the
complex-linear coefficient is nowhere zero. -/
theorem isGreatest_range_beltramiNorm
    (hcoeff : ∀ x, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.complexCoeff ≠ 0) :
    IsGreatest (range f.beltramiNorm) (sSup (range f.beltramiNorm)) := by
  obtain ⟨_, hmax⟩ := (isCompact_range (f.continuous_beltramiNorm hcoeff)).exists_isGreatest
    (range_nonempty f.beltramiNorm)
  simpa only [hmax.csSup_eq] using hmax

/-- On a nonempty compact source, the greatest pointwise dilatation is `(1 + m) / (1 - m)`,
where `m` is the greatest value of the Beltrami coefficient norm. -/
theorem isGreatest_range_pointwiseDilatation
    (hf : ∀ x, (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ Y) f x) :
    IsGreatest (range f.pointwiseDilatation)
      ((1 + sSup (range f.beltramiNorm)) / (1 - sSup (range f.beltramiNorm))) := by
  have hmax := f.isGreatest_range_beltramiNorm
    (fun x ↦ LinearMap.complexCoeff_ne_zero (f.det_mfderiv_pos (hf x)))
  obtain ⟨x, hx⟩ := hmax.1
  have hm : sSup (range f.beltramiNorm) < 1 := hx ▸ f.beltramiNorm_lt_one (hf x)
  refine ⟨⟨x, by rw [pointwiseDilatation_def, hx]⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [pointwiseDilatation_def]
  have hy := hmax.2 (mem_range_self y)
  exact div_le_div₀ (add_nonneg zero_le_one (le_trans (f.beltramiNorm_nonneg y) hy))
    (add_le_add_right hy 1) (sub_pos.mpr hm) (sub_le_sub_left hy 1)

end Diffeomorph
