/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Distributions read in preferred density charts

Let `M` be a boundaryless manifold modelled on a finite-dimensional real inner product space `E`.
The scalar distributions on `M` are the continuous linear functionals on the density tests
`TauCeti.BundleTest I ℝ (TauCeti.DensityBundle I M)`, the compactly supported smooth densities.
The **preferred density chart** at `x` (`TauCeti.densityChart`) is the preferred chart of `M` at
`x`, read in the model space; over its source the density line is trivialized by its preferred
frame `μ`, the density equal to `1` on the coordinate frame of the chart. The **reading** of a
distribution `T` at `x` (`TauCeti.BundleTest.densityChartComponent`) is the complex distribution
`φ ↦ T (φ μ)` on the chart target: the component of `T` in this chart and frame
(`Bundle.Trivialization.chartComponent`).

For a general chart and frame the components of a functional change by the absolute determinant
of the chart transition (`Bundle.Trivialization.restrictCLM_chartComponent_eq_sum`). In the
preferred density charts this factor is cancelled by the change of density frames, which is the
absolute determinant of the tangent coordinate change
(`TauCeti.densityBundle_coordChangeL_apply_one`,
`TauCeti.abs_det_fderiv_densityChart_symm_trans_mul_coordChangeL`). So the readings of a
distribution transform as distributions on open sets of `E`, by pullback along the chart transition
`κ = c₁ ∘ c₂⁻¹` with no Jacobian factor (`TauCeti.BundleTest.restrictCLM_densityChartComponent`).
This is the coordinate invariance through which operations on distributions defined in charts,
such as pullback along smooth maps, glue to operations on `M`.

## Main declarations

* `TauCeti.densityChart`: the preferred density chart at a point, with its smoothness and the
  derivative of the transitions (`TauCeti.fderiv_densityChart_symm_trans`).
* `TauCeti.densityChartOpens`: the open set of the target of a preferred density chart read from an
  open set of `M`, sent by the chart transitions into one another
  (`TauCeti.mapsTo_densityChartOpens`).
* `TauCeti.BundleTest.densityChartComponent`: the reading of a distribution in the preferred
  density chart at a point.
* `TauCeti.BundleTest.restrictCLM_densityChartComponent`: readings in two preferred density charts
  differ by the pullback along the chart transition.
* `TauCeti.BundleTest.restrictCLM_densityChartComponent_congr`,
  `TauCeti.BundleTest.isVanishingOn_sub_of_restrictCLM_densityChartComponent_eq`: functionals agree
  on the density tests supported in an open set exactly when their readings agree there.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities on manifolds).
* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16, Densities.
-/

public section

noncomputable section

open Bundle Set Filter Function TopologicalSpace Distribution
open scoped Manifold ContDiff Topology Distributions CompactConvergenceCLM

namespace TauCeti

/-! ### Preferred density charts -/

section DensityChart

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I M) in
/-- The **preferred density chart** of `M` at `x`: the preferred chart at `x`, read in the model
space, over whose source the density line `TauCeti.DensityBundle I M` is trivialized by its
preferred frame `trivializationAt ℝ (DensityBundle I M) x`. -/
abbrev densityChart (x : M) : OpenPartialHomeomorph M E :=
  baseSetChart ℝ I (DensityBundle I M) x

/-- The source of the preferred density chart at `x` is the source of the preferred chart at `x`. -/
@[simp]
theorem densityChart_source (x : M) : (densityChart I M x).source = (chartAt H x).source := by
  rw [baseSetChart_source, DensityBundle.baseSet_trivializationAt, inter_self]

/-- The point `x` lies in the source of its preferred density chart. -/
theorem mem_densityChart_source (x : M) : x ∈ (densityChart I M x).source :=
  mem_baseSetChart_source _ x

/-- The preferred density chart is smooth on its source. -/
theorem contMDiffOn_densityChart (x : M) :
    ContMDiffOn I 𝓘(ℝ, E) ∞ (densityChart I M x) (densityChart I M x).source :=
  contMDiffOn_baseSetChart _ x

/-- The inverse of the preferred density chart is smooth on its target. -/
theorem contMDiffOn_densityChart_symm (x : M) :
    ContMDiffOn 𝓘(ℝ, E) I ∞ (densityChart I M x).symm (densityChart I M x).target :=
  contMDiffOn_baseSetChart_symm _ x

/-- The density line is trivialized by its preferred frame over the preferred density chart. -/
theorem densityChart_source_subset (x : M) :
    (densityChart I M x).source ⊆ (trivializationAt ℝ (DensityBundle I M) x).baseSet :=
  baseSetChart_source_subset _ x

/-- The preferred density chart is differentiable at the points of its source. -/
theorem mdifferentiableAt_densityChart {x p : M} (hp : p ∈ (densityChart I M x).source) :
    MDifferentiableAt I 𝓘(ℝ, E) (densityChart I M x) p :=
  ((contMDiffOn_densityChart x).mdifferentiableOn (by simp) _ hp).mdifferentiableAt
    ((densityChart I M x).open_source.mem_nhds hp)

/-- The inverse of the preferred density chart is differentiable at the points of its target. -/
theorem mdifferentiableAt_densityChart_symm {x : M} {z : E} (hz : z ∈ (densityChart I M x).target) :
    MDifferentiableAt 𝓘(ℝ, E) I (densityChart I M x).symm z :=
  ((contMDiffOn_densityChart_symm x).mdifferentiableOn (by simp) _ hz).mdifferentiableAt
    ((densityChart I M x).open_target.mem_nhds hz)

/-- The transition `κ = c₁ ∘ c₂⁻¹` between two preferred density charts is smooth. -/
theorem contDiffOn_densityChart_symm_trans (x₁ x₂ : M) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((densityChart I M x₂).symm.trans (densityChart I M x₁))
      ((densityChart I M x₂).symm.trans (densityChart I M x₁)).source :=
  (OpenPartialHomeomorph.contDiffOn_symm_trans_and_symm_of_contMDiffOn
    (contMDiffOn_densityChart x₂) (contMDiffOn_densityChart_symm x₂)
    (contMDiffOn_densityChart x₁) (contMDiffOn_densityChart_symm x₁)).1

/-- The inverse of the transition between two preferred density charts is smooth. -/
theorem contDiffOn_densityChart_symm_trans_symm (x₁ x₂ : M) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((densityChart I M x₂).symm.trans (densityChart I M x₁)).symm
      ((densityChart I M x₂).symm.trans (densityChart I M x₁)).target :=
  (OpenPartialHomeomorph.contDiffOn_symm_trans_and_symm_of_contMDiffOn
    (contMDiffOn_densityChart x₂) (contMDiffOn_densityChart_symm x₂)
    (contMDiffOn_densityChart x₁) (contMDiffOn_densityChart_symm x₁)).2

variable (I) in
/-- The open set of the target of the preferred density chart `c` at `x` read from an open set `W`
of `M`: the points `z` of the target with `c⁻¹ z ∈ W`. -/
@[expose] def densityChartOpens (x : M) (W : Opens M) : Opens E :=
  ⟨(densityChart I M x).target ∩ (densityChart I M x).symm ⁻¹' W,
    (densityChart I M x).isOpen_inter_preimage_symm W.isOpen⟩

/-- A point `z` lies in the open set read from `W` in the preferred density chart `c` at `x` when it
lies in the target of `c` and `c⁻¹ z ∈ W`. -/
@[simp]
theorem mem_densityChartOpens {x : M} {W : Opens M} {z : E} :
    z ∈ densityChartOpens I x W ↔
      z ∈ (densityChart I M x).target ∧ (densityChart I M x).symm z ∈ W :=
  Iff.rfl

/-- The open set read from `W` in the preferred density chart lies in the chart target. -/
theorem densityChartOpens_le (x : M) (W : Opens M) :
    densityChartOpens I x W ≤ ⟨(densityChart I M x).target, (densityChart I M x).open_target⟩ :=
  fun _ hz ↦ hz.1

/-- A point `y` of `W` in the source of the preferred density chart `c` at `x` is read as a point
`c y` of the open set read from `W`. -/
theorem densityChart_mem_densityChartOpens {x y : M} {W : Opens M}
    (hy : y ∈ (densityChart I M x).source) (hyW : y ∈ W) :
    densityChart I M x y ∈ densityChartOpens I x W :=
  ⟨(densityChart I M x).map_source hy, by rwa [mem_preimage, (densityChart I M x).left_inv hy]⟩

/-- If `W` lies in the source of the preferred density chart at `x₁`, the open set read from `W`
in the chart at `x₂` lies in the source of the transition `c₁ ∘ c₂⁻¹`. -/
theorem densityChartOpens_subset_source_trans {x₁ x₂ : M} {W : Opens M}
    (hW : (W : Set M) ⊆ (densityChart I M x₁).source) :
    (densityChartOpens I x₂ W : Set E) ⊆
      ((densityChart I M x₂).symm.trans (densityChart I M x₁)).source :=
  fun _ hz ↦ ⟨hz.1, hW hz.2⟩

/-- If `W ≤ V` and `W` lies in the source of the preferred density chart at `x₁`, the transition
`c₁ ∘ c₂⁻¹` sends the open set read from `W` in the chart at `x₂` into the one read from `V` in the
chart at `x₁`. -/
theorem mapsTo_densityChartOpens {x₁ x₂ : M} {W V : Opens M} (hWV : W ≤ V)
    (hW : (W : Set M) ⊆ (densityChart I M x₁).source) :
    MapsTo ((densityChart I M x₂).symm.trans (densityChart I M x₁)) (densityChartOpens I x₂ W)
      (densityChartOpens I x₁ V) :=
  fun _ hz ↦ densityChart_mem_densityChartOpens (hW hz.2) (hWV hz.2)

/-- The derivative of the transition `c₁ ∘ c₂⁻¹` between preferred density charts is the tangent
coordinate change. -/
theorem fderiv_densityChart_symm_trans {x₁ x₂ p : M}
    (hp : p ∈ (chartAt H x₁).source ∩ (chartAt H x₂).source) :
    fderiv ℝ ((densityChart I M x₂).symm.trans (densityChart I M x₁)) (densityChart I M x₂ p) =
      tangentCoordChange I x₂ x₁ p := by
  set c₂ := densityChart I M x₂
  have hp₂ : p ∈ c₂.source := by simpa [c₂] using hp.2
  -- Near `c₂ p` the transition is `extChartAt I x₁ ∘ (extChartAt I x₂)⁻¹`.
  have heq : ⇑(c₂.symm.trans (densityChart I M x₁)) =ᶠ[𝓝 (c₂ p)]
      extChartAt I x₁ ∘ (extChartAt I x₂).symm := by
    filter_upwards [c₂.open_target.mem_nhds (c₂.map_source hp₂)] with z hz
    have hz' : c₂.symm z ∈ (extChartAt I x₂).source := by
      rw [extChartAt_source]
      simpa [c₂] using c₂.map_target hz
    have hsymm : (extChartAt I x₂).symm z = c₂.symm z := calc
      _ = (extChartAt I x₂).symm (extChartAt I x₂ (c₂.symm z)) := by
        rw [extChartAt_baseSetChart_symm (F := ℝ) (DensityBundle I M) x₂ hz]
      _ = c₂.symm z := (extChartAt I x₂).left_inv hz'
    rw [OpenPartialHomeomorph.coe_trans, comp_apply, comp_apply, hsymm, coe_baseSetChart]
  rw [heq.fderiv_eq]
  have h := hasFDerivWithinAt_tangentCoordChange (I := I) (x := x₂) (y := x₁) (z := p)
    (by simpa [extChartAt_source] using And.symm hp)
  rw [I.range_eq_univ, hasFDerivWithinAt_univ] at h
  have hc₂p : c₂ p = extChartAt I x₂ p := congrFun (coe_baseSetChart _ x₂) p
  rw [hc₂p]
  exact h.fderiv

/-- **The Jacobian cancels the density frames.** At a point of two preferred charts, the absolute
determinant of the derivative of the chart transition `κ = c₁ ∘ c₂⁻¹` times the density `1` of the
frame at `x₂` read in the frame at `x₁` is `1`. -/
theorem abs_det_fderiv_densityChart_symm_trans_mul_coordChangeL {x₁ x₂ p : M}
    (hp : p ∈ (chartAt H x₁).source ∩ (chartAt H x₂).source) :
    |(fderiv ℝ ((densityChart I M x₂).symm.trans (densityChart I M x₁))
        (densityChart I M x₂ p)).det| *
      (trivializationAt ℝ (DensityBundle I M) x₂).coordChangeL ℝ
        (trivializationAt ℝ (DensityBundle I M) x₁) p 1 = 1 := by
  rw [fderiv_densityChart_symm_trans hp, densityBundle_coordChangeL_apply_one hp, ← abs_mul,
    ← LinearMap.det_comp]
  have hid : ((tangentCoordChange I x₂ x₁ p : E →ₗ[ℝ] E) ∘ₗ
      (tangentCoordChange I x₁ x₂ p : E →ₗ[ℝ] E)) = LinearMap.id := by
    ext v
    exact (tangentCoordChange_comp (w := x₁) (x := x₂) (y := x₁) (z := p)
      (by simp [hp.1, hp.2])).trans
      (tangentCoordChange_self (by simpa [extChartAt_source] using hp.1))
  rw [hid, LinearMap.det_id, abs_one]

end DensityChart

/-! ### Distributions read in preferred density charts -/

namespace BundleTest

section DensityChartComponent

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The **reading of a distribution in the preferred density chart** at `x`. A continuous linear
functional `T` on the density tests of `M`, a scalar distribution on `M`, is read on the target of
the preferred chart `c` at `x` as the complex distribution `φ ↦ T (φ μ)`, where `φ μ` is the density
test equal to `φ ∘ c` times the preferred density frame `μ` at `x`, extended by zero
(`Bundle.Trivialization.chartComponent`). -/
def densityChartComponent (T : BundleTest I ℝ (DensityBundle I M) →L_c[ℝ] ℝ) (x : M) :
    𝓓'(⟨(densityChart I M x).target, (densityChart I M x).open_target⟩, ℂ) :=
  (trivializationAt ℝ (DensityBundle I M) x).chartComponent (densityChart I M x)
    (contMDiffOn_densityChart x) (densityChart_source_subset x) T 1

/-- The reading of `T` at `x` is its component along `1` in the preferred density chart and
frame. -/
theorem densityChartComponent_def (T : BundleTest I ℝ (DensityBundle I M) →L_c[ℝ] ℝ) (x : M) :
    densityChartComponent T x =
      (trivializationAt ℝ (DensityBundle I M) x).chartComponent (densityChart I M x)
        (contMDiffOn_densityChart x) (densityChart_source_subset x) T 1 :=
  (rfl)

/-- The reading of `T` at `x` pairs a test function `φ` with `T (φ μ)`, the test function `φ` being
extended to a density test through the preferred density chart and frame at `x`. -/
@[simp]
theorem densityChartComponent_apply (T : BundleTest I ℝ (DensityBundle I M) →L_c[ℝ] ℝ) (x : M)
    (φ : 𝓓(⟨(densityChart I M x).target, (densityChart I M x).open_target⟩, ℝ)) :
    densityChartComponent T x φ =
      (T ((trivializationAt ℝ (DensityBundle I M) x).chartTestCLM (densityChart I M x)
        (contMDiffOn_densityChart x) (densityChart_source_subset x)
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) φ)) : ℂ) := by
  rw [densityChartComponent_def, Bundle.Trivialization.chartComponent_apply]

/-- Functionals agreeing on the density tests supported in an open set `W` have the same readings
in the preferred density chart at `x` over `W`. -/
theorem restrictCLM_densityChartComponent_congr
    {T T' : BundleTest I ℝ (DensityBundle I M) →L_c[ℝ] ℝ} (W : Opens M)
    (h : ∀ s : BundleTest I ℝ (DensityBundle I M), closure {y | s y ≠ 0} ⊆ W → T s = T' s)
    (x : M) :
    (restrictCLM (densityChartComponent T x) : 𝓓'(densityChartOpens I x W, ℂ)) =
      restrictCLM (densityChartComponent T' x) := by
  have hvan : BundleTest.IsVanishingOn ⇑(T - T') (W : Set M) :=
    BundleTest.isVanishingOn_iff.2 fun s hs ↦ by rw [_root_.sub_apply, h s hs, sub_self]
  have h' := (trivializationAt ℝ (DensityBundle I M) x).isVanishingOn_chartComponent
    (densityChart I M x) (contMDiffOn_densityChart x) (densityChart_source_subset x) hvan 1
  ext φ
  have hφ := h' (TestFunction.monoCLM ℝ φ) (by
    rw [TestFunction.coe_monoCLM_of_le le_rfl (densityChartOpens_le x W)]
    exact φ.tsupport_subset)
  rw [Bundle.Trivialization.chartComponent_sub, _root_.sub_apply, sub_eq_zero] at hφ
  simpa only [restrictCLM_apply, densityChartComponent_def] using hφ

/-- Functionals whose readings in the preferred density chart `c` at `x` agree on an open set `R`
of the target of `c` agree on the density tests supported in `c⁻¹ R`: their difference vanishes
there. -/
theorem isVanishingOn_sub_of_restrictCLM_densityChartComponent_eq
    {T T' : BundleTest I ℝ (DensityBundle I M) →L_c[ℝ] ℝ} {x : M} {R : Opens E}
    (hR : R ≤ ⟨(densityChart I M x).target, (densityChart I M x).open_target⟩)
    (h : (restrictCLM (densityChartComponent T x) : 𝓓'(R, ℂ)) =
      restrictCLM (densityChartComponent T' x)) :
    BundleTest.IsVanishingOn ⇑(T - T')
      ((densityChart I M x).source ∩ densityChart I M x ⁻¹' R) := by
  refine Bundle.Trivialization.isVanishingOn_of_isVanishingOn_chartDistributionCLM
    (trivializationAt ℝ (DensityBundle I M) x) (contMDiffOn_densityChart x)
    (densityChart_source_subset x) (contMDiffOn_densityChart_symm x) R.isOpen fun φ hφ ↦ ?_
  obtain ⟨φ', rfl⟩ := TestFunction.exists_monoCLM_eq_of_tsupport_subset hR hφ
  have h' := congrArg (fun S : 𝓓'(R, ℂ) ↦ (S φ').re) h
  simp only [restrictCLM_apply, densityChartComponent_apply, Complex.ofReal_re] at h'
  ext
  rw [Bundle.Trivialization.chartDistributionCLM_apply_apply, _root_.zero_apply, _root_.sub_apply]
  exact sub_eq_zero.2 h'

/-- **Distributions transform without a Jacobian factor.** On an open set `B` of the source of the
transition `κ = c₁ ∘ c₂⁻¹` between the preferred density charts at `x₁` and `x₂`, the reading of a
distribution at `x₂` is the pullback along `κ` of its reading at `x₁`: the absolute determinant of
`Dκ` in the change of variables of test densities is cancelled by the change of density frames. -/
theorem restrictCLM_densityChartComponent (T : BundleTest I ℝ (DensityBundle I M) →L_c[ℝ] ℝ)
    (x₁ x₂ : M) {B : Opens E}
    (hB : (B : Set E) ⊆ ((densityChart I M x₂).symm.trans (densityChart I M x₁)).source)
    (hBc : MapsTo ((densityChart I M x₂).symm.trans (densityChart I M x₁)) B
      (⟨(densityChart I M x₁).target, (densityChart I M x₁).open_target⟩ : Opens E)) :
    (restrictCLM (densityChartComponent T x₂) : 𝓓'(B, ℂ)) =
      compCLMOfOpenPartialHomeomorph _ (contDiffOn_densityChart_symm_trans x₁ x₂)
        (contDiffOn_densityChart_symm_trans_symm x₁ x₂) hB hBc (densityChartComponent T x₁) := by
  set b := Module.finBasis ℝ ℝ
  -- The coefficients of the change of chart and frame are the constants `b.coord j 1`.
  have hgB : ∀ j, ∀ z ∈ (B : Set E), b.coord j 1 =
      |(fderiv ℝ ((densityChart I M x₂).symm.trans (densityChart I M x₁)) z).det| *
        b.coord j ((trivializationAt ℝ (DensityBundle I M) x₂).coordChangeL ℝ
          (trivializationAt ℝ (DensityBundle I M) x₁) ((densityChart I M x₂).symm z) 1) := by
    intro j z hz
    have hzs := hB hz
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hzs
    set p := (densityChart I M x₂).symm z
    have hp₂ : p ∈ (densityChart I M x₂).source := (densityChart I M x₂).map_target hzs.1
    have hp : p ∈ (chartAt H x₁).source ∩ (chartAt H x₂).source := by
      simp only [densityChart_source] at hp₂ hzs
      exact ⟨hzs.2, hp₂⟩
    have hz' : z = densityChart I M x₂ p := ((densityChart I M x₂).right_inv hzs.1).symm
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, hz',
      abs_det_fderiv_densityChart_symm_trans_mul_coordChangeL hp]
  rw [densityChartComponent_def, Bundle.Trivialization.restrictCLM_chartComponent_eq_sum
    (hc := contMDiffOn_densityChart x₁) (hct := densityChart_source_subset x₁) T 1
    (contDiffOn_densityChart_symm_trans x₁ x₂) (contDiffOn_densityChart_symm_trans_symm x₁ x₂) hB
    hBc (fun _ ↦ contDiff_const) hgB, densityChartComponent_def,
    (trivializationAt ℝ (DensityBundle I M) x₁).chartComponent_eq_sum _ _ _ b T 1, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smulLeftCLM_const, Module.Basis.coord_apply]
  ext φ
  simp [compCLMOfOpenPartialHomeomorph_apply, Complex.real_smul, b]

end DensityChartComponent

end BundleTest

end TauCeti
