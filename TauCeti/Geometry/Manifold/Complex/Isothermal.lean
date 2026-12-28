/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Chart
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Complex.PseudoholomorphicAtlas
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Topology.OpenPartialHomeomorph.Composition
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Complex.Beltrami.Isothermal
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Isothermal charts of an almost complex surface

Let `M` be a real surface, a smooth manifold modelled on `𝓘(ℝ, ℂ)`, with a smooth almost complex
structure `j`. A chart `e : M → ℂ` of the real `C¹` maximal atlas is *isothermal* for `j` when
`j = i` in it: its differential carries `j` to multiplication by `i` at every point of its source.

The derivative of the transition map between two isothermal charts commutes with multiplication
by `i`: this is the Cauchy–Riemann equation, so the transition is holomorphic, hence analytic.
Isothermal charts cover `M` (see below), so they are the atlas of a complex analytic curve
`TauCeti.IsothermalSurface j`, a copy of `M`. The identity of `M` is a smooth real diffeomorphism
`IsothermalSurface.diffeomorph` from this copy to `M`, which carries the almost complex structure
`ofComplexManifold` of the copy to `j`.

Conversely, on a complex curve `X` the isothermal charts of `ofComplexManifold ℂ X` are exactly the
holomorphic charts, so isothermal charts cover `X`, and the identity is a biholomorphism
`IsothermalSurface.biholomorph` from the complex curve `IsothermalSurface (ofComplexManifold ℂ X)`
to `X`. The two constructions are mutually inverse.

Isothermal charts always exist: every point of `M` lies in the source of an isothermal chart of
`j` (`SmoothAlmostComplexStructure.exists_isIsothermalChart`). Read in a chart of `M`, `j` is a
smooth field of complex structures on the plane, and the Beltrami equation gives a chart in which
it is `i` (`TauCeti.Beltrami.exists_isothermal_chart_of_contDiffAt_of_sq_eq_neg_one`). This is the
integrability of almost complex structures in real dimension two: every almost complex surface is,
through `IsothermalSurface`, a complex curve. Smooth planar coordinates and holomorphic
transitions show that every isothermal chart is smooth in the original real atlas
(`IsIsothermalChart.mem_maximalAtlas_infty`). An almost complex structure of finite class `C^(k+1)`
has isothermal charts of class `C^(k+1)`
(`ContMDiffAlmostComplexStructure.exists_isothermal_chart`), from the finite-order planar charts
(`TauCeti.Beltrami.exists_isothermal_chart_finite_order`).
If the structure is `C^ℓ` and its `ℓ`-th derivative, read in a chart `q` of the `C^(ℓ+1)` maximal
atlas, is `α`-Hölder near `q x` with `0 < α < 1`, then there is a centered isothermal chart at `x`
whose transitions to and from `q` are `C^(ℓ+1, α)`
(`ContMDiffAlmostComplexStructure.exists_isothermal_chart_ckHolder`).

## Main declarations

* `TauCeti.IsIsothermalChart j e`: the chart `e` belongs to the real `C¹` maximal atlas and `j = i`
  in it.
* `TauCeti.IsIsothermalChart.differentiableOn_symm_trans`,
  `TauCeti.IsIsothermalChart.analyticOnNhd_symm_trans`: the transition map between two isothermal
  charts is holomorphic, hence analytic.
* `TauCeti.SmoothAlmostComplexStructure.exists_isIsothermalChart`: every smooth almost complex
  structure on a surface has isothermal charts.
* `TauCeti.SmoothAlmostComplexStructure.iUnion_source_isIsothermalChart`: the isothermal charts
  cover the surface.
* `TauCeti.IsothermalSurface j`: the surface `M` charted by the isothermal charts of `j`; it is a
  complex analytic curve, `IsManifold 𝓘(ℂ) ω (IsothermalSurface j)`.
* `TauCeti.IsIsothermalChart.mem_maximalAtlas_infty`: every isothermal chart is smooth in the
  original real atlas.
* `TauCeti.ContMDiffAlmostComplexStructure.exists_isothermal_chart`: an almost complex structure of
  finite class `C^(k+1)` has charts of the `C^(k+1)` maximal atlas in which it is `i`.
* `TauCeti.ContMDiffAlmostComplexStructure.exists_isothermal_chart_ckHolder`: if the `ℓ`-th
  derivative of a `C^ℓ` almost complex structure, read in a `C^(ℓ+1)` chart `q`, is `α`-Hölder
  near `q x`, then some centered isothermal chart at `x` of the `C^(ℓ+1)` maximal atlas has
  `C^(ℓ+1, α)` transitions to and from `q`.
* `TauCeti.IsothermalSurface.mem_atlas_iff`: its charts are exactly the isothermal charts of `j`,
  read through `IsothermalSurface.homeomorph`.
* `TauCeti.IsothermalSurface.diffeomorph`: the identity, a smooth diffeomorphism of real surfaces;
  `TauCeti.IsothermalSurface.isPseudoholomorphic_homeomorph` and
  `TauCeti.IsothermalSurface.isPseudoholomorphic_homeomorph_symm`: it carries
  `ofComplexManifold ℂ (IsothermalSurface j)` to `j` and back.
* `TauCeti.isIsothermalChart_ofComplexManifold_iff`: on a complex curve, the isothermal charts of
  `ofComplexManifold` are the holomorphic charts.
* `TauCeti.IsothermalSurface.biholomorph`: the identity, a biholomorphism from
  `IsothermalSurface (ofComplexManifold ℂ X)` to `X`.
* `TauCeti.not_isIsothermalChart_conj`: complex conjugation is not an isothermal chart of `ℂ` for
  multiplication by `i`, a check that isothermal charts preserve orientation and are not merely
  conformal.

## References

* Dusa McDuff and Dietmar Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  Section 1.
-/

public section

open Filter IsManifold Set Topology
open scoped ContDiff Manifold NNReal TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open SmoothAlmostComplexStructure

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]

/-! ### Isothermal charts -/

variable (j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) M) in
/-- A chart `e : M → ℂ` of a real surface is *isothermal* for the almost complex structure `j`
when it belongs to the real `C¹` maximal atlas and `j = i` in it: at every point of its source it
is pseudoholomorphic from `j` to multiplication by `i`, that is, its differential carries `j` to
multiplication by `i`. -/
structure IsIsothermalChart (e : OpenPartialHomeomorph M ℂ) : Prop where
  /-- An isothermal chart is a chart of the real `C¹` maximal atlas. -/
  mem_maximalAtlas : e ∈ maximalAtlas 𝓘(ℝ, ℂ) 1 M
  /-- The differential of an isothermal chart carries `j` to multiplication by `i`. -/
  isPseudoholomorphicAt : ∀ x ∈ e.source, IsPseudoholomorphicAt j (ofComplexManifold ℂ ℂ) e x

namespace IsIsothermalChart

variable {j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) M} {e e' : OpenPartialHomeomorph M ℂ}
  {x : M} {z : ℂ}

/-- An isothermal chart is a differentiable open partial homeomorphism. -/
theorem mdifferentiable (he : IsIsothermalChart j e) : e.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
  mdifferentiable_of_mem_maximalAtlas he.mem_maximalAtlas

/-- In an isothermal chart, `j = i`: the differential of the chart carries `j` to multiplication
by `i`. -/
theorem mfderiv_apply_commute (he : IsIsothermalChart j e) (hx : x ∈ e.source)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x (j x v) =
      ofComplexManifold ℂ ℂ (e x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x v) :=
  (he.isPseudoholomorphicAt x hx).mfderiv_apply_commute v

/-- The inverse of an isothermal chart is pseudoholomorphic at every point of its target, from
multiplication by `i` to `j`. -/
theorem isPseudoholomorphicAt_symm (he : IsIsothermalChart j e) (hz : z ∈ e.target) :
    IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) j e.symm z :=
  he.mdifferentiable.isPseudoholomorphicAt_symm hz (he.isPseudoholomorphicAt _ (e.map_target hz))

/-- **The transition between two isothermal charts is holomorphic.** Its differential commutes
with multiplication by `i`, which is the Cauchy–Riemann equation. -/
theorem differentiableOn_symm_trans (he : IsIsothermalChart j e) (he' : IsIsothermalChart j e') :
    DifferentiableOn ℂ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source :=
  he.mdifferentiable.2.differentiableOn_symm_trans_of_isPseudoholomorphicAt
    he.isPseudoholomorphicAt he'.isPseudoholomorphicAt

/-- **The transition between two isothermal charts is analytic.** -/
theorem analyticOnNhd_symm_trans (he : IsIsothermalChart j e) (he' : IsIsothermalChart j e') :
    AnalyticOnNhd ℂ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source :=
  (he.differentiableOn_symm_trans he').analyticOnNhd (e.symm ≫ₕ e').open_source

end IsIsothermalChart

/-- Complex conjugation is not an isothermal chart of `ℂ` for multiplication by `i`: its
differential anticommutes with `i`. This is a check that isothermal charts preserve orientation
and are not merely conformal. -/
theorem not_isIsothermalChart_conj :
    ¬ IsIsothermalChart (ofComplexManifold ℂ ℂ)
      Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph := by
  intro h
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph 0 =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    rw [mfderiv_eq_fderiv]
    simp only [mfld_simps, ContinuousLinearEquiv.coe_toHomeomorph]
    exact Complex.conjCLE.fderiv
  have h1 := h.mfderiv_apply_commute (mem_univ 0) (1 : ℂ)
  rw [hd] at h1
  -- Read both sides of `h1` through `ofComplexManifold_apply`: the tangent spaces of `ℂ` are `ℂ`,
  -- on which `ofComplexManifold ℂ ℂ` is multiplication by `i`.
  have h2 : Complex.conjCLE (Complex.I • (1 : ℂ)) = Complex.I • Complex.conjCLE (1 : ℂ) :=
    (congrArg Complex.conjCLE (ofComplexManifold_apply (E := ℂ) 0 1).symm).trans
      (h1.trans (ofComplexManifold_apply (E := ℂ) _ _))
  rw [Complex.conjCLE_apply, Complex.conjCLE_apply] at h2
  norm_num [Complex.ext_iff] at h2

/-! ### The complex curve of an almost complex surface -/

/-- Read in a chart of the atlas, an almost complex structure squares to `-1` on the chart
target. -/
private theorem ContMDiffAlmostComplexStructure.chartPushforward_chartAt_apply_apply {n : ℕ∞}
    (J : ContMDiffAlmostComplexStructure 𝓘(ℝ, ℂ) n M) (x : M) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) (v : ℂ) :
    J.chartPushforward (chartAt ℂ x) z (J.chartPushforward (chartAt ℂ x) z v) = -v :=
  J.chartPushforward_apply_chartPushforward_apply _ hz
    (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) ((chartAt ℂ x).map_target hz))
    (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hz) v

/-- Planar coordinates `e` in which `J`, read in a chart `q` of the real `C¹` maximal atlas, is
`i` give the chart `q.trans e`, whose differential carries `J` to multiplication by `i`. -/
private theorem ContMDiffAlmostComplexStructure.mfderiv_trans_apply_of_fderiv_comp {n : ℕ∞}
    (J : ContMDiffAlmostComplexStructure 𝓘(ℝ, ℂ) n M) {q : OpenPartialHomeomorph M ℂ}
    (hq : q ∈ maximalAtlas 𝓘(ℝ, ℂ) 1 M) {e : OpenPartialHomeomorph ℂ ℂ}
    (he : ∀ z ∈ e.source, ContDiffAt ℝ 1 e z)
    (hlin : ∀ z ∈ e.source, ∀ v,
      fderiv ℝ e z (J.chartPushforward q z v) = Complex.I * fderiv ℝ e z v)
    {y : M} (hy : y ∈ (q.trans e).source) (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (q.trans e) y (J y v) =
      ofComplexManifold ℂ ℂ (q.trans e y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (q.trans e) y v) := by
  rw [OpenPartialHomeomorph.trans_source] at hy
  have hqd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q y := mdifferentiableAt_of_mem_maximalAtlas hq hy.1
  have hed : HasFDerivAt e (fderiv ℝ e (q y)) (q y) :=
    ((he _ hy.2).differentiableAt one_ne_zero).hasFDerivAt
  -- The derivative of `q` carries `J` to `J` read in `q`, which `e` carries to `i`.
  have hcomm := J.mfderiv_comp_toEndomorphism q hy.1 hqd
    (mdifferentiableAt_symm_of_mem_maximalAtlas hq (q.map_source hy.1))
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (q.trans e) y =
      (fderiv ℝ e (q y)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q y) :=
    (hed.hasMFDerivAt.comp y hqd.hasMFDerivAt).mfderiv
  rw [hd]
  -- The last step is elaborated late, so that its tangent-space type is read as `ℂ`.
  calc _ = fderiv ℝ e (q y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q y (J y v)) :=
        ContinuousLinearMap.comp_apply _ _ _
    _ = fderiv ℝ e (q y) (J.chartPushforward q (q y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q y v)) :=
        congrArg _ (DFunLike.congr_fun hcomm v)
    _ = Complex.I * fderiv ℝ e (q y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q y v) := hlin _ hy.2 _
    _ = _ := by exact (ofComplexManifold_apply (E := ℂ) (M := ℂ) _ _).symm


variable (j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) M)

/-- Planar isothermal coordinates pull back through a chart of the real maximal atlas. -/
private theorem isIsothermalChart_trans_of_fderiv_comp {q : OpenPartialHomeomorph M ℂ}
    (hq : q ∈ maximalAtlas 𝓘(ℝ, ℂ) 1 M) {e : OpenPartialHomeomorph ℂ ℂ}
    (he : ∀ z ∈ e.source, ContDiffAt ℝ 1 e z)
    (hes : ∀ z ∈ e.target, ContDiffAt ℝ 1 e.symm z)
    (hlin : ∀ z ∈ e.source, ∀ v,
      fderiv ℝ e z (j.chartPushforward q z v) = Complex.I * fderiv ℝ e z v) :
    IsIsothermalChart j (q.trans e) := by
  have hA := trans_mem_maximalAtlas_of_contDiffAt hq he hes
  refine ⟨hA, fun y hy ↦ isPseudoholomorphicAt_of_hasMFDerivAt
    (mdifferentiableAt_of_mem_maximalAtlas hA hy).hasMFDerivAt fun w ↦ ?_⟩
  simpa only [toContMDiff_apply] using (j.toContMDiff ⊤).mfderiv_trans_apply_of_fderiv_comp hq he
    (by simpa only [toContMDiff_chartPushforward] using hlin) hy w

/-- Smooth planar coordinates give smooth isothermal charts on the original surface. -/
private theorem SmoothAlmostComplexStructure.exists_smooth_isIsothermalChart (x : M) :
    ∃ e : OpenPartialHomeomorph M ℂ, IsIsothermalChart j e ∧ x ∈ e.source ∧
      e ∈ maximalAtlas 𝓘(ℝ, ℂ) ∞ M := by
  set q := chartAt ℂ x
  have hxq : x ∈ q.source := mem_chart_source ℂ x
  have hJ : ContDiffOn ℝ ∞ (j.chartPushforward q) q.target :=
    j.contDiffOn_chartPushforward contMDiffOn_chart contMDiffOn_chart_symm
  obtain ⟨e, hxe, -, -, he, hes, hlin⟩ :=
    Beltrami.exists_centered_smooth_isothermal_chart hJ q.open_target (q.map_source hxq)
      (fun z hz v ↦ by
        simpa only [toContMDiff_chartPushforward] using
          (j.toContMDiff ⊤).chartPushforward_chartAt_apply_apply x hz v)
  have hA : q.trans e ∈ maximalAtlas 𝓘(ℝ, ℂ) ∞ M :=
    trans_mem_maximalAtlas_of_contDiffAt (chart_mem_maximalAtlas x)
      (fun z hz ↦ he.contDiffAt (e.open_source.mem_nhds hz))
      (fun z hz ↦ hes.contDiffAt (e.open_target.mem_nhds hz))
  refine ⟨q.trans e, isIsothermalChart_trans_of_fderiv_comp j (chart_mem_maximalAtlas x)
    (fun z hz ↦ (he.contDiffAt (e.open_source.mem_nhds hz)).of_le (by simp))
    (fun z hz ↦ (hes.contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)) hlin,
    ⟨hxq, hxe⟩, hA⟩

/-- **Isothermal charts exist.** Every smooth almost complex structure `j` on a real surface has
isothermal charts: every point `x` lies in the source of a chart of the real `C¹` maximal atlas in
which `j = i`. Read in a chart of `M`, `j` is a smooth field of complex structures on the plane,
and the Beltrami equation straightens it
(`TauCeti.Beltrami.exists_isothermal_chart_of_contDiffAt_of_sq_eq_neg_one`). So every
almost complex structure in real dimension two is integrable: `IsothermalSurface j` is a complex
curve. -/
theorem SmoothAlmostComplexStructure.exists_isIsothermalChart (x : M) :
    ∃ e : OpenPartialHomeomorph M ℂ, IsIsothermalChart j e ∧ x ∈ e.source := by
  obtain ⟨e, he, hx, -⟩ := j.exists_smooth_isIsothermalChart x
  exact ⟨e, he, hx⟩

/-- The isothermal charts of a smooth almost complex structure cover the surface. -/
theorem SmoothAlmostComplexStructure.iUnion_source_isIsothermalChart :
    ⋃ e : {e : OpenPartialHomeomorph M ℂ // IsIsothermalChart j e}, e.val.source = univ :=
  iUnion_eq_univ_iff.2 fun x ↦
    let ⟨e, he, hx⟩ := j.exists_isIsothermalChart x
    ⟨⟨e, he⟩, hx⟩

variable {j} in
/-- Every isothermal chart belongs to the smooth maximal atlas: its transitions with smooth
isothermal charts are holomorphic. -/
theorem IsIsothermalChart.mem_maximalAtlas_infty
    {e : OpenPartialHomeomorph M ℂ} (he : IsIsothermalChart j e) :
    e ∈ maximalAtlas 𝓘(ℝ, ℂ) ∞ M := by
  apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · intro x hx
    obtain ⟨e', he', hx', hA⟩ := j.exists_smooth_isIsothermalChart x
    have hT : ContDiffOn ℝ ∞ (e'.symm.trans e) (e'.symm.trans e).source :=
      ((he'.differentiableOn_symm_trans he).contDiffOn
        (e'.symm.trans e).open_source).restrict_scalars ℝ
    have hxT : e' x ∈ (e'.symm.trans e).source :=
      e'.toPartialEquiv.mem_symm_trans_source hx' hx
    have hTc := (hT.contDiffAt ((e'.symm.trans e).open_source.mem_nhds hxT)).contMDiffAt
    refine ((hTc.comp x (contMDiffAt_of_mem_maximalAtlas hA hx')).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [e'.open_source.mem_nhds hx'] with y hy
    simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans, e'.left_inv hy]
  · intro z hz
    obtain ⟨e', he', hx', hA⟩ := j.exists_smooth_isIsothermalChart (e.symm z)
    have hT : ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source :=
      ((he.differentiableOn_symm_trans he').contDiffOn
        (e.symm.trans e').open_source).restrict_scalars ℝ
    have hzT : z ∈ (e.symm.trans e').source := ⟨hz, hx'⟩
    have hTc := (hT.contDiffAt ((e.symm.trans e').open_source.mem_nhds hzT)).contMDiffAt
    have hEc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e'.symm ((e.symm.trans e') z) := by
      simpa using contMDiffAt_symm_of_mem_maximalAtlas hA (e'.map_source hx')
    refine ((hEc.comp z hTc).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(e.symm.trans e').open_source.mem_nhds hzT] with w hw
    exact (e'.left_inv hw.2).symm

/-- **Isothermal charts of finite order.** Let `J` be an almost complex structure of class
`C^(k+1)` on a real surface. Every point `x` lies in the source of a chart `e` of the `C^(k+1)`
maximal atlas in which `J = i`: at every point of its source, the differential of `e` carries `J`
to multiplication by `i`, the structure `ofComplexManifold ℂ ℂ` of the plane. Read in a chart of
`M`, `J` is a `C^(k+1)` field of complex structures on the plane, which the Beltrami equation
straightens (`TauCeti.Beltrami.exists_isothermal_chart_finite_order`). -/
theorem ContMDiffAlmostComplexStructure.exists_isothermal_chart {k : ℕ}
    (J : ContMDiffAlmostComplexStructure 𝓘(ℝ, ℂ) (k + 1 : ℕ) M) (x : M) :
    ∃ e : OpenPartialHomeomorph M ℂ, e ∈ maximalAtlas 𝓘(ℝ, ℂ) (k + 1 : ℕ) M ∧ x ∈ e.source ∧
      ∀ y ∈ e.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y (J y v) =
          ofComplexManifold ℂ ℂ (e y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y v) := by
  set q := chartAt ℂ x
  have hxq : x ∈ q.source := mem_chart_source ℂ x
  have hqx : q.target ∈ 𝓝 (q x) := q.open_target.mem_nhds (q.map_source hxq)
  have hJ : ContDiffOn ℝ (k + 1 : ℕ) (J.chartPushforward q) q.target :=
    J.contDiffOn_chartPushforward (r := ⊤) contMDiffOn_chart contMDiffOn_chart_symm le_top
  -- Straighten `J` read in the chart `q`.
  obtain ⟨e, hxe, -, he, hinv, hlin⟩ := Beltrami.exists_isothermal_chart_finite_order k
    (hJ.contDiffAt hqx)
    (eventually_of_mem hqx fun z hz v ↦ J.chartPushforward_chartAt_apply_apply x hz v)
  have hes := e.contDiffOn_symm_of_isInvertible_fderiv he hinv
  exact ⟨q.trans e, trans_mem_maximalAtlas_of_contDiffAt (chart_mem_maximalAtlas x)
    (fun z hz ↦ he.contDiffAt (e.open_source.mem_nhds hz))
    (fun z hz ↦ hes.contDiffAt (e.open_target.mem_nhds hz)), ⟨hxq, hxe⟩,
    fun y hy v ↦ J.mfderiv_trans_apply_of_fderiv_comp (chart_mem_maximalAtlas x)
      (fun z hz ↦ (he.contDiffAt (e.open_source.mem_nhds hz)).of_le (by simp)) hlin hy v⟩

/-- **Hölder isothermal charts.** Suppose a real surface has a `C^ℓ` almost complex structure
`J` and the `ℓ`-th derivative of `J` read in a `C^(ℓ+1)` chart `q` is `α`-Hölder near `q x`,
where `0 < α < 1`. There is a centered chart `e` of the real `C^(ℓ+1)` maximal atlas at `x`
whose differential carries `J` to multiplication by `i`. Both transitions between `q` and `e`
are `C^(ℓ+1, α)` on their respective sources. This includes continuous Hölder structures
(`ℓ = 0`). -/
theorem ContMDiffAlmostComplexStructure.exists_isothermal_chart_ckHolder (ℓ : ℕ)
    (J : ContMDiffAlmostComplexStructure 𝓘(ℝ, ℂ) ℓ M) {q : OpenPartialHomeomorph M ℂ}
    (hq : q ∈ maximalAtlas 𝓘(ℝ, ℂ) (ℓ + 1 : ℕ) M) {x : M} (hx : x ∈ q.source)
    {U : Set ℂ} (hU : U ∈ 𝓝 (q x)) {α H : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith H α (iteratedFDeriv ℝ ℓ (J.chartPushforward q)) U) :
    ∃ e : OpenPartialHomeomorph M ℂ, e ∈ maximalAtlas 𝓘(ℝ, ℂ) (ℓ + 1 : ℕ) M ∧
      x ∈ e.source ∧ e x = 0 ∧ e.source ⊆ q.source ∧
      let t := q.symm.trans e
      t.source ⊆ U ∧ ContDiffOn ℝ (ℓ + 1 : ℕ) t t.source ∧
        ContDiffOn ℝ (ℓ + 1 : ℕ) t.symm t.target ∧
        (∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ (ℓ + 1) t) t.source) ∧
        (∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ (ℓ + 1) t.symm) t.target) ∧
        ∀ y ∈ e.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y (J y v) =
            ofComplexManifold ℂ ℂ (e y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y v) := by
  have hq₁ : q ∈ maximalAtlas 𝓘(ℝ, ℂ) 1 M :=
    maximalAtlas_subset_of_le (by exact_mod_cast Nat.le_add_left 1 ℓ) hq
  have hJ : ContDiffOn ℝ ℓ (J.chartPushforward q) q.target :=
    J.contDiffOn_chartPushforward (r := (ℓ + 1 : ℕ)) (contMDiffOn_of_mem_maximalAtlas hq)
      (contMDiffOn_symm_of_mem_maximalAtlas hq) (by exact_mod_cast Nat.le_refl (ℓ + 1))
  obtain ⟨w, hxw, hw0, hwU, hw, hws, ⟨K, hK⟩, ⟨L, hL⟩, hlin⟩ :=
    Beltrami.exists_isothermal_chart_ckHolder ℓ hα0 hα1
      (inter_mem hU (q.open_target.mem_nhds (q.map_source hx)))
      (hJ.mono inter_subset_right) (hH.mono inter_subset_left)
      (fun z hz v ↦ J.chartPushforward_apply_chartPushforward_apply q hz.2
        (mdifferentiableAt_of_mem_maximalAtlas hq₁ (q.map_target hz.2))
        (mdifferentiableAt_symm_of_mem_maximalAtlas hq₁ hz.2) v)
  have hwq : w.source ⊆ q.target := hwU.trans inter_subset_right
  have hA := trans_mem_maximalAtlas_of_contDiffAt hq
    (fun z hz ↦ hw.contDiffAt (w.open_source.mem_nhds hz))
    (fun z hz ↦ hws.contDiffAt (w.open_target.mem_nhds hz))
  have hw₁ (z : ℂ) (hz : z ∈ w.source) : ContDiffAt ℝ 1 w z :=
    (hw.contDiffAt (w.open_source.mem_nhds hz)).of_le (by exact_mod_cast Nat.le_add_left 1 ℓ)
  let t := q.symm.trans (q.trans w)
  have htw : w ≈ t := by
    have h := OpenPartialHomeomorph.EqOnSource.trans' q.symm_trans_self
      (OpenPartialHomeomorph.eqOnSource_refl w)
    rw [OpenPartialHomeomorph.trans_assoc, OpenPartialHomeomorph.ofSet_trans,
      OpenPartialHomeomorph.restr_eq_of_source_subset hwq] at h
    exact Setoid.symm h
  refine ⟨q.trans w, hA, ⟨hx, hxw⟩, hw0, fun _ hy ↦ hy.1, ?_⟩
  -- The conclusion binds the transition from `q` to `q.trans w`, named `t` above.
  change t.source ⊆ U ∧ _
  rw [← htw.source_eq, ← htw.target_eq]
  exact ⟨hwU.trans inter_subset_left, hw.congr htw.eqOn.symm, hws.congr htw.symm_eqOn_target.symm,
    ⟨K, hK.iteratedFDeriv_congr (Filter.eventuallyEq_of_mem
      (w.open_source.mem_nhdsSet.2 Subset.rfl) htw.eqOn)⟩,
    ⟨L, hL.iteratedFDeriv_congr (Filter.eventuallyEq_of_mem
      (w.open_target.mem_nhdsSet.2 Subset.rfl) htw.symm_eqOn_target)⟩,
    fun _ hy ↦ J.mfderiv_trans_apply_of_fderiv_comp hq₁ hw₁ hlin hy⟩

/-- The surface `M` with the complex charted space structure given by the isothermal charts of
`j`, a copy of `M` through `IsothermalSurface.homeomorph`. It is a complex analytic curve. -/
structure IsothermalSurface (j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) M) where
  /-- The point of `IsothermalSurface j` corresponding to a point of `M`. -/
  ofSurface ::
  /-- The point of `M` corresponding to a point of `IsothermalSurface j`. -/
  toSurface : M

namespace IsothermalSurface

instance instTopologicalSpace : TopologicalSpace (IsothermalSurface j) :=
  TopologicalSpace.induced toSurface ‹_›

/-- The isothermal surface of `j` is homeomorphic to `M`, through the identity. -/
def homeomorph : IsothermalSurface j ≃ₜ M where
  toFun := toSurface
  invFun := ofSurface
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp]
theorem homeomorph_apply (p : IsothermalSurface j) : homeomorph j p = p.toSurface :=
  (rfl)

@[simp]
theorem homeomorph_symm_apply (x : M) : (homeomorph j).symm x = ofSurface x :=
  (rfl)

/-- The isothermal surface of `j` is charted by the isothermal charts of `j`. -/
instance instChartedSpace : ChartedSpace ℂ (IsothermalSurface j) where
  atlas := (homeomorph j).transOpenPartialHomeomorph '' {e | IsIsothermalChart j e}
  chartAt p := (homeomorph j).transOpenPartialHomeomorph
    (j.exists_isIsothermalChart p.toSurface).choose
  mem_chart_source p := by
    simpa using (j.exists_isIsothermalChart p.toSurface).choose_spec.2
  chart_mem_atlas p :=
    ⟨_, (j.exists_isIsothermalChart p.toSurface).choose_spec.1, rfl⟩

variable {j} in
/-- The charts of the isothermal surface of `j` are exactly the isothermal charts of `j`, read
through `homeomorph`. -/
theorem mem_atlas_iff {c : OpenPartialHomeomorph (IsothermalSurface j) ℂ} :
    c ∈ atlas ℂ (IsothermalSurface j) ↔
      ∃ e, IsIsothermalChart j e ∧ c = (homeomorph j).transOpenPartialHomeomorph e :=
  ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩, fun ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩

variable {j} in
/-- An isothermal chart of `j`, read through `homeomorph`, is a chart of the isothermal surface
of `j`. -/
theorem transOpenPartialHomeomorph_mem_atlas {e : OpenPartialHomeomorph M ℂ}
    (he : IsIsothermalChart j e) :
    (homeomorph j).transOpenPartialHomeomorph e ∈ atlas ℂ (IsothermalSurface j) :=
  mem_atlas_iff.2 ⟨e, he, rfl⟩

variable {j} in
/-- A chart of the isothermal surface of `j`, read on `M` through `homeomorph`, is an isothermal
chart of `j`; for instance `chartAt ℂ p`. -/
theorem isIsothermalChart_symm_transOpenPartialHomeomorph
    {c : OpenPartialHomeomorph (IsothermalSurface j) ℂ} (hc : c ∈ atlas ℂ (IsothermalSurface j)) :
    IsIsothermalChart j ((homeomorph j).symm.transOpenPartialHomeomorph c) := by
  obtain ⟨e, he, rfl⟩ := mem_atlas_iff.1 hc
  rwa [Homeomorph.symm_transOpenPartialHomeomorph_transOpenPartialHomeomorph]

/-- **The isothermal charts form a complex analytic atlas.** -/
instance instIsManifold : IsManifold 𝓘(ℂ) ω (IsothermalSurface j) := by
  refine (homeomorph j).isManifold_of_isPseudoholomorphicAt (J := j) ?_
  intro c hc
  obtain ⟨e, he, hce⟩ := mem_atlas_iff.mp hc
  exact ⟨e, hce, he.mdifferentiable.2, he.isPseudoholomorphicAt⟩

/-! ### The isothermal surface carries `j` -/

/-- The identity from the isothermal surface of `j` to `M` is a smooth real map. -/
theorem contMDiff_homeomorph : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (homeomorph j) := by
  intro p
  obtain ⟨e, he, hx⟩ := j.exists_isIsothermalChart p.toSurface
  set c := (homeomorph j).transOpenPartialHomeomorph e
  have hc : c ∈ maximalAtlas 𝓘(ℝ, ℂ) ∞ (IsothermalSurface j) :=
    subset_maximalAtlas (transOpenPartialHomeomorph_mem_atlas he)
  -- Near `p`, the identity is the inverse of `e` after the chart `c`.
  exact ((contMDiffAt_symm_of_mem_maximalAtlas he.mem_maximalAtlas_infty (e.map_source hx)).comp p
    (contMDiffAt_of_mem_maximalAtlas hc (by simpa [c] using hx)))
    |>.congr_of_eventuallyEq ((homeomorph j).eventuallyEq_symm_comp_transOpenPartialHomeomorph hx)

/-- The identity from `M` to the isothermal surface of `j` is a smooth real map. -/
theorem contMDiff_homeomorph_symm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (homeomorph j).symm := by
  intro x
  obtain ⟨e, he, hx⟩ := j.exists_isIsothermalChart x
  set c := (homeomorph j).transOpenPartialHomeomorph e
  have hc : c ∈ maximalAtlas 𝓘(ℝ, ℂ) ∞ (IsothermalSurface j) :=
    subset_maximalAtlas (transOpenPartialHomeomorph_mem_atlas he)
  -- Near `x`, the identity is the inverse of the chart `c` after `e`.
  exact ((contMDiffAt_symm_of_mem_maximalAtlas hc (by simpa [c] using e.map_source hx)).comp x
    (contMDiffAt_of_mem_maximalAtlas he.mem_maximalAtlas_infty hx))
    |>.congr_of_eventuallyEq
      ((homeomorph j).symm_eventuallyEq_symm_transOpenPartialHomeomorph_comp hx)

/-- The identity from the isothermal surface of `j` to `M`, as a smooth real diffeomorphism. -/
def diffeomorph : IsothermalSurface j ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M where
  toEquiv := (homeomorph j).toEquiv
  contMDiff_toFun := contMDiff_homeomorph j
  contMDiff_invFun := contMDiff_homeomorph_symm j

@[simp]
theorem coe_diffeomorph : ⇑(diffeomorph j) = homeomorph j :=
  (rfl)

@[simp]
theorem coe_diffeomorph_symm : ⇑(diffeomorph j).symm = (homeomorph j).symm :=
  (rfl)

/-- **The induced almost complex structure is `j`.** The identity from the isothermal surface of
`j` to `M` is pseudoholomorphic from `ofComplexManifold` to `j`. -/
theorem isPseudoholomorphic_homeomorph :
    IsPseudoholomorphic (ofComplexManifold ℂ (IsothermalSurface j)) j (homeomorph j) := by
  rw [isPseudoholomorphic_iff]
  intro p
  obtain ⟨e, he, hx⟩ := j.exists_isIsothermalChart p.toSurface
  set c := (homeomorph j).transOpenPartialHomeomorph e
  have hc := transOpenPartialHomeomorph_mem_atlas he
  have hcp : IsPseudoholomorphicAt (ofComplexManifold ℂ (IsothermalSurface j))
      (ofComplexManifold ℂ ℂ) c p :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2
      (mdifferentiableAt_atlas hc (by simpa [c] using hx))
  exact (IsPseudoholomorphicAt.comp (u := c) (x := p)
    (he.isPseudoholomorphicAt_symm (e.map_source hx)) hcp).congr_of_eventuallyEq
    ((homeomorph j).eventuallyEq_symm_comp_transOpenPartialHomeomorph hx)

/-- **The induced almost complex structure is `j`.** The identity from `M` to the isothermal
surface of `j` is pseudoholomorphic from `j` to `ofComplexManifold`. -/
theorem isPseudoholomorphic_homeomorph_symm :
    IsPseudoholomorphic j (ofComplexManifold ℂ (IsothermalSurface j)) (homeomorph j).symm := by
  rw [isPseudoholomorphic_iff]
  intro x
  obtain ⟨e, he, hx⟩ := j.exists_isIsothermalChart x
  set c := (homeomorph j).transOpenPartialHomeomorph e
  have hc := transOpenPartialHomeomorph_mem_atlas he
  have hcz : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ)
      (ofComplexManifold ℂ (IsothermalSurface j)) c.symm (e x) :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2 (mdifferentiableAt_atlas_symm hc
      (by simpa [c] using e.map_source hx))
  exact (IsPseudoholomorphicAt.comp (v := c.symm) hcz (he.isPseudoholomorphicAt x hx))
    |>.congr_of_eventuallyEq
      ((homeomorph j).symm_eventuallyEq_symm_transOpenPartialHomeomorph_comp hx)

end IsothermalSurface

end

/-! ### Complex curves -/

section ComplexCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  {e : OpenPartialHomeomorph X ℂ}

/-- **On a complex curve, the isothermal charts are the holomorphic charts.** A chart is isothermal
for the almost complex structure of the complex curve exactly when it is a chart of the
holomorphic maximal atlas. -/
theorem isIsothermalChart_ofComplexManifold_iff :
    IsIsothermalChart (ofComplexManifold ℂ X) e ↔ e ∈ maximalAtlas 𝓘(ℂ) 1 X := by
  refine ⟨fun he ↦ e.mem_maximalAtlas_of_contMDiffOn_symm ?_, fun he ↦
    ⟨IsManifold.maximalAtlas_subset_restrictScalars ℝ he, fun x hx ↦
      isPseudoholomorphicAt_ofComplexManifold_iff.2 (mdifferentiableAt_of_mem_maximalAtlas he hx)⟩⟩
  refine MDifferentiableOn.contMDiffOn (fun z hz ↦ ?_) e.open_target
  exact (isPseudoholomorphicAt_ofComplexManifold_iff.1
    (he.isPseudoholomorphicAt_symm hz)).mdifferentiableWithinAt

/-- **The isothermal surface of a complex curve is the complex curve.** The identity from the
isothermal surface of the almost complex structure of a complex curve `X` to `X` is a
biholomorphism. -/
def IsothermalSurface.biholomorph :
    IsothermalSurface (ofComplexManifold ℂ X) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X where
  toEquiv := (homeomorph (ofComplexManifold ℂ X)).toEquiv
  contMDiff_toFun := MDifferentiable.contMDiff (isPseudoholomorphic_ofComplexManifold_iff.1
    (isPseudoholomorphic_homeomorph (ofComplexManifold ℂ X)))
  contMDiff_invFun := MDifferentiable.contMDiff (isPseudoholomorphic_ofComplexManifold_iff.1
    (isPseudoholomorphic_homeomorph_symm (ofComplexManifold ℂ X)))

@[simp]
theorem IsothermalSurface.coe_biholomorph :
    ⇑(biholomorph (X := X)) = homeomorph (ofComplexManifold ℂ X) :=
  (rfl)

@[simp]
theorem IsothermalSurface.coe_biholomorph_symm :
    ⇑(biholomorph (X := X)).symm = (homeomorph (ofComplexManifold ℂ X)).symm :=
  (rfl)

end ComplexCurve

end TauCeti
