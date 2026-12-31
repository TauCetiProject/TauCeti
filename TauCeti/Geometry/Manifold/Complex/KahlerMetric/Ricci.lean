/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Smooth
public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Determinant
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The Ricci form of a Hermitian metric

Let `g` be a smooth Hermitian metric on a complex manifold `M` of dimension `n`, with fundamental
form `ω`. In holomorphic coordinates `z`, let `H` be the matrix of the metric
(`Bundle.ContMDiffRiemannianMetric.metricMatrix`). The **Ricci form** of `g` is the real (1,1)-form

  `Ric(ω) = -i∂∂bar log det H`.

In other coordinates `det H` is multiplied by `|J|²` for the holomorphic, nonvanishing Jacobian
determinant `J`, and `log |J|²` is pluriharmonic, so the forms given by the various charts agree
and define a closed form on `M`. When `g` is Kähler this is the Ricci form of Kähler geometry; for a
general Hermitian metric it is the (first) Chern–Ricci form, `i` times the curvature of the metric
induced by `g` on the anticanonical bundle `Λⁿ TM`. No Kähler hypothesis is needed here.

The form depends on `g` only through its volume form: if another Hermitian metric has the
fundamental form `ω'` with `ω'^n = e^F ω^n`, then `Ric(ω') = Ric(ω) - i∂∂bar F`. For
`ω' = ω + i∂∂bar φ` this turns prescribing the Ricci form in a Kähler class into the complex
Monge–Ampère equation. In particular the Ricci form is unchanged when the metric is multiplied by
a positive constant.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.ricciForm`: the Ricci form of a Hermitian metric, as a smooth
  two-form.

## Main results

* `Bundle.ContMDiffRiemannianMetric.leviForm_logDet_apply_fderiv`: the complex Hessian of
  `log det H` is invariant under holomorphic changes of coordinates and of basis.
* `Bundle.ContMDiffRiemannianMetric.ricciForm_apply_mfderiv` and
  `Bundle.ContMDiffRiemannianMetric.val_ricciForm_apply_of_mem_maximalAtlas`: the Ricci form is
  `-i∂∂bar log det H` in every holomorphic parametrization, in particular in every holomorphic
  chart, and for every basis.
* `Bundle.ContMDiffRiemannianMetric.isClosed_ricciForm`: the Ricci form is closed.
* `Bundle.ContMDiffRiemannianMetric.ricciForm_apply_I_smul_I_smul`: the Ricci form has type (1,1).
* `Bundle.ContMDiffRiemannianMetric.mpullback_ricciForm`: the Ricci form is natural under
  holomorphic local isometries.
* `Bundle.ContMDiffRiemannianMetric.ricciForm_eq_sub_ddbarSmoothForm`: if `ω'^n = e^F ω^n`, then
  `Ric(ω') = Ric(ω) - i∂∂bar F`.
* `Bundle.ContMDiffRiemannianMetric.ricciForm_eq_of_inner_eq_smul`: the Ricci form is invariant
  under multiplication of the metric by a positive constant.

## References

* D. H. Phong, J. Song and J. Sturm, *Complex Monge–Ampère equations*, Section 2 (whose Ricci form
  is half of the one here).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Bundle.ContMDiffRiemannianMetric

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)

/-! ### Independence of the coordinates -/

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The inverse of a holomorphic chart is immersive on the chart target. -/
private theorem bijective_mfderiv_symm {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {w : E} (hw : w ∈ e.target) :
    Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm w) :=
  ((e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_restrictScalars ℝ he) hw).mfderivToContinuousLinearEquiv
      (by simp)).bijective

variable {g} in
include hg in
/-- **The complex Hessian of `log det H` does not depend on the coordinates.** Let `ψ` and `ψ₀` be
holomorphic immersive parametrizations of `M` related near `w` by a holomorphic map `τ`, that is
`ψ = ψ₀ ∘ τ`. Then the Levi form of `log det H` for the coordinates `ψ₀` and a basis `b₀`, on
the images of two vectors under the derivative of `τ`, is the Levi form of `log det H` for the
coordinates `ψ` and a basis `b`. -/
theorem leviForm_logDet_apply_fderiv (b b₀ : Basis ι ℂ E) {ψ ψ₀ : E → M} {τ : E → E} {w : E}
    (hψ₀ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ₀ (τ w)) (hτ : ContDiffAt ℂ ∞ τ w)
    (hψτ : ψ =ᶠ[𝓝 w] ψ₀ ∘ τ) (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w))
    (hinj₀ : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ₀ (τ w))) (u v : E) :
    leviForm (g.logDet b₀ ψ₀) (τ w) (fderiv ℂ τ w u) (fderiv ℂ τ w v) =
      leviForm (g.logDet b ψ) w u v := by
  -- The Jacobian determinant of `τ` in the two bases is holomorphic.
  let J : E → ℂ := fun y ↦ (LinearMap.toMatrix b b₀ (fderiv ℂ τ y).toLinearMap).det
  have hψ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ w :=
    (hψ₀.comp w hτ.contMDiffAt).congr_of_eventuallyEq hψτ
  have hJ : ContDiffAt ℂ 2 J w :=
    ContDiffAt.det_toMatrix_fderiv (hτ.of_le (WithTop.coe_le_coe.2 le_top)) b b₀
  -- `det H` in the coordinates `ψ` is `|J|²` times `det H` in the coordinates `ψ₀`.
  have hdet : ∀ᶠ y in 𝓝 w, (g.metricMatrix b ψ y).det.re =
      ‖J y‖ ^ 2 * (g.metricMatrix b₀ ψ₀ (τ y)).det.re := by
    filter_upwards [eventually_det_metricMatrix_eq hg b b₀ (hψ₀.of_le (by simp))
      (hτ.of_le (by simp)) hψτ] with y hy
    rw [hy, Complex.re_ofReal_mul]
  have hpos := det_metricMatrix_re_pos hg b.linearIndependent
    (hψ.mdifferentiableAt (by simp)) hinj
  have hpos₀ := det_metricMatrix_re_pos hg b₀.linearIndependent
    (hψ₀.mdifferentiableAt (by simp)) hinj₀
  have hJw : J w ≠ 0 := by
    intro h
    rw [hdet.self_of_nhds, h] at hpos
    simp at hpos
  have hD := contDiffAt_logDet hg b.linearIndependent hψ hinj
  have hD₀ := contDiffAt_logDet hg b₀.linearIndependent hψ₀ hinj₀
  have hre₀ : ∀ᶠ y in 𝓝 w, (g.metricMatrix b₀ ψ₀ (τ y)).det.re ≠ 0 := by
    have hc : ContinuousAt (fun z ↦ (g.metricMatrix b₀ ψ₀ z).det.re) (τ w) := by
      refine Complex.continuous_re.continuousAt.comp
        (g.contDiffAt_det_metricMatrix b₀ (w := τ w) ?_).continuousAt
      simpa only [modelWithCornersSelf_restrictScalars] using hψ₀.restrictScalars ℝ
    exact hτ.continuousAt.eventually (hc.eventually_ne hpos₀.ne')
  -- The two potentials differ by `log |J⁻¹|²`, whose Levi form vanishes.
  refine leviForm_comp_apply_of_eventuallyEq_add_log_norm_sq (h := fun y ↦ (J y)⁻¹)
    (hD₀.of_le (by simp)) (hτ.of_le (by simp)) (hD.of_le (by simp)) (hJ.inv hJw)
    (inv_ne_zero hJw) ?_ u v
  filter_upwards [hdet, hre₀, hJ.continuousAt.eventually_ne hJw] with y hy hy₀ hJy
  have hn : ‖J y‖ ^ 2 ≠ 0 := by simpa using hJy
  rw [comp_apply, Pi.add_apply, logDet_def, logDet_def, hy, norm_inv, inv_pow, Real.log_inv,
    Real.log_mul hn hy₀]
  ring

/-! ### The Ricci form -/

/-- The rough form underlying the Ricci form: at `x`, the form `-i∂∂bar log det H` in the preferred
chart at `x`. -/
private def ricciRoughForm : RoughForm 𝓘(ℝ, E) M ℝ 2 := fun x ↦
  -(ddbarForm E (g.logDet (finBasis ℂ E) (chartAt E x).symm) (chartAt E x x) :
    E [⋀^Fin 2]→L[ℝ] ℝ)

variable {g} in
include hg in
private theorem ricciRoughForm_apply_mfderiv (b : Basis ι ℂ E) {ψ : E → M} {w : E}
    (hψ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ w)
    (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) (u v : E) :
    g.ricciRoughForm (ψ w) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w v] =
      -ddbarForm E (g.logDet b ψ) w ![u, v] := by
  set c := chartAt E (ψ w)
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hcw : ψ w ∈ c.source := mem_chart_source E _
  let τ : E → E := c ∘ ψ
  have hτ : ContDiffAt ℂ ∞ τ w :=
    ((contMDiffAt_of_mem_maximalAtlas hc hcw).comp w hψ).contDiffAt
  have hτw : τ w ∈ c.target := c.map_source hcw
  have hψτ : ψ =ᶠ[𝓝 w] c.symm ∘ τ := by
    filter_upwards [hψ.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hcw)] with y hy
    exact (c.left_inv hy).symm
  have hinj₀ : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (τ w)) :=
    (bijective_mfderiv_symm hc hτw).injective
  -- The derivative of `ψ` is the derivative of its expression `τ` in the preferred chart.
  have hd (a : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w a = fderiv ℂ τ w a := by
    have hmd := hψ.mdifferentiableAt (by simp)
    refine (hmd.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ a).trans ?_
    have h : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w = fderiv ℂ τ w := by
      rw [hmd.mfderiv]
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, fderivWithin_univ, id_eq,
        Function.comp_id, extChartAt_coe, Function.id_comp]
      rfl
    exact DFunLike.congr_fun h a
  let e : Fin (finrank ℂ E) ≃ ι := (finBasis ℂ E).indexEquiv b
  have hL : g.logDet ((finBasis ℂ E).reindex e) c.symm = g.logDet (finBasis ℂ E) c.symm := by
    rw [Basis.coe_reindex, logDet_comp_equiv]
  have key (a a' : E) := leviForm_logDet_apply_fderiv hg b ((finBasis ℂ E).reindex e)
    (contMDiffAt_symm_of_mem_maximalAtlas hc hτw) hτ hψτ hinj hinj₀ a a'
  rw [hL] at key
  refine (congrArg₂ (fun a a' : E ↦ -(ddbarForm E (g.logDet (finBasis ℂ E) c.symm) (τ w)
    ![a, a'])) (hd u) (hd v)).trans ?_
  rw [ddbarForm_modelSpace_apply, ddbarForm_modelSpace_apply, key, key]

include hg in
/-- The rough Ricci form in the preferred chart at `x₀`. -/
private theorem inChartAt_ricciRoughForm (x₀ : M) {z : E} (hz : z ∈ (chartAt E x₀).target) :
    g.ricciRoughForm.inChartAt x₀ z =
      -(ddbarForm E (g.logDet (finBasis ℂ E) (chartAt E x₀).symm) z : E [⋀^Fin 2]→L[ℝ] ℝ) := by
  set c := chartAt E x₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z) :=
    (bijective_mfderiv_symm hc hz).injective
  refine _root_.ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [← FinVec.etaExpand_eq v]
  refine (RoughForm.inChartAt_apply _ x₀ z _).trans ?_
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  refine Eq.trans ?_ (ricciRoughForm_apply_mfderiv hg (finBasis ℂ E)
    (contMDiffAt_symm_of_mem_maximalAtlas hc hz) hinj (v 0) (v 1))
  refine congrArg (g.ricciRoughForm (c.symm z)) (funext fun i ↦ ?_)
  fin_cases i <;> rfl

include hg in
/-- The function `log det H` in the preferred chart at `x₀` is smooth on the chart target. -/
private theorem contDiffOn_logDet_chartAt (x₀ : M) :
    ContDiffOn ℝ ∞ (g.logDet (finBasis ℂ E) (chartAt E x₀).symm) (chartAt E x₀).target := by
  intro z hz
  have hc : chartAt E x₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M :=
    IsManifold.chart_mem_maximalAtlas _
  exact (contDiffAt_logDet hg (finBasis ℂ E).linearIndependent
    (contMDiffAt_symm_of_mem_maximalAtlas hc hz)
    (bijective_mfderiv_symm hc hz).injective).contDiffWithinAt

include hg in
private theorem isSmoothForm_ricciRoughForm : IsSmoothForm 𝓘(ℝ, E) ∞ g.ricciRoughForm := by
  refine IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x₀ ↦ ?_
  have hx := mem_chart_target E x₀
  have h := contDiffAt_ddbarForm
    ((contDiffOn_logDet_chartAt g hg x₀).contDiffAt ((chartAt E x₀).open_target.mem_nhds hx))
  refine (h.neg.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(chartAt E x₀).open_target.mem_nhds hx] with z hz
  exact g.inChartAt_ricciRoughForm hg x₀ hz

/-- The **Ricci form** `Ric(ω) = -i∂∂bar log det H` of a Hermitian metric `g` with fundamental form
`ω`, where `H` is the matrix of the metric in holomorphic coordinates. It is defined at `x` through
the preferred chart at `x`; any holomorphic coordinates and any basis give the same value
(`ricciForm_apply_mfderiv`). -/
def ricciForm : SmoothTwoForm 𝓘(ℝ, E) M :=
  ⟨g.ricciRoughForm, (g.isSmoothForm_ricciRoughForm hg).mem_smoothBundleForms⟩

/-- The defining formula of the Ricci form: at `x`, it is `-i∂∂bar log det H` in the preferred chart
at `x`. -/
theorem val_ricciForm_apply (x : M) :
    (g.ricciForm hg).val x =
      -(ddbarForm E (g.logDet (finBasis ℂ E) (chartAt E x).symm) (chartAt E x x) :
        E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (rfl)

variable {g}

/-- **The Ricci form in holomorphic coordinates.** Let `ψ : E → M` be holomorphic near `w` and
immersive at `w`, and let `b` be a basis of `E`. On the images of `u` and `v` under the derivative
of `ψ`, the Ricci form is `-(i∂∂bar log det H)(u, v)`, for the matrix `H` of the metric in the
coordinates `ψ` and the basis `b`. -/
theorem ricciForm_apply_mfderiv (b : Basis ι ℂ E) {ψ : E → M} {w : E}
    (hψ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ w)
    (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) (u v : E) :
    (g.ricciForm hg).val (ψ w)
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w v] =
      -ddbarForm E (g.logDet b ψ) w ![u, v] :=
  ricciRoughForm_apply_mfderiv hg b hψ hinj u v

/-- **The Ricci form is independent of the chart.** In every chart `e` of the holomorphic atlas and
for every basis `b`, it is `-i∂∂bar` of the function `log det H` of that chart. -/
theorem val_ricciForm_apply_of_mem_maximalAtlas (b : Basis ι ℂ E) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {x : M} (hx : x ∈ e.source) :
    (g.ricciForm hg).val x = -ddbarForm E (g.logDet b e.symm ∘ e) x := by
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ e.target, e.symm w = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  have hψ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e.symm w := contMDiffAt_symm_of_mem_maximalAtlas he hw
  have hbij := bijective_mfderiv_symm he hw
  have hL : ContDiffAt ℝ ∞ (g.logDet b e.symm) w :=
    contDiffAt_logDet hg b.linearIndependent hψ hbij.injective
  have hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (g.logDet b e.symm ∘ e) (e.symm w) := by
    refine ContMDiffAt.comp _ (I' := 𝓘(ℝ, E)) ?_ ((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_restrictScalars ℝ he) hx).of_le (by simp))
    rw [e.right_inv hw]
    exact (hL.of_le (by simp)).contMDiffAt
  have hcomp : (g.logDet b e.symm ∘ e) ∘ e.symm =ᶠ[𝓝 w] g.logDet b e.symm := by
    filter_upwards [e.open_target.mem_nhds hw] with y hy
    rw [comp_apply, comp_apply, e.right_inv hy]
  refine _root_.ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [← FinVec.etaExpand_eq v]
  obtain ⟨a, ha⟩ := hbij.surjective (v 0)
  obtain ⟨a', ha'⟩ := hbij.surjective (v 1)
  have h₁ := ricciForm_apply_mfderiv hg b hψ hbij.injective a a'
  have h₂ := ddbarForm_comp_apply hu (hψ.of_le (by simp)) a a'
  rw [ddbarForm_congr_of_eventuallyEq hcomp] at h₂
  rw [ha, ha'] at h₁ h₂
  exact h₁.trans (congrArg Neg.neg h₂)

/-- **The Ricci form is closed.** -/
theorem isClosed_ricciForm : (g.ricciForm hg).IsClosed := by
  refine (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).2 fun x ↦ ?_
  have hx := mem_chart_target E x
  set L := g.logDet (finBasis ℂ E) (chartAt E x).symm
  have hL : ContDiffOn ℝ ∞ (-L) (chartAt E x).target := (g.contDiffOn_logDet_chartAt hg x).neg
  have h : Filter.EventuallyEq (β := E [⋀^Fin 2]→L[ℝ] ℝ) (𝓝 (chartAt E x x))
      (RoughForm.inChartAt (g.ricciForm hg).val x) (ddbarForm E (-L)) := by
    filter_upwards [(chartAt E x).open_target.mem_nhds hx] with z hz
    rw [ddbarForm_neg]
    exact g.inChartAt_ricciRoughForm hg x hz
  rw [mextDeriv_eq_extDeriv_inChartAt, extChartAt_model_apply_eq_chartAt_apply]
  exact h.extDeriv_eq.trans (extDeriv_ddbarForm_eq_zero (chartAt E x).open_target hL hx)

/-- **The Ricci form has type (1,1)**: it is invariant under multiplication by `i`. -/
theorem ricciForm_apply_I_smul_I_smul (x : M) (v w : E) :
    (g.ricciForm hg).val x ![Complex.I • v, Complex.I • w] = (g.ricciForm hg).val x ![v, w] := by
  rw [val_ricciForm_apply]
  exact congrArg Neg.neg (ddbarForm_apply_I_smul _ _ v w)

/-! ### Naturality -/

/-- **The Ricci form is natural under holomorphic local isometries.** If a holomorphic map
`f : M → N` between complex manifolds of the same dimension carries the inner products of a
Hermitian metric `g` to those of a Hermitian metric `h`, then it pulls the Ricci form of `h` back
to that of `g`. -/
theorem mpullback_ricciForm {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℂ, E) ∞ N]
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : N ↦ TangentSpace 𝓘(ℝ, E) y)}
    (hh : ∀ y (v w : E), h.inner y (Complex.I • v) (Complex.I • w) = h.inner y v w)
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hfd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) f)
    (hinner : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      h.inner (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x w) =
        g.inner x v w) :
    SmoothForm.mpullback f hf (h.ricciForm hh) = g.ricciForm hg := by
  refine SmoothBundleForm.ext_eval₂ fun x v v' ↦ ?_
  have he : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ (chartAt E x).source := mem_chart_source E x
  generalize chartAt E x = e at he hx
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ e.target, e.symm w = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  let b := finBasis ℂ E
  have hψ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e.symm w := contMDiffAt_symm_of_mem_maximalAtlas he hw
  have hψℝ {y : E} (hy : y ∈ e.target) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y :=
    (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_restrictScalars ℝ he) hy).mdifferentiableAt (by simp)
  have hfℝ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) f := hf.mdifferentiable (by simp)
  have hbij := bijective_mfderiv_symm he hw
  have hcomp : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (f ∘ e.symm) w :=
    (hfd.contMDiff (e.symm w)).comp w hψ
  have hd (a : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ e.symm) w a =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (e.symm w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm w a) := by
    rw [mfderiv_comp w (hfℝ _) (hψℝ hw)]
    rfl
  -- The coordinates `f ∘ e.symm` on `N` are immersive, because `f` preserves positive norms.
  have hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ e.symm) w) := by
    refine (injective_iff_map_eq_zero _).2 fun (a : E) ha ↦ by_contra fun h0 ↦ ?_
    have hpos := g.coordinateForm_apply_self_pos hbij.injective h0
    rw [← coordinateForm_comp_of_inner_eq (hfℝ _) (hψℝ hw) (hinner _),
      h.coordinateForm_apply (f ∘ e.symm) w a a, ha, map_zero] at hpos
    exact lt_irrefl _ hpos
  have hL : h.logDet b (f ∘ e.symm) =ᶠ[𝓝 w] g.logDet b e.symm := by
    filter_upwards [e.open_target.mem_nhds hw] with y hy
    rw [logDet_def, logDet_def,
      metricMatrix_comp_of_inner_eq b (hfℝ _) (hψℝ hy) (hinner _)]
  obtain ⟨a, rfl⟩ := hbij.surjective v
  obtain ⟨a', rfl⟩ := hbij.surjective v'
  rw [SmoothForm.eval₂_mpullback, SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
  refine Eq.trans ?_ (ricciForm_apply_mfderiv hg b hψ hbij.injective a a').symm
  rw [← ddbarForm_congr_of_eventuallyEq hL, ← ricciForm_apply_mfderiv hh b hcomp hinj a a']
  exact (congrArg₂ (fun u u' : E ↦ (h.ricciForm hh).val (f (e.symm w)) ![u, u'])
    (hd a) (hd a')).symm

/-! ### The Ricci form and the volume form -/

variable {g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  (hg' : ∀ x (v w : E), g'.inner x (Complex.I • v) (Complex.I • w) = g'.inner x v w)

/-- **The Ricci form depends on the metric through its volume form.** If the fundamental forms `ω`
and `ω'` of two Hermitian metrics on a complex manifold of dimension `n` satisfy `ω'^n = e^F ω^n`
for a smooth function `F`, then `Ric(ω') = Ric(ω) - i∂∂bar F`. This applies in particular to a
Kähler metric with fundamental form `ω' = ω + i∂∂bar φ`. -/
theorem ricciForm_eq_sub_ddbarSmoothForm {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F)
    (h : ∀ x, ((g'.fundamentalForm hg').val x).wedgePow (finrank ℂ E) =
      Real.exp (F x) • ((g.fundamentalForm hg).val x).wedgePow (finrank ℂ E)) :
    g'.ricciForm hg' = g.ricciForm hg - ddbarSmoothForm F hF := by
  refine Subtype.ext (funext fun x ↦ ?_)
  set c := chartAt E x
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hx : c x ∈ c.target := mem_chart_target E x
  let b := finBasis ℂ E
  have hL : g'.logDet b c.symm =ᶠ[𝓝 (c x)] g.logDet b c.symm + F ∘ c.symm := by
    filter_upwards [c.open_target.mem_nhds hx] with z hz
    have hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) c.symm z :=
      (contMDiffAt_symm_of_mem_maximalAtlas hc hz).mdifferentiableAt (by simp)
    have hpos := det_metricMatrix_re_pos hg b.linearIndependent hψ
      (bijective_mfderiv_symm hc hz).injective
    rw [Pi.add_apply, logDet_def, logDet_def, comp_apply,
      det_metricMatrix_eq_mul_of_wedgePow_eq_smul hg hg' b hψ (h (c.symm z)),
      Complex.re_ofReal_mul, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, add_comm]
  have hFc : ContDiffAt ℝ 2 (F ∘ c.symm) (c x) :=
    ((hF x).of_le (by simp)).contDiffAt_comp_chartAt_symm
  have hLg : ContDiffAt ℝ 2 (g.logDet b c.symm) (c x) :=
    (((g.contDiffOn_logDet_chartAt hg x).contDiffAt (c.open_target.mem_nhds hx)).of_le (by simp))
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := ddbarForm E (g.logDet b c.symm) (c x)
  let B : E [⋀^Fin 2]→L[ℝ] ℝ := ddbarForm E F x
  have hA : (g'.ricciForm hg').val x = -(A + B) := by
    rw [val_ricciForm_apply, ddbarForm_congr_of_eventuallyEq hL,
      ddbarForm_add hLg.contMDiffAt hFc.contMDiffAt, ddbarForm_comp_chartAt_symm]
    rfl
  have hB : (g.ricciForm hg - ddbarSmoothForm F hF).val x = -A - B := by
    have hs : (g.ricciForm hg - ddbarSmoothForm F hF).val =
        (g.ricciForm hg).val - (ddbarSmoothForm F hF).val := AddSubgroupClass.coe_sub _ _
    rw [hs, val_ddbarSmoothForm]
    exact congrArg (· - B) (g.val_ricciForm_apply hg x)
  exact hA.trans (((neg_add A B).trans (sub_eq_add_neg (-A) B).symm).trans hB.symm)

/-- **The Ricci form is invariant under scaling.** Multiplying a Hermitian metric by a constant
`c > 0` does not change its Ricci form. -/
theorem ricciForm_eq_of_inner_eq_smul {c : ℝ} (hc : 0 < c)
    (h : ∀ x (v w : E), g'.inner x v w = c * g.inner x v w) :
    g'.ricciForm hg' = g.ricciForm hg := by
  refine Subtype.ext (funext fun x ↦ ?_)
  have he : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hx := (chartAt E x).open_target.mem_nhds (mem_chart_target E x)
  let k : ℝ := Fintype.card (Fin (finrank ℂ E)) * Real.log c
  have hL : g'.logDet (finBasis ℂ E) (chartAt E x).symm =ᶠ[𝓝 (chartAt E x x)]
      g.logDet (finBasis ℂ E) (chartAt E x).symm + fun _ ↦ k := by
    filter_upwards [hx] with z hz
    exact logDet_of_inner_eq_smul hg hc h (finBasis ℂ E).linearIndependent
      ((contMDiffAt_symm_of_mem_maximalAtlas he hz).mdifferentiableAt (by simp))
      (bijective_mfderiv_symm he hz).injective
  have hLg := ((g.contDiffOn_logDet_chartAt hg x).contDiffAt hx).of_le (m := 2) (by simp)
  rw [val_ricciForm_apply, val_ricciForm_apply, ddbarForm_congr_of_eventuallyEq hL,
    ddbarForm_add hLg.contMDiffAt contMDiffAt_const, ddbarForm_const, Pi.zero_apply, add_zero]

end Bundle.ContMDiffRiemannianMetric
