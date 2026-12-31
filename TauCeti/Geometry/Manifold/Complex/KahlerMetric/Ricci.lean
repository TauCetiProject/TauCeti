/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Smooth
public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Determinant
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.SelfModel
import TauCeti.Geometry.Manifold.MFDeriv.Germ
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.Scaling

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
* `Bundle.ContMDiffRiemannianMetric.ricciForm_apply_I_smul_I_smul` and
  `Bundle.ContMDiffRiemannianMetric.invariant_ricciForm`: the Ricci form has type (1,1).
* `Bundle.ContMDiffRiemannianMetric.mpullback_ricciForm`: the Ricci form is natural under
  holomorphic local isometries.
* `Bundle.ContMDiffRiemannianMetric.ricciForm_eq_sub_ddbarSmoothForm`: if `ω'^n = e^F ω^n`, then
  `Ric(ω') = Ric(ω) - i∂∂bar F`.
* `Bundle.ContMDiffRiemannianMetric.ricciForm_eq_of_inner_eq_smul`: metrics which are constant
  multiples of each other have the same Ricci form.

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

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- If `ψ = ψ₀ ∘ τ` near `w` is immersive at `w`, then so are `τ` at `w` and `ψ₀` at `τ w`, because
`τ` is a map between spaces of the same finite dimension. -/
private theorem injective_mfderiv_and_injective_fderiv_of_comp {ψ ψ₀ : E → M} {τ : E → E} {w : E}
    (hψ₀ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ₀ (τ w)) (hτ : DifferentiableAt ℂ τ w)
    (hψτ : ψ =ᶠ[𝓝 w] ψ₀ ∘ τ) (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ₀ (τ w)) ∧ Injective (fderiv ℂ τ w) := by
  have hcomp : ⇑(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ₀ ∘ τ) w) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ₀ (τ w) ∘ fderiv ℂ τ w := by
    funext a
    refine (mfderiv_comp_apply w (hψ₀.restrictScalars_modelWithCornersSelf ℝ)
      (hτ.restrictScalars ℝ).mdifferentiableAt a).trans ?_
    rw [mfderiv_eq_fderiv, hτ.fderiv_restrictScalars ℝ]
    -- Restricting the scalars of `fderiv ℂ τ w` does not change its values.
    rfl
  have h := hψτ.injective_mfderiv_iff.1 hinj
  rw [hcomp] at h
  have hτinj : Injective (fderiv ℂ τ w) := h.of_comp
  exact ⟨h.of_comp_right (LinearMap.injective_iff_surjective
    (f := (fderiv ℂ τ w).toLinearMap).1 hτinj), hτinj⟩

variable {g} in
include hg in
/-- **The complex Hessian of `log det H` does not depend on the coordinates.** Let `ψ` and `ψ₀` be
holomorphic parametrizations of `M` related near `w` by a holomorphic map `τ`, that is
`ψ = ψ₀ ∘ τ`, with `ψ` immersive at `w`. Then the Levi form of `log det H` for the coordinates `ψ₀`
and a basis `b₀`, on the images of two vectors under the derivative of `τ`, is the Levi form of
`log det H` for the coordinates `ψ` and a basis `b`. -/
theorem leviForm_logDet_apply_fderiv (b b₀ : Basis ι ℂ E) {ψ ψ₀ : E → M} {τ : E → E} {w : E}
    (hψ₀ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ₀ (τ w)) (hτ : ContDiffAt ℂ ∞ τ w)
    (hψτ : ψ =ᶠ[𝓝 w] ψ₀ ∘ τ) (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) (u v : E) :
    leviForm (g.logDet b₀ ψ₀) (τ w) (fderiv ℂ τ w u) (fderiv ℂ τ w v) =
      leviForm (g.logDet b ψ) w u v := by
  -- The Jacobian determinant of `τ` in the two bases is holomorphic.
  let J : E → ℂ := fun y ↦ (LinearMap.toMatrix b b₀ (fderiv ℂ τ y).toLinearMap).det
  have hψ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ w :=
    (hψ₀.comp w hτ.contMDiffAt).congr_of_eventuallyEq hψτ
  have hJ : ContDiffAt ℂ 2 J w :=
    ContDiffAt.det_toMatrix_fderiv (hτ.of_le (WithTop.coe_le_coe.2 le_top)) b b₀
  obtain ⟨hinj₀, hτinj⟩ := injective_mfderiv_and_injective_fderiv_of_comp
    (hψ₀.mdifferentiableAt (by simp)) (hτ.differentiableAt (by simp)) hψτ hinj
  have hJw : J w ≠ 0 :=
    (LinearEquiv.isUnit_det (.ofInjectiveEndo (fderiv ℂ τ w).toLinearMap hτinj) b b₀).ne_zero
  have hD := contDiffAt_logDet hg b.linearIndependent hψ hinj
  have hD₀ := contDiffAt_logDet hg b₀.linearIndependent hψ₀ hinj₀
  -- The two potentials differ by `log |J⁻¹|²`, whose Levi form vanishes.
  refine leviForm_comp_apply_of_eventuallyEq_add_log_norm_sq (h := fun y ↦ (J y)⁻¹)
    (hD₀.of_le (by simp)) (hτ.of_le (by simp)) (hD.of_le (by simp)) (hJ.inv hJw)
    (inv_ne_zero hJw) ?_ u v
  filter_upwards [eventually_logDet_eq hg b b₀ (hψ₀.of_le (by simp)) (hτ.of_le (by simp)) hψτ
    hinj] with y hy
  rw [comp_apply, Pi.add_apply, hy, norm_inv, inv_pow, Real.log_inv, add_neg_cancel_right]

/-! ### The Ricci form -/

/-- The rough form underlying the Ricci form: at `x`, the form `-i∂∂bar log det H` in the preferred
chart at `x`. -/
private def ricciRoughForm : RoughForm 𝓘(ℝ, E) M ℝ 2 := fun x ↦
  -(ddbarForm E (g.logDet (finBasis ℂ E) (chartAt E x).symm) (chartAt E x x) :
    E [⋀^Fin 2]→L[ℝ] ℝ)

/-- The value of the rough Ricci form on a pair of vectors of `E`. -/
private theorem ricciRoughForm_apply_vecCons (x : M) (v w : E) :
    g.ricciRoughForm x ![v, w] =
      -ddbarForm E (g.logDet (finBasis ℂ E) (chartAt E x).symm) (chartAt E x x) ![v, w] :=
  -- The form on the right is stated on `E`, which is by definition the tangent space of `M` at `x`.
  _root_.neg_apply (ddbarForm E (g.logDet (finBasis ℂ E) (chartAt E x).symm) (chartAt E x x) :
    E [⋀^Fin 2]→L[ℝ] ℝ) ![v, w]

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
  -- The derivative of `ψ` is the derivative of its expression `τ` in the preferred chart.
  have hd (a : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w a = fderiv ℂ τ w a := by
    have hmd := hψ.mdifferentiableAt (by simp)
    refine (hmd.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ a).trans ?_
    have h : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w = fderiv ℂ τ w := by
      refine hmd.fderiv_chartAt_comp_comp_chartAt_symm.symm.trans ?_
      simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
        CompTriple.comp_eq, id_eq, τ, c]
    exact DFunLike.congr_fun h a
  let e : Fin (finrank ℂ E) ≃ ι := (finBasis ℂ E).indexEquiv b
  have hL : g.logDet ((finBasis ℂ E).reindex e) c.symm = g.logDet (finBasis ℂ E) c.symm := by
    rw [Basis.coe_reindex, logDet_comp_equiv]
  have key (a a' : E) := leviForm_logDet_apply_fderiv hg b ((finBasis ℂ E).reindex e)
    (contMDiffAt_symm_of_mem_maximalAtlas hc hτw) hτ hψτ hinj a a'
  rw [hL] at key
  rw [hd, hd, ricciRoughForm_apply_vecCons, show chartAt E (ψ w) (ψ w) = τ w from rfl,
    ddbarForm_modelSpace_apply, ddbarForm_modelSpace_apply, key, key]

include hg in
/-- The rough Ricci form in the preferred chart at `x₀`. -/
private theorem inChartAt_ricciRoughForm (x₀ : M) {z : E} (hz : z ∈ (chartAt E x₀).target) :
    g.ricciRoughForm.inChartAt x₀ z =
      -(ddbarForm E (g.logDet (finBasis ℂ E) (chartAt E x₀).symm) z : E [⋀^Fin 2]→L[ℝ] ℝ) := by
  set c := chartAt E x₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z) :=
    (isInvertible_mfderiv_chart_symm_restrictScalars ℝ (by simp) hc hz).injective
  refine _root_.ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [← FinVec.etaExpand_eq v]
  refine (RoughForm.inChartAt_apply _ x₀ z _).trans ?_
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  refine Eq.trans ?_ (ricciRoughForm_apply_mfderiv hg (finBasis ℂ E)
    (contMDiffAt_symm_of_mem_maximalAtlas hc hz) hinj (v 0) (v 1))
  -- Both sides apply the derivative of `c.symm` at `z` to each of the vectors `v 0` and `v 1`.
  exact congrArg (g.ricciRoughForm (c.symm z)) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

include hg in
/-- The function `log det H` in the preferred chart at `x₀` is smooth on the chart target. -/
private theorem contDiffOn_logDet_chartAt (x₀ : M) :
    ContDiffOn ℝ ∞ (g.logDet (finBasis ℂ E) (chartAt E x₀).symm) (chartAt E x₀).target := by
  intro z hz
  have hc : chartAt E x₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M :=
    IsManifold.chart_mem_maximalAtlas _
  have hbij := (isInvertible_mfderiv_chart_symm_restrictScalars ℝ (by simp) hc hz).bijective
  exact (contDiffAt_logDet hg (finBasis ℂ E).linearIndependent
    (contMDiffAt_symm_of_mem_maximalAtlas hc hz) hbij.injective).contDiffWithinAt

include hg in
private theorem isSmoothForm_ricciRoughForm : IsSmoothForm 𝓘(ℝ, E) ∞ g.ricciRoughForm := by
  refine IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x₀ ↦ ?_
  have hx := mem_chart_target E x₀
  have h := contDiffAt_ddbarForm (m := ∞)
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

/-- The rough form underlying the Ricci form. -/
private theorem val_ricciForm : (g.ricciForm hg).val = g.ricciRoughForm :=
  (rfl)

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
  have hbij := (isInvertible_mfderiv_chart_symm_restrictScalars ℝ (by simp) he hw).bijective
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
  rw [h₂] at h₁
  exact h₁.trans (_root_.neg_apply _ _).symm

/-- **The Ricci form is closed.** -/
theorem isClosed_ricciForm : (g.ricciForm hg).IsClosed := by
  refine (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).2 fun x ↦ ?_
  have hx := mem_chart_target E x
  set L := g.logDet (finBasis ℂ E) (chartAt E x).symm
  have hL : ContDiffAt ℝ 3 (-L) (chartAt E x x) :=
    (((g.contDiffOn_logDet_chartAt hg x).contDiffAt
      ((chartAt E x).open_target.mem_nhds hx)).of_le (by simp)).neg
  have h : Filter.EventuallyEq (β := E [⋀^Fin 2]→L[ℝ] ℝ) (𝓝 (chartAt E x x))
      (RoughForm.inChartAt (g.ricciForm hg).val x) (ddbarForm E (-L)) := by
    filter_upwards [(chartAt E x).open_target.mem_nhds hx] with z hz
    rw [ddbarForm_neg, val_ricciForm]
    exact g.inChartAt_ricciRoughForm hg x hz
  rw [mextDeriv_eq_extDeriv_inChartAt, extChartAt_model_apply_eq_chartAt_apply]
  exact h.extDeriv_eq.trans (extDeriv_ddbarForm_eq_zero hL)

/-- **The Ricci form has type (1,1)**: it is invariant under multiplication by `i`. -/
@[simp]
theorem ricciForm_apply_I_smul_I_smul (x : M) (v w : E) :
    (g.ricciForm hg).val x ![Complex.I • v, Complex.I • w] = (g.ricciForm hg).val x ![v, w] := by
  rw [val_ricciForm, ricciRoughForm_apply_vecCons, ricciRoughForm_apply_vecCons,
    ddbarForm_apply_I_smul]

/-- **The Ricci form has type (1,1)**: it is invariant under the almost complex structure of the
manifold. -/
theorem invariant_ricciForm :
    (g.ricciForm hg).Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) := by
  refine SmoothTwoForm.invariant_iff.2 fun x (v w : E) ↦ ?_
  refine (congrArg₂ ((g.ricciForm hg).eval₂ x)
    (SmoothAlmostComplexStructure.ofComplexManifold_apply x v)
    (SmoothAlmostComplexStructure.ofComplexManifold_apply x w)).trans ?_
  exact (SmoothBundleForm.eval₂_apply _ x _ _).trans
    ((ricciForm_apply_I_smul_I_smul hg x v w).trans (SmoothBundleForm.eval₂_apply _ x v w).symm)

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
  have hbij := (isInvertible_mfderiv_chart_symm_restrictScalars ℝ (by simp) he hw).bijective
  have hcomp : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (f ∘ e.symm) w :=
    (hfd.contMDiff (e.symm w)).comp w hψ
  have hd (a : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ e.symm) w a =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (e.symm w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm w a) :=
    mfderiv_comp_apply w (hfℝ _) (hψℝ hw) a
  -- The coordinates `f ∘ e.symm` on `N` are immersive, because `f` preserves positive norms.
  have hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ e.symm) w) := by
    refine (injective_iff_map_eq_zero _).2 fun (a : E) ha ↦ by_contra fun h0 ↦ ?_
    have hpos := g.coordinateForm_apply_self_pos hbij.injective h0
    rw [← coordinateForm_comp_of_inner_eq (hfℝ _) (hψℝ hw) (hinner _),
      h.coordinateForm_apply (f ∘ e.symm) w a a, ha, map_zero] at hpos
    exact lt_irrefl _ hpos
  have hL : h.logDet b (f ∘ e.symm) =ᶠ[𝓝 w] g.logDet b e.symm := by
    filter_upwards [e.open_target.mem_nhds hw] with y hy
    exact logDet_comp_of_inner_eq b (hfℝ _) (hψℝ hy) (hinner _)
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
    have hbij := (isInvertible_mfderiv_chart_symm_restrictScalars ℝ (by simp) hc hz).bijective
    exact logDet_eq_add_of_wedgePow_eq_smul hg hg' b
      ((contMDiffAt_symm_of_mem_maximalAtlas hc hz).mdifferentiableAt (by simp)) hbij.injective
      (h (c.symm z))
  have hFc : ContDiffAt ℝ 2 (F ∘ c.symm) (c x) :=
    ((hF x).of_le (by simp)).contDiffAt_comp_chartAt_symm
  have hLg : ContDiffAt ℝ 2 (g.logDet b c.symm) (c x) :=
    (((g.contDiffOn_logDet_chartAt hg x).contDiffAt (c.open_target.mem_nhds hx)).of_le (by simp))
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := ddbarForm E (g.logDet b c.symm) (c x)
  let B : E [⋀^Fin 2]→L[ℝ] ℝ := ddbarForm E F x
  have hA : (g'.ricciForm hg').val x = -(A + B) := by
    rw [val_ricciForm_apply, ddbarForm_congr_of_eventuallyEq hL,
      ddbarForm_add hLg.contMDiffAt hFc.contMDiffAt, ddbarForm_comp_chartAt_symm]
    -- The two sides differ in the type of the forms: at a point of `M` it is stated through the
    -- tangent space there, which is `E` by definition, so no rewriting lemma applies.
    rfl
  have hB : (g.ricciForm hg - ddbarSmoothForm F hF).val x = -A - B := by
    have hs : (g.ricciForm hg - ddbarSmoothForm F hF).val =
        (g.ricciForm hg).val - (ddbarSmoothForm F hF).val := AddSubgroupClass.coe_sub _ _
    rw [hs, val_ddbarSmoothForm]
    exact congrArg (· - B) (g.val_ricciForm_apply hg x)
  exact hA.trans (((neg_add A B).trans (sub_eq_add_neg (-A) B).symm).trans hB.symm)

/-- **The Ricci form is invariant under scaling.** Hermitian metrics which are constant multiples of
each other, `g' = c g`, have the same Ricci form. No sign condition on `c` is needed: positivity of
both metrics forces `0 < c` unless the tangent spaces are zero, and then both forms vanish. -/
theorem ricciForm_eq_of_inner_eq_smul {c : ℝ} (h : ∀ x, g'.inner x = c • g.inner x) :
    g'.ricciForm hg' = g.ricciForm hg := by
  by_cases hc : 0 < c
  swap
  · refine Subtype.ext (funext fun x ↦ ?_)
    have : Subsingleton E :=
      finrank_zero_iff.1 (finrank_eq_zero_of_inner_eq_smul_of_nonpos (h x) (not_lt.1 hc))
    have h0 (η : E [⋀^Fin 2]→L[ℝ] ℝ) : η = 0 :=
      _root_.ContinuousAlternatingMap.ext fun v ↦ η.map_coord_zero 0 (Subsingleton.elim _ _)
    exact (h0 _).trans (h0 _).symm
  have hω : ∀ x, (g'.fundamentalForm hg').val x = c • (g.fundamentalForm hg).val x := fun x ↦ by
    refine _root_.ContinuousAlternatingMap.ext fun (v : Fin 2 → E) ↦ ?_
    have hs (a b : TangentSpace 𝓘(ℝ, E) x) : g'.inner x a b = c • g.inner x a b := by
      rw [h, _root_.smul_apply, _root_.smul_apply]
    refine (g'.fundamentalForm_apply_eq_inner_I_smul hg' x v).trans ((hs _ _).trans ?_)
    rw [← g.fundamentalForm_apply_eq_inner_I_smul hg x v]
    exact (_root_.smul_apply ((g.fundamentalForm hg).val x : E [⋀^Fin 2]→L[ℝ] ℝ) c v).symm
  -- The volume forms satisfy `ω'^n = e^F ω^n` for the constant function `F = n log c`.
  rw [ricciForm_eq_sub_ddbarSmoothForm hg hg' (F := fun _ ↦ finrank ℂ E * Real.log c)
    contMDiff_const fun x ↦ ?_, ddbarSmoothForm_const, sub_zero]
  rw [hω, ContinuousAlternatingMap.wedgePow_smul, Real.exp_natCast_mul, Real.exp_log hc]

end Bundle.ContMDiffRiemannianMetric
