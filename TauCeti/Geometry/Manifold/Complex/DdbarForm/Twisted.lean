/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.TwistedDifferential

/-!
# `i∂∂bar u` is the exterior derivative of the twisted differential

Let `M` be a complex manifold modelled on `𝓘(ℂ, E)` and let `J` be its almost complex structure.
The twisted differential of a real function `u` is the real one-form `d^c_J u = -(1/2) du ∘ J`
(`TauCeti.SmoothAlmostComplexStructure.twistedDifferential`). This file proves

`i∂∂bar u = d(d^c_J u)`

for a function `u` which is only `C²` (`TauCeti.ddbarForm_eq_mextDeriv_twistedDifferential`). It
is the form of `i∂∂bar u = (1/2) d dᶜ u` that can be integrated by parts against forms on a
manifold when `u` is not smooth; for smooth `u` the same identity in terms of the Dolbeault
operators is `TauCeti.ddbarForm_apply_eq_inv_two_smul_mextDerivₗ_dC_apply`.

In a holomorphic chart, where `J` is multiplication by `i`, the coordinate expression of
`d(d^c_J u)` is `(v, w) ↦ (D²u(w, i v) - D²u(v, i w)) / 2`, and that of `i∂∂bar u` is the
alternation of the imaginary part `(D²u(i v, w) - D²u(v, i w)) / 4` of the Levi form. The two agree
by the symmetry of the second derivative.

## Main results

* `TauCeti.ddbarForm_eq_mextDeriv_twistedDifferential`: `i∂∂bar u = d(d^c_J u)` at a point where
  `u` is `C²`.
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {u : M → ℝ} {x : M}

open SmoothAlmostComplexStructure

/-- The real-linear map `A ↦ (w ↦ -(1/2) A (i • w))` on real covectors, through which the
coordinate expression of the twisted differential of `u` is read off from that of `du`. -/
private def negHalfCompI : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (-2⁻¹ : ℝ) • (ContinuousLinearMap.compL ℝ E E ℝ).flip (Complex.I • ContinuousLinearMap.id ℝ E)

@[simp]
private theorem negHalfCompI_apply_apply (A : E →L[ℝ] ℝ) (w : E) :
    negHalfCompI A w = -2⁻¹ * A (Complex.I • w) := by
  simp [negHalfCompI]

/-- In the preferred chart at `x₀`, the coordinate expression of the twisted differential of `u` is
the one-form `w ↦ -(1/2) dh(i w)`, where `h` is the coordinate expression of `u`. -/
private theorem inChartAt_twistedDifferential {x₀ : M} {z : E} (hz : z ∈ (chartAt E x₀).target)
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) u ((chartAt E x₀).symm z)) :
    ((ofComplexManifold E M).twistedDifferential u).inChartAt x₀ z =
      ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
        (negHalfCompI (fderiv ℝ (u ∘ (chartAt E x₀).symm) z)) := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by simpa using hz
  have hopen : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z := by
    simpa using (chartAt E x₀).open_target.mem_nhds hz
  have h := RoughForm.inChartAt_mextDeriv_ofFunction (I := 𝓘(ℝ, E)) (f := u) hz'
    (by simpa using hu)
  ext a
  have ha := DFunLike.congr_fun h ![Complex.I • a 0]
  rw [RoughForm.inChartAt_apply, mextDeriv_ofFunction] at ha
  rw [RoughForm.inChartAt_apply, twistedDifferential_apply,
    ofComplexManifold_apply_mfderivWithin_extChartAt_symm hz']
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_fin_one,
    fderivWithin_of_mem_nhds hopen] at ha
  have he : u ∘ (extChartAt 𝓘(ℝ, E) x₀).symm = u ∘ (chartAt E x₀).symm := by
    ext
    simp
  rw [he] at ha
  rw [ContinuousAlternatingMap.ofSubsingletonLIE_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, negHalfCompI_apply_apply]
  exact congrArg (-2⁻¹ * ·) ha

/-- **`i∂∂bar u = d(d^c_J u)`** for a function `u` which is `C²` near `x`. -/
theorem ddbarForm_eq_mextDeriv_twistedDifferential
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x) :
    ddbarForm E u x = mextDeriv ((ofComplexManifold E M).twistedDifferential u) x := by
  set h : E → ℝ := u ∘ (chartAt E x).symm
  set z₀ := extChartAt 𝓘(ℝ, E) x x
  have hz₀ : chartAt E x x = z₀ := by simp [z₀]
  have hhC : ContDiffAt ℝ 2 h z₀ := hu.contDiffAt_comp_chartAt_symm
  have hDh : DifferentiableAt ℝ (fderiv ℝ h) z₀ :=
    (hhC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hLd : HasFDerivAt (fun z ↦ negHalfCompI (fderiv ℝ h z))
      (negHalfCompI ∘L fderiv ℝ (fderiv ℝ h) z₀) z₀ :=
    negHalfCompI.hasFDerivAt.comp z₀ hDh.hasFDerivAt
  have hev : ((ofComplexManifold E M).twistedDifferential u).inChartAt x =ᶠ[𝓝 z₀]
      fun z ↦ ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
        (negHalfCompI (fderiv ℝ h z)) := by
    have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) u y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hu).mono
        fun y hy ↦ hy.mdifferentiableAt (by simp)
    have hcont : Tendsto (chartAt E x).symm (𝓝 z₀) (𝓝 x) := by
      rw [← hz₀]
      simpa [ContinuousAt, (chartAt E x).left_inv (mem_chart_source E x)] using
        (chartAt E x).continuousAt_symm (mem_chart_target E x)
    filter_upwards [hcont.eventually hnear,
      hz₀ ▸ (chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz hz'
    exact inChartAt_twistedDifferential hz' hz
  have hsymm := hhC.isSymmSndFDerivAt (by simp)
  have pair (v w : E) : ddbarForm E u x ![v, w] =
      mextDeriv ((ofComplexManifold E M).twistedDifferential u) x ![v, w] := by
    have key := extDeriv_ofSubsingletonLIE_apply_pair hLd.differentiableAt v w
    rw [mextDeriv_eq_extDeriv_inChartAt, hev.extDeriv_eq]
    refine Eq.trans ?_ key.symm
    rw [ddbarForm_apply_vecCons, manifoldLeviForm_def, hz₀, im_leviForm_apply, im_leviForm_apply,
      hLd.fderiv, hsymm (Complex.I • v) w, hsymm (Complex.I • w) v]
    simp only [ContinuousLinearMap.comp_apply, negHalfCompI_apply_apply]
    ring
  refine _root_.ContinuousAlternatingMap.ext fun a ↦ ?_
  have ha : a = ![a 0, a 1] := by
    funext i
    fin_cases i <;> rfl
  rw [ha]
  exact pair (a 0) (a 1)

end TauCeti
