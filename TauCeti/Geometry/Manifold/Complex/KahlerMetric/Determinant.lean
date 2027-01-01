/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Osculation.Basic
public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.Vector
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.TopPower
import TauCeti.Geometry.Manifold.Immersion.Family
import TauCeti.Geometry.Manifold.MFDeriv.Germ
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.LinearAlgebra.BilinearMap.Gram.Congruence

/-!
# The determinant of a Hermitian metric in holomorphic coordinates

Let `g` be a smooth Hermitian metric on a complex manifold `M` modelled on `E`, with fundamental
form `ω` and Hermitian form `h = g + i ω`. In holomorphic coordinates `ψ : E → M` and a basis `b`
of `E`, the matrix `H = (h(∂_j, ∂_k))` of the metric
(`Bundle.ContMDiffRiemannianMetric.metricMatrix`) is a positive definite Hermitian matrix, so its
determinant is a positive real number. This file studies `log det H`, the local potential of the
Ricci form.

A holomorphic change of coordinates `φ` multiplies the determinant by `|det φ'|²`. For two
Hermitian metrics whose volume forms satisfy `ω'^n = r ω^n` at a point, `n = dim M`, the
determinants there satisfy `det H' = r det H`.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.logDet`: the function `log det H` in the coordinates given by
  `ψ` and a family of vectors of `E`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.metricMatrix_eq_conjTranspose_mul_mul`: the matrix `H` is
  `Pᴴ G P`, for the matrix `P` of the derivative of `ψ` and the matrix `G` of `h` on the tangent
  space.
* `Bundle.ContMDiffRiemannianMetric.metricMatrix_comp` and
  `Bundle.ContMDiffRiemannianMetric.det_metricMatrix_comp`: change of holomorphic coordinates and
  of basis.
* `Bundle.ContMDiffRiemannianMetric.metricMatrix_comp_of_inner_eq`: a local isometry `f` carries
  the matrix in the coordinates `ψ` to the matrix in the coordinates `f ∘ ψ`.
* `Bundle.ContMDiffRiemannianMetric.det_metricMatrix_re_pos`: the determinant is positive where the
  coordinates are immersive.
* `Bundle.ContMDiffRiemannianMetric.contDiffAt_logDet` and
  `Bundle.ContMDiffRiemannianMetric.det_metricMatrix_eq_exp_logDet`: `log det H` is smooth there,
  and `det H` is its exponential.
* `Bundle.ContMDiffRiemannianMetric.logDet_comp` and
  `Bundle.ContMDiffRiemannianMetric.logDet_comp_of_inner_eq`: `log det H` under a change of
  holomorphic coordinates and of basis, and under a local isometry.
* `Bundle.ContMDiffRiemannianMetric.det_metricMatrix_eq_mul_of_wedgePow_eq_smul`: the ratio of the
  determinants of two Hermitian metrics is the ratio of their volume forms.
* `Bundle.ContMDiffRiemannianMetric.logDet_eq_add_of_wedgePow_eq_smul`: if `ω'^n = e^F ω^n`, then
  `log det H' = log det H + F`.

## References

* D. H. Phong, J. Song and J. Sturm, *Complex Monge–Ampère equations*, Section 2.
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

namespace Bundle.ContMDiffRiemannianMetric

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)

/-! ### The matrix of the metric through the tangent space -/

/-- **The matrix of the metric through the tangent space.** Let `ψ` have the complex derivative
`ψ'` at `w`, let `G` be the matrix, in a basis `b₀` of the tangent space `E` at `ψ w`, of the
Hermitian form `h = g + i ω`, and let `P` be the matrix of `ψ'` in the bases `b` and `b₀`. Then the
matrix of the metric in the coordinates `ψ` and the basis `b` is `Pᴴ G P`. -/
theorem metricMatrix_eq_conjTranspose_mul_mul (b : Basis ι ℂ E) (b₀ : Basis ι' ℂ E) {ψ : E → M}
    {ψ' : E →L[ℂ] E} {w : E} (hψ : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w ψ') :
    g.metricMatrix b ψ w = (LinearMap.toMatrix b b₀ ψ'.toLinearMap)ᴴ *
      LinearMap.toMatrix₂ b₀ b₀ (twoFormSesqForm E (g.fundamentalForm hg).val (ψ w)
        ((g.compatible_fundamentalForm hg).invariant.apply_I_smul_I_smul (ψ w))) *
      LinearMap.toMatrix b b₀ ψ'.toLinearMap := by
  rw [LinearMap.conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix]
  ext j k
  rw [g.metricMatrix_apply_eq_twoFormHermitianForm hg b hψ.mdifferentiableAt, Matrix.of_apply,
    twoFormSesqForm_apply]
  -- The derivative of `ψ` takes values in the tangent space of `M` at `ψ w`, which is `E` by
  -- definition. In `hd` and in the last step its values are used as vectors of `E`, where the
  -- rewriting lemmas do not match.
  have hd (v : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w v = ψ' v :=
    (hψ.mdifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).trans
      (DFunLike.congr_fun hψ.mfderiv v)
  exact congrArg₂ (twoFormHermitianForm E (g.fundamentalForm hg).val (ψ w)) (hd _) (hd _)

variable {g}

omit [FiniteDimensional ℂ E] [DecidableEq ι'] in
include hg in
/-- **Change of holomorphic coordinates and of basis.** If `P` is the matrix of the derivative
`φ'` of a holomorphic map `φ` in the bases `b` and `b₀`, then the matrix of the metric in the
coordinates `ψ ∘ φ` and the basis `b` is `Pᴴ H P`, for its matrix `H` in the coordinates `ψ` and
the basis `b₀`. -/
theorem metricMatrix_comp (b : Basis ι ℂ E) (b₀ : Basis ι' ℂ E) {ψ : E → M} {φ : E → E}
    {φ' : E →L[ℂ] E} {w : E} (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ (φ w))
    (hφ : HasFDerivAt φ φ' w) :
    g.metricMatrix b (ψ ∘ φ) w = (LinearMap.toMatrix b b₀ φ'.toLinearMap)ᴴ *
      g.metricMatrix b₀ ψ (φ w) * LinearMap.toMatrix b b₀ φ'.toLinearMap := by
  classical
  have := b.finiteDimensional_of_finite
  -- The tangent spaces of `M` and of `E` are `E`, by definition.
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : E →L[ℂ] E, HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ (φ w) ψ' :=
    ⟨_, hψ.hasMFDerivAt⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : E →L[ℂ] E, χ = ψ'.comp φ' := ⟨_, rfl⟩
  have hc : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) (ψ ∘ φ) w χ := hχ ▸ hψ'.comp w hφ.hasMFDerivAt
  have hP : LinearMap.toMatrix b b₀ χ.toLinearMap =
      LinearMap.toMatrix b₀ b₀ ψ'.toLinearMap * LinearMap.toMatrix b b₀ φ'.toLinearMap := by
    rw [hχ, ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix_comp b b₀ b₀]
  rw [g.metricMatrix_eq_conjTranspose_mul_mul hg b b₀ hc,
    g.metricMatrix_eq_conjTranspose_mul_mul hg b₀ b₀ hψ', hP, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc, comp_apply]

omit [FiniteDimensional ℂ E] in
include hg in
/-- **The determinant of the metric under a change of coordinates.** In the coordinates `ψ ∘ φ`
and the basis `b`, the determinant of the metric is `|det φ'|²` times its determinant in the
coordinates `ψ` and the basis `b₀`, the determinant of `φ'` being that of its matrix in `b` and
`b₀`. -/
theorem det_metricMatrix_comp (b b₀ : Basis ι ℂ E) {ψ : E → M} {φ : E → E} {φ' : E →L[ℂ] E}
    {w : E} (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ (φ w)) (hφ : HasFDerivAt φ φ' w) :
    (g.metricMatrix b (ψ ∘ φ) w).det =
      ((‖(LinearMap.toMatrix b b₀ φ'.toLinearMap).det‖ ^ 2 : ℝ) : ℂ) *
        (g.metricMatrix b₀ ψ (φ w)).det := by
  rw [metricMatrix_comp hg b b₀ hψ hφ, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    mul_right_comm, ← starRingEnd_apply, Complex.conj_mul', Complex.ofReal_pow]

/-! ### Positivity -/

omit [FiniteDimensional ℂ E] in
include hg in
open scoped ComplexOrder in
/-- In holomorphic coordinates that are immersive at `w`, the determinant of the matrix of a
Hermitian metric in linearly independent vectors is a positive real number. -/
theorem det_metricMatrix_pos {b : ι → E} (hb : LinearIndependent ℂ b) {ψ : E → M} {w : E}
    (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w)
    (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) : 0 < (g.metricMatrix b ψ w).det :=
  (posDef_metricMatrix hg hψ hinj hb).det_pos

omit [FiniteDimensional ℂ E] in
include hg in
/-- In holomorphic coordinates that are immersive at `w`, the determinant of the matrix of a
Hermitian metric in linearly independent vectors has positive real part. -/
theorem det_metricMatrix_re_pos {b : ι → E} (hb : LinearIndependent ℂ b) {ψ : E → M} {w : E}
    (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w)
    (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) : 0 < (g.metricMatrix b ψ w).det.re :=
  (Complex.pos_iff.1 (det_metricMatrix_pos hg hb hψ hinj)).1

/-! ### The logarithm of the determinant -/

variable (g)

/-- The function **`log det H`** for the matrix `H` of the metric in the coordinates given by `ψ`
and a family `b` of vectors of `E`. In holomorphic coordinates and for a Hermitian metric, `det H`
is a real number, positive where the coordinates are immersive and `b` is linearly independent
(`det_metricMatrix_pos`), so taking the real part loses nothing. -/
def logDet (b : ι → E) (ψ : E → M) (w : E) : ℝ :=
  Real.log (g.metricMatrix b ψ w).det.re

omit [FiniteDimensional ℂ E] in
/-- The defining formula of `log det H`. -/
theorem logDet_def (b : ι → E) (ψ : E → M) (w : E) :
    g.logDet b ψ w = Real.log (g.metricMatrix b ψ w).det.re :=
  (rfl)

omit [FiniteDimensional ℂ E] in
/-- Reindexing the vectors does not change `log det H`. -/
@[simp]
theorem logDet_comp_equiv (b : ι → E) (e : ι' ≃ ι) (ψ : E → M) :
    g.logDet (b ∘ e) ψ = g.logDet b ψ := by
  funext w
  have h : g.metricMatrix (b ∘ e) ψ w = (g.metricMatrix b ψ w).submatrix e e := by
    ext j k
    rw [Matrix.submatrix_apply, metricMatrix_apply, metricMatrix_apply, comp_apply, comp_apply]
  rw [logDet_def, logDet_def, h, Matrix.det_submatrix_equiv_self]

omit [FiniteDimensional ℂ E] in
/-- The function `log det H` near `w` depends only on `ψ` near `w`. -/
theorem _root_.Filter.EventuallyEq.logDet (b : ι → E) {ψ ψ' : E → M} {w : E}
    (h : ψ =ᶠ[𝓝 w] ψ') : g.logDet b ψ =ᶠ[𝓝 w] g.logDet b ψ' := by
  filter_upwards [h.metricMatrix g b] with y hy
  rw [logDet_def, logDet_def, hy]

omit [FiniteDimensional ℂ E] in
/-- The determinant of the matrix of the metric in smooth coordinates is smooth. -/
theorem contDiffAt_det_metricMatrix (b : ι → E) {ψ : E → M} {w : E}
    (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ w) :
    ContDiffAt ℝ ∞ (fun w ↦ (g.metricMatrix b ψ w).det) w :=
  ContDiffAt.matrix_det fun j k ↦ g.contDiffAt_metricMatrix_apply b hψ j k

variable {g}

omit [FiniteDimensional ℂ E] in
include hg in
/-- In holomorphic coordinates that are immersive at `w`, the function `log det H` of a Hermitian
metric is smooth at `w`. -/
theorem contDiffAt_logDet {b : ι → E} (hb : LinearIndependent ℂ b) {ψ : E → M} {w : E}
    (hψ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ w)
    (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) : ContDiffAt ℝ ∞ (g.logDet b ψ) w := by
  have hψℝ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ w := by
    simpa only [modelWithCornersSelf_restrictScalars] using hψ.restrictScalars ℝ
  have hre : ContDiffAt ℝ ∞ (fun w ↦ (g.metricMatrix b ψ w).det.re) w :=
    Complex.reCLM.contDiff.contDiffAt.comp w (g.contDiffAt_det_metricMatrix b hψℝ)
  rw [funext (g.logDet_def b ψ)]
  exact hre.log (det_metricMatrix_re_pos hg hb (hψ.mdifferentiableAt (by simp)) hinj).ne'

omit [FiniteDimensional ℂ E] in
include hg in
/-- In holomorphic coordinates that are immersive at `w`, the determinant of the matrix of a
Hermitian metric is the exponential of `log det H`. -/
theorem det_metricMatrix_eq_exp_logDet {b : ι → E} (hb : LinearIndependent ℂ b) {ψ : E → M} {w : E}
    (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w)
    (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) :
    (g.metricMatrix b ψ w).det = (Real.exp (g.logDet b ψ w) : ℂ) := by
  have h := Complex.pos_iff.1 (det_metricMatrix_pos hg hb hψ hinj)
  rw [logDet_def, Real.exp_log h.1]
  exact Complex.ext (Complex.ofReal_re _).symm (h.2.symm.trans (Complex.ofReal_im _).symm)

omit [FiniteDimensional ℂ E] in
include hg in
/-- **Change of coordinates for `log det H`.** In coordinates `ψ ∘ φ` that are immersive at `w` and
the basis `b`, the function `log det H` is its value in the coordinates `ψ` and the basis `b₀` plus
`log |det φ'|²`, the determinant of `φ'` being that of its matrix in `b` and `b₀`. -/
theorem logDet_comp (b b₀ : Basis ι ℂ E) {ψ : E → M} {φ : E → E} {φ' : E →L[ℂ] E} {w : E}
    (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ (φ w)) (hφ : HasFDerivAt φ φ' w)
    (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ ∘ φ) w)) :
    g.logDet b (ψ ∘ φ) w = g.logDet b₀ ψ (φ w) +
      Real.log (‖(LinearMap.toMatrix b b₀ φ'.toLinearMap).det‖ ^ 2) := by
  have hpos := det_metricMatrix_re_pos hg b.linearIndependent
    (hψ.comp w hφ.differentiableAt.mdifferentiableAt) hinj
  rw [det_metricMatrix_comp hg b b₀ hψ hφ, Complex.re_ofReal_mul] at hpos
  rw [logDet_def, logDet_def, det_metricMatrix_comp hg b b₀ hψ hφ, Complex.re_ofReal_mul,
    Real.log_mul (left_ne_zero_of_mul hpos.ne') (right_ne_zero_of_mul hpos.ne'), add_comm]

omit [FiniteDimensional ℂ E] in
include hg in
/-- The change of coordinates for `log det H`, at all points near `w`: if `ψ = ψ₀ ∘ τ` near `w` for
holomorphic `ψ₀` and `τ`, and `ψ` is immersive at `w`, then near `w` the function `log det H` in the
coordinates `ψ` is that in the coordinates `ψ₀` plus `log |det τ'|²`. -/
theorem eventually_logDet_eq (b b₀ : Basis ι ℂ E) {ψ ψ₀ : E → M} {τ : E → E} {w : E}
    (hψ₀ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) 1 ψ₀ (τ w)) (hτ : ContDiffAt ℂ 1 τ w)
    (hψτ : ψ =ᶠ[𝓝 w] ψ₀ ∘ τ) (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) :
    ∀ᶠ y in 𝓝 w, g.logDet b ψ y = g.logDet b₀ ψ₀ (τ y) +
      Real.log (‖(LinearMap.toMatrix b b₀ (fderiv ℂ τ y).toLinearMap).det‖ ^ 2) := by
  have : IsManifold 𝓘(ℂ, E) 1 M := .of_le (n := ∞) (by simp)
  have := b.finiteDimensional_of_finite
  have := FiniteDimensional.complexToReal E
  have hψ₀e : ∀ᶠ y in 𝓝 w, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ₀ (τ y) := by
    refine hτ.continuousAt.eventually ?_
    filter_upwards [contMDiffAt_iff_contMDiffAt_nhds (by simp) |>.1 hψ₀] with z hz
    exact hz.mdifferentiableAt one_ne_zero
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (ψ₀ ∘ τ) w := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (hψ₀.comp w hτ.contMDiffAt).restrictScalars ℝ
  have hinje := hc.eventually_injective_mfderiv_of_injective le_rfl
    (hψτ.injective_mfderiv_iff.1 hinj)
  filter_upwards [hψτ.logDet g b, hψ₀e, hτ.eventually (by simp), hinje] with y hy hψy hτy hiy
  rw [hy, logDet_comp hg b b₀ hψy (hτy.differentiableAt one_ne_zero).hasFDerivAt hiy]

section Isometry

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : N ↦ TangentSpace 𝓘(ℝ, E) y)}
  {f : M → N} {ψ : E → M} {w : E}

omit [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] in
/-- If the differential of `f` at `ψ w` carries the inner product of `g` to that of `h`, then the
matrix of `h` in the coordinates `f ∘ ψ` is the matrix of `g` in the coordinates `ψ`, at `w`. -/
theorem metricMatrix_comp_of_inner_eq (b : ι → E)
    (hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)
    (hinner : ∀ u v : TangentSpace 𝓘(ℝ, E) (ψ w),
      h.inner (f (ψ w)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (ψ w) u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (ψ w) v) = g.inner (ψ w) u v) :
    h.metricMatrix b (f ∘ ψ) w = g.metricMatrix b ψ w := by
  ext j k
  rw [metricMatrix_apply, metricMatrix_apply, coordinateForm_comp_of_inner_eq hψ hinner]

omit [FiniteDimensional ℂ E] in
/-- If the differential of `f` at `ψ w` carries the inner product of `g` to that of `h`, then
`log det H` for `h` in the coordinates `f ∘ ψ` is `log det H` for `g` in the coordinates `ψ`, at
`w`. -/
theorem logDet_comp_of_inner_eq (b : ι → E)
    (hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)
    (hinner : ∀ u v : TangentSpace 𝓘(ℝ, E) (ψ w),
      h.inner (f (ψ w)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (ψ w) u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (ψ w) v) = g.inner (ψ w) u v) :
    h.logDet b (f ∘ ψ) w = g.logDet b ψ w := by
  rw [logDet_def, logDet_def, metricMatrix_comp_of_inner_eq b hψ hinner]

end Isometry

/-! ### Two metrics -/

variable {g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  (hg' : ∀ x (v w : E), g'.inner x (Complex.I • v) (Complex.I • w) = g'.inner x v w)

/-- **The determinants of two metrics and their volume forms.** If the fundamental forms `ω` and
`ω'` of two Hermitian metrics satisfy `ω'^n = r ω^n` at the point `ψ w`, `n = dim M`, then the
determinants of the metrics in the holomorphic coordinates `ψ` satisfy `det H' = r det H` at
`w`. -/
theorem det_metricMatrix_eq_mul_of_wedgePow_eq_smul (b : Basis ι ℂ E) {ψ : E → M} {w : E}
    (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w) {r : ℝ}
    (hr : ((g'.fundamentalForm hg').val (ψ w)).wedgePow (finrank ℂ E) =
      r • ((g.fundamentalForm hg).val (ψ w)).wedgePow (finrank ℂ E)) :
    (g'.metricMatrix b ψ w).det = r * (g.metricMatrix b ψ w).det := by
  have hκ := g.compatible_fundamentalForm hg
  have hα := (g'.compatible_fundamentalForm hg').invariant.apply_I_smul_I_smul (ψ w)
  -- Both `r` and the determinant ratio are the product of the eigenvalues of `ω'` relative to `ω`.
  have hprod : r = ∏ i, relEigenvalueFunction E (g.fundamentalForm hg)
      (g'.fundamentalForm hg').val 0 (ψ w) i :=
    smul_left_injective ℝ (hκ.wedgePow_apply_ne_zero (ψ w))
      (hr.symm.trans (hκ.wedgePow_eq_prod_relEigenvalueFunction_smul hα))
  have hμ := hκ.isRelEigenvalueVector_relEigenvalueFunction (φ := 0) hα contMDiffAt_const
  rw [ddbarHermitianForm_zero, ← coe_twoFormSesqForm (hκ.invariant.apply_I_smul_I_smul (ψ w)),
    ← coe_twoFormSesqForm hα] at hμ
  rw [g'.metricMatrix_eq_conjTranspose_mul_mul hg' b b hψ.hasMFDerivAt,
    g.metricMatrix_eq_conjTranspose_mul_mul hg b b hψ.hasMFDerivAt, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_mul, hμ.det_toMatrix₂ b, hprod, Complex.ofReal_prod]
  simp only [Complex.coe_algebraMap]
  ring

include hg in
/-- **`log det H` and the volume form.** If the fundamental forms `ω` and `ω'` of two Hermitian
metrics satisfy `ω'^n = e^F ω^n` at the point `ψ w`, `n = dim M`, then `log det H' = log det H + F`
at `w` in holomorphic coordinates `ψ` that are immersive at `w`. -/
theorem logDet_eq_add_of_wedgePow_eq_smul (b : Basis ι ℂ E) {ψ : E → M} {w : E}
    (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w)
    (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) {F : ℝ}
    (hF : ((g'.fundamentalForm hg').val (ψ w)).wedgePow (finrank ℂ E) =
      Real.exp F • ((g.fundamentalForm hg).val (ψ w)).wedgePow (finrank ℂ E)) :
    g'.logDet b ψ w = g.logDet b ψ w + F := by
  have hpos := det_metricMatrix_re_pos hg b.linearIndependent hψ hinj
  rw [logDet_def, logDet_def, det_metricMatrix_eq_mul_of_wedgePow_eq_smul hg hg' b hψ hF,
    Complex.re_ofReal_mul, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, add_comm]

end Bundle.ContMDiffRiemannianMetric
