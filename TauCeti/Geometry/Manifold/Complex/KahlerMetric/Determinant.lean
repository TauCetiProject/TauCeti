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
* `ContDiffAt.det_toMatrix_fderiv`: the Jacobian determinant of a `C^(m+1)` map is `C^m`.
* `Bundle.ContMDiffRiemannianMetric.metricMatrix_comp_of_inner_eq`: a local isometry `f` carries
  the matrix in the coordinates `ψ` to the matrix in the coordinates `f ∘ ψ`.
* `Bundle.ContMDiffRiemannianMetric.det_metricMatrix_re_pos`: the determinant is positive where the
  coordinates are immersive.
* `Bundle.ContMDiffRiemannianMetric.contDiffAt_logDet`: `log det H` is smooth there.
* `Bundle.ContMDiffRiemannianMetric.det_metricMatrix_eq_mul_of_wedgePow_eq_smul`: the ratio of the
  determinants of two Hermitian metrics is the ratio of their volume forms.
* `Bundle.ContMDiffRiemannianMetric.logDet_of_inner_eq_smul`: multiplying the metric by a constant
  `c > 0` adds the constant `n log c` to `log det H`.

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

/-- **The Jacobian determinant is one degree less smooth than the map.** If `f` is `C^(m+1)` at `x`,
then the determinant of the matrix of its derivative, in fixed bases of the source and the target,
is `C^m` at `x`. -/
theorem ContDiffAt.det_toMatrix_fderiv {𝕜 F G : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G] {f : F → G} {x : F} {m : WithTop ℕ∞}
    (hf : ContDiffAt 𝕜 (m + 1) f x) (b : Basis ι 𝕜 F) (b' : Basis ι 𝕜 G) :
    ContDiffAt 𝕜 m (fun y ↦ (LinearMap.toMatrix b b' (fderiv 𝕜 f y).toLinearMap).det) x := by
  refine ContDiffAt.matrix_det fun i j ↦ ?_
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
  have h : ContDiffAt 𝕜 m (fun y ↦ fderiv 𝕜 f y (b j)) x :=
    (hf.fderiv_right le_rfl).clm_apply contDiffAt_const
  exact ((b'.coord i).toContinuousLinearMap.contDiff.contDiffAt).comp x h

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
  have hd (v : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w v = ψ' v :=
    (hψ.mdifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).trans
      (DFunLike.congr_fun hψ.mfderiv v)
  exact congrArg₂ (twoFormHermitianForm E (g.fundamentalForm hg).val (ψ w)) (hd _) (hd _)

variable {g}

omit [DecidableEq ι'] in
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

section Isometry

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : N ↦ TangentSpace 𝓘(ℝ, E) y)}
  {f : M → N} {ψ : E → M} {w : E}

omit [FiniteDimensional ℂ E] in
/-- If the differential of `f` at `ψ w` carries the inner product of `g` to that of `h`, then `h`
read through `f ∘ ψ` is `g` read through `ψ`, at `w`. -/
theorem coordinateForm_comp_of_inner_eq (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f (ψ w))
    (hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)
    (hinner : ∀ u v : TangentSpace 𝓘(ℝ, E) (ψ w),
      h.inner (f (ψ w)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (ψ w) u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (ψ w) v) = g.inner (ψ w) u v) :
    h.coordinateForm (f ∘ ψ) w = g.coordinateForm ψ w := by
  ext u v
  rw [coordinateForm_apply, coordinateForm_apply, mfderiv_comp w hf hψ]
  exact hinner _ _

omit [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] in
/-- If the differential of `f` at `ψ w` carries the inner product of `g` to that of `h`, then the
matrix of `h` in the coordinates `f ∘ ψ` is the matrix of `g` in the coordinates `ψ`, at `w`. -/
theorem metricMatrix_comp_of_inner_eq (b : ι → E)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f (ψ w)) (hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)
    (hinner : ∀ u v : TangentSpace 𝓘(ℝ, E) (ψ w),
      h.inner (f (ψ w)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (ψ w) u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (ψ w) v) = g.inner (ψ w) u v) :
    h.metricMatrix b (f ∘ ψ) w = g.metricMatrix b ψ w := by
  ext j k
  rw [metricMatrix_apply, metricMatrix_apply, coordinateForm_comp_of_inner_eq hf hψ hinner]

end Isometry

include hg in
/-- The change of coordinates for the determinant of the metric, at all points near `w`: if
`ψ = ψ₀ ∘ τ` near `w` for holomorphic `ψ₀` and `τ`, then near `w` the determinant in the coordinates
`ψ` is `|det τ'|²` times the determinant in the coordinates `ψ₀`. -/
theorem eventually_det_metricMatrix_eq (b b₀ : Basis ι ℂ E) {ψ ψ₀ : E → M} {τ : E → E} {w : E}
    (hψ₀ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) 1 ψ₀ (τ w)) (hτ : ContDiffAt ℂ 1 τ w)
    (hψτ : ψ =ᶠ[𝓝 w] ψ₀ ∘ τ) :
    ∀ᶠ y in 𝓝 w, (g.metricMatrix b ψ y).det =
      ((‖(LinearMap.toMatrix b b₀ (fderiv ℂ τ y).toLinearMap).det‖ ^ 2 : ℝ) : ℂ) *
        (g.metricMatrix b₀ ψ₀ (τ y)).det := by
  have hψ₀e : ∀ᶠ y in 𝓝 w, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ₀ (τ y) := by
    refine hτ.continuousAt.eventually ?_
    have : IsManifold 𝓘(ℂ, E) 1 M := .of_le (n := ∞) (by simp)
    filter_upwards [contMDiffAt_iff_contMDiffAt_nhds (by simp) |>.1 hψ₀] with z hz
    exact hz.mdifferentiableAt one_ne_zero
  filter_upwards [hψτ.metricMatrix g b, hψ₀e, hτ.eventually (by simp)] with y hy hψy hτy
  rw [hy, det_metricMatrix_comp hg b b₀ hψy (hτy.differentiableAt one_ne_zero).hasFDerivAt]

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
  exact hre.log (det_metricMatrix_re_pos hg hb (hψ.mdifferentiableAt (by simp)) hinj).ne'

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

omit [FiniteDimensional ℂ E] in
include hg in
/-- Multiplying a metric by a constant `c > 0` adds the constant `n log c` to `log det H` in
holomorphic coordinates, `n` being the number of vectors. -/
theorem logDet_of_inner_eq_smul {c : ℝ} (hc : 0 < c)
    (h : ∀ x (v w : E), g'.inner x v w = c * g.inner x v w) {b : ι → E}
    (hb : LinearIndependent ℂ b) {ψ : E → M} {w : E}
    (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w)
    (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) :
    g'.logDet b ψ w = g.logDet b ψ w + Fintype.card ι * Real.log c := by
  have hm : g'.metricMatrix b ψ w = (c : ℂ) • g.metricMatrix b ψ w := by
    ext j k
    rw [Matrix.smul_apply, metricMatrix_apply, metricMatrix_apply]
    rw [coordinateForm_apply, coordinateForm_apply, coordinateForm_apply, coordinateForm_apply,
      smul_eq_mul]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]
      exact h _ _ _
    · rw [Complex.im_ofReal_mul]
      exact h _ _ _
  have hpos := det_metricMatrix_re_pos hg hb hψ hinj
  rw [logDet_def, logDet_def, hm, Matrix.det_smul, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Real.log_mul (pow_pos hc _).ne' hpos.ne', Real.log_pow, add_comm]

end Bundle.ContMDiffRiemannianMetric
