/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Algebra
public import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The forms `log |u|²` and `dlog u` of a nowhere vanishing function

For a nowhere vanishing smooth complex function `u` on a manifold, `log |u|²` is a smooth function
and the logarithmic derivative `dlog u = u⁻¹ du` is a smooth closed `1`-form. They are related by
`d log |u|² = dlog u + conj (dlog u)`.

If the manifold carries an almost complex structure for which `u` is pseudoholomorphic, for
instance if `u` is a holomorphic function on a complex manifold, then `dlog u` has type `(1,0)`, and
the two summands are `∂ log |u|²` and `∂bar log |u|²`. In particular `log |u|²` is pluriharmonic:
`∂ ∂bar log |u|² = 0`. When `u` is a coordinate function on the complement of its zeros, these are
the forms `log |z|²`, `dz / z` and `d(conj z) / conj z` which generate the forms with logarithmic
singularities along the hypersurface `z = 0`.

No integrability of the almost complex structure is needed.

## Main definitions

* `TauCeti.SmoothForm.dlog`: the smooth `1`-form `dlog u`.
* `TauCeti.SmoothForm.logNormSq`: the smooth `0`-form `log |u|²`.

## Main results

* `TauCeti.SmoothForm.dlog_mul`, `TauCeti.SmoothForm.logNormSq_mul`: products become sums.
* `TauCeti.SmoothForm.mextDerivₗ_logNormSq`: `d log |u|² = dlog u + conj (dlog u)`.
* `TauCeti.SmoothForm.del_logNormSq`, `TauCeti.SmoothForm.delBar_logNormSq`,
  `TauCeti.SmoothForm.del_delBar_logNormSq`: `∂ log |u|² = dlog u`, its conjugate, and
  pluriharmonicity, for pseudoholomorphic `u`.
* `TauCeti.SmoothForm.mpullback_dlog`, `TauCeti.SmoothForm.mpullback_logNormSq`: naturality.
-/

public section

noncomputable section

open scoped ContDiff Manifold DirectSum TauCeti.ComplexManifold

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {u v : M → ℂ}

/-- The logarithmic derivative `dlog u = u⁻¹ du` of a nowhere vanishing smooth complex function, as
a smooth `1`-form. -/
def dlog (u : M → ℂ) (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) : SmoothForm I M ℂ 1 :=
  ⟨mlogDeriv I u, (isSmoothForm_mlogDeriv (n := ∞) (by simpa using hu) hu₀).mem_smoothBundleForms⟩

/-- The rough form underlying `dlog u` is the logarithmic derivative of `u`. -/
@[simp]
theorem coe_dlog (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    (dlog u hu hu₀).val = mlogDeriv I u :=
  (rfl)

/-- The function `log |u|²` of a nowhere vanishing smooth complex function `u`, as a smooth
complex-valued `0`-form. -/
def logNormSq (u : M → ℂ) (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    SmoothForm I M ℂ 0 :=
  ofFunction ⟨fun x ↦ (Real.log (‖u x‖ ^ 2) : ℂ), fun x ↦
    have h : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (Real.log (‖z‖ ^ 2) : ℂ)) (u x) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((contDiff_norm_sq ℝ).contDiffAt.log (by simpa using hu₀ x))
    h.contMDiffAt.comp x (hu x)⟩

/-- The rough form underlying the `0`-form `log |u|²` is that of the function `log |u|²`. -/
@[simp]
theorem coe_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    (logNormSq u hu hu₀).val = RoughForm.ofFunction I fun x ↦ (Real.log (‖u x‖ ^ 2) : ℂ) := by
  rw [logNormSq]
  exact coe_ofFunction _

/-! ### Products -/

/-- The logarithmic derivative turns products into sums. -/
theorem dlog_mul (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) ∞ v) (hv₀ : ∀ x, v x ≠ 0) :
    dlog (u * v) (hu.mul hv) (fun x ↦ mul_ne_zero (hu₀ x) (hv₀ x)) =
      dlog u hu hu₀ + dlog v hv hv₀ :=
  Subtype.ext <| funext fun x ↦ mlogDeriv_mul (hu.mdifferentiable (by simp) x)
    (hv.mdifferentiable (by simp) x) (hu₀ x) (hv₀ x)

/-- The function `log |u|²` turns products into sums. -/
theorem logNormSq_mul (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) ∞ v) (hv₀ : ∀ x, v x ≠ 0) :
    logNormSq (u * v) (hu.mul hv) (fun x ↦ mul_ne_zero (hu₀ x) (hv₀ x)) =
      logNormSq u hu hu₀ + logNormSq v hv hv₀ :=
  SmoothBundleForm.ext fun x w ↦ by
    simp [RoughForm.ofFunction_apply, mul_pow, Real.log_mul, hu₀ x, hv₀ x]

/-! ### Conjugation and the exterior derivative -/

/-- The function `log |u|²` is real. -/
@[simp]
theorem mapCoeff_conj_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (logNormSq u hu hu₀) = logNormSq u hu hu₀ :=
  SmoothBundleForm.ext fun x w ↦ by
    rw [coe_mapCoeff, RoughForm.mapCoeff_apply, coe_logNormSq, RoughForm.ofFunction_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_ofReal]

/-- The logarithmic derivative is closed. -/
@[simp]
theorem mextDerivₗ_dlog (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    mextDerivₗ I 1 (dlog u hu hu₀) = 0 :=
  Subtype.ext <| by
    have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
    rw [mextDerivₗ_apply, coe_dlog, mextDeriv_mlogDeriv (hu.of_le (by simp)) hu₀,
      ZeroMemClass.coe_zero]

private theorem hasFDerivAt_log_norm_sq {z : ℂ} (hz : z ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z : ℂ ↦ (Real.log (‖z‖ ^ 2) : ℂ)) L z ∧
      ∀ w, L w = z⁻¹ * w + (starRingEnd ℂ) (z⁻¹ * w) := by
  refine ⟨_, Complex.ofRealCLM.hasFDerivAt.comp z
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log (by simpa using hz)), fun w ↦ ?_⟩
  have hre : (z⁻¹ * w).re = (‖z‖ ^ 2)⁻¹ * inner ℝ z w := by
    rw [Complex.inv_def, Complex.inner, Complex.normSq_eq_norm_sq, mul_comm w,
      mul_right_comm, mul_comm, Complex.re_ofReal_mul]
  rw [Complex.add_conj, hre]
  simp [mul_left_comm, -Complex.inner]

/-- The differential of `log |u|²` is the sum of `dlog u` and its conjugate. -/
theorem mextDerivₗ_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    mextDerivₗ I 0 (logNormSq u hu hu₀) =
      dlog u hu hu₀ + mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (dlog u hu hu₀) :=
  SmoothBundleForm.ext fun x w ↦ by
    obtain ⟨L, hL, hLw⟩ := hasFDerivAt_log_norm_sq (hu₀ x)
    rw [mextDerivₗ_apply, coe_logNormSq, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    have h := mvfderiv_comp_apply_of_differentiableAt hL.differentiableAt
      (hu.mdifferentiable (by simp) x) (w 0)
    rw [hL.fderiv, hLw] at h
    rw [Submodule.coe_add, Pi.add_apply, _root_.add_apply, coe_mapCoeff,
      RoughForm.mapCoeff_apply, coe_dlog, mlogDeriv_apply]
    exact h

/-! ### Types, `∂` and `∂bar` -/

section Pseudoholomorphic

open SmoothAlmostComplexStructure

variable {J : SmoothAlmostComplexStructure I M}
  (hJ : IsPseudoholomorphic J (ofComplexManifold ℂ ℂ) u)

include hJ in
/-- The logarithmic derivative of a nowhere vanishing pseudoholomorphic function has type
`(1,0)`. -/
theorem isOfType_dlog (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    (dlog u hu hu₀).IsOfType J 1 0 :=
  isOfType_one_zero_iff.2 fun x v ↦ by
    have h := (J.dbarFunction_eq_zero_iff u x).1
      ((J.dbarFunction_eq_zero_iff_isPseudoholomorphicAt (hJ.mdifferentiable x)).2
        (hJ.isPseudoholomorphicAt x)) v
    rw [coe_dlog, mlogDeriv_apply, mlogDeriv_apply, Matrix.cons_val_zero, Matrix.cons_val_zero, h,
      mul_smul_comm]

include hJ in
/-- The conjugate of the logarithmic derivative of a nowhere vanishing pseudoholomorphic function
has type `(0,1)`. -/
theorem isOfType_mapCoeff_conj_dlog (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (dlog u hu hu₀)).IsOfType J 0 1 :=
  (isOfType_dlog hJ hu hu₀).mapCoeff_of_map_smul_conj (by simp)

include hJ in
/-- For a nowhere vanishing pseudoholomorphic function `u`, `∂ log |u|² = dlog u`. -/
theorem del_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.del (logNormSq u hu hu₀) = dlog u hu hu₀ := by
  rw [(isOfType_zero_zero _ J).del_eq, mextDerivₗ_logNormSq, map_add,
    (isOfType_dlog hJ hu hu₀).typeProjection_self,
    (isOfType_mapCoeff_conj_dlog hJ hu hu₀).typeProjection_of_ne (by simp), add_zero]

include hJ in
/-- For a nowhere vanishing pseudoholomorphic function `u`, `∂bar log |u|²` is the conjugate of
`dlog u`. -/
theorem delBar_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.delBar (logNormSq u hu hu₀) =
      mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (dlog u hu hu₀) := by
  rw [(isOfType_zero_zero _ J).delBar_eq, mextDerivₗ_logNormSq, map_add,
    (isOfType_mapCoeff_conj_dlog hJ hu hu₀).typeProjection_self,
    (isOfType_dlog hJ hu hu₀).typeProjection_of_ne (by simp)]
  exact zero_add _

include hJ in
/-- The logarithmic derivative of a nowhere vanishing pseudoholomorphic function is `∂`-closed. -/
theorem del_dlog (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.del (dlog u hu hu₀) = 0 := by
  rw [(isOfType_dlog hJ hu hu₀).del_eq, mextDerivₗ_dlog, map_zero]

include hJ in
/-- The logarithmic derivative of a nowhere vanishing pseudoholomorphic function is
`∂bar`-closed. -/
theorem delBar_dlog (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.delBar (dlog u hu hu₀) = 0 := by
  rw [(isOfType_dlog hJ hu hu₀).delBar_eq, mextDerivₗ_dlog, map_zero]

include hJ in
/-- The function `log |u|²` of a nowhere vanishing pseudoholomorphic function is pluriharmonic. -/
theorem del_delBar_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.del (J.delBar (logNormSq u hu hu₀)) = 0 := by
  rw [delBar_logNormSq hJ, ← mapCoeff_delBar_of_map_smul_conj J (by simp), delBar_dlog hJ, map_zero]

end Pseudoholomorphic

/-! ### Pullback -/

section Pullback

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {f : N → M}

/-- The pullback of `log |u|²` along `f` is `log |u ∘ f|²`. -/
@[simp]
theorem mpullback_logNormSq (hf : ContMDiff I' I ∞ f) (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u)
    (hu₀ : ∀ x, u x ≠ 0) : mpullback f hf (logNormSq u hu hu₀) =
      logNormSq (u ∘ f) (hu.comp hf) fun x ↦ hu₀ (f x) :=
  Subtype.ext <| by
    rw [coe_mpullback, coe_logNormSq, coe_logNormSq, TauCeti.mpullback_ofFunction]
    rfl

/-- The pullback of `dlog u` along `f` is `dlog (u ∘ f)`. -/
@[simp]
theorem mpullback_dlog (hf : ContMDiff I' I ∞ f) (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u)
    (hu₀ : ∀ x, u x ≠ 0) : mpullback f hf (dlog u hu hu₀) =
      dlog (u ∘ f) (hu.comp hf) fun x ↦ hu₀ (f x) :=
  SmoothBundleForm.ext fun x w ↦ by
    rw [mpullback_apply, coe_dlog, coe_dlog, mlogDeriv_apply, mlogDeriv_apply,
      mvfderiv_comp_apply x (hu.mdifferentiable (by simp) (f x)) (hf.mdifferentiable (by simp) x),
      Function.comp_apply]

end Pullback

end TauCeti.SmoothForm
