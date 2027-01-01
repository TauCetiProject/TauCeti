/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Algebra
public import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Log.NormSq

/-!
# The forms `log |u|²` and `dlog u` of a nowhere vanishing function

For a nowhere vanishing smooth complex function `u` on a manifold, `log |u|²` is a smooth function
and the logarithmic derivative `dlog u = u⁻¹ du` is a smooth closed `1`-form. They are related by
`d log |u|² = dlog u + conj (dlog u)`.

If the manifold carries an almost complex structure for which `u` is pseudoholomorphic, for
instance if `u` is a holomorphic function on a complex manifold, then `dlog u` has type `(1,0)`, and
the two summands are `∂ log |u|²` and `∂bar log |u|²`. In particular `log |u|²` is pluriharmonic:
`∂ ∂bar log |u|² = 0`. When `u` is a coordinate function on the complement of its zeros, these are
the forms `log |z|²`, `dz / z` and `d(conj z) / conj z`, in terms of which forms with logarithmic
singularities along the hypersurface `z = 0` are classically defined.

No integrability of the almost complex structure is needed.

## Main definitions

* `TauCeti.SmoothForm.logDeriv`: the smooth `1`-form `dlog u`.
* `TauCeti.SmoothForm.logNormSq`: the smooth `0`-form `log |u|²`.

## Main results

* `TauCeti.SmoothForm.logDeriv_mul`, `TauCeti.SmoothForm.logNormSq_mul`: products become sums.
* `TauCeti.SmoothForm.mextDerivₗ_logNormSq`: `d log |u|² = dlog u + conj (dlog u)`.
* `TauCeti.SmoothForm.del_logNormSq`, `TauCeti.SmoothForm.delBar_logNormSq`,
  `TauCeti.SmoothForm.del_delBar_logNormSq`: `∂ log |u|² = dlog u`, its conjugate, and
  pluriharmonicity, for pseudoholomorphic `u`.
* `TauCeti.SmoothForm.mpullback_logDeriv`, `TauCeti.SmoothForm.mpullback_logNormSq`: naturality.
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
def logDeriv (u : M → ℂ) (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    SmoothForm I M ℂ 1 :=
  ⟨mlogDeriv I u, (isSmoothForm_mlogDeriv (n := ∞) (by simpa using hu) hu₀).mem_smoothBundleForms⟩

/-- The rough form underlying `dlog u` is the logarithmic derivative of `u`. -/
@[simp]
theorem coe_logDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    (logDeriv u hu hu₀).val = mlogDeriv I u :=
  (rfl)

/-- The function `log |u|²` of a nowhere vanishing smooth complex function `u`, as a smooth
complex-valued `0`-form. -/
def logNormSq (u : M → ℂ) (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    SmoothForm I M ℂ 0 :=
  ofFunction ⟨fun x ↦ (Real.log (‖u x‖ ^ 2) : ℂ), fun x ↦
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (contDiffAt_id.log_norm_sq ℝ (hu₀ x))).contMDiffAt.comp x (hu x)⟩

/-- The rough form underlying the `0`-form `log |u|²` is that of the function `log |u|²`. -/
@[simp]
theorem coe_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    (logNormSq u hu hu₀).val = RoughForm.ofFunction I fun x ↦ (Real.log (‖u x‖ ^ 2) : ℂ) := by
  rw [logNormSq]
  exact coe_ofFunction _

/-! ### Products -/

/-- The logarithmic derivative turns products into sums. -/
theorem logDeriv_mul (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) ∞ v) (hv₀ : ∀ x, v x ≠ 0) :
    logDeriv (u * v) (hu.mul hv) (fun x ↦ mul_ne_zero (hu₀ x) (hv₀ x)) =
      logDeriv u hu hu₀ + logDeriv v hv hv₀ :=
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
theorem mextDerivₗ_logDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    mextDerivₗ I 1 (logDeriv u hu hu₀) = 0 :=
  Subtype.ext <| by
    have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
    rw [mextDerivₗ_apply, coe_logDeriv, mextDeriv_mlogDeriv (hu.of_le (by simp)) hu₀,
      ZeroMemClass.coe_zero]

/-- The differential of `log |u|²` is the sum of `dlog u` and its conjugate. -/
theorem mextDerivₗ_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    mextDerivₗ I 0 (logNormSq u hu hu₀) =
      logDeriv u hu hu₀ + mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (logDeriv u hu hu₀) :=
  SmoothBundleForm.ext fun x w ↦ by
    have hL := Complex.hasFDerivAt_ofReal_log_norm_sq (hu₀ x)
    rw [mextDerivₗ_apply, coe_logNormSq, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    have h := mvfderiv_comp_apply_of_differentiableAt hL.differentiableAt
      (hu.mdifferentiable (by simp) x) (w 0)
    rw [hL.fderiv, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply'] at h
    rw [Submodule.coe_add, Pi.add_apply, _root_.add_apply, coe_mapCoeff,
      RoughForm.mapCoeff_apply, coe_logDeriv, mlogDeriv_apply]
    exact h

/-! ### Types, `∂` and `∂bar` -/

section Pseudoholomorphic

open SmoothAlmostComplexStructure

variable {J : SmoothAlmostComplexStructure I M}
  (hJ : IsPseudoholomorphic J (ofComplexManifold ℂ ℂ) u)

include hJ in
/-- The logarithmic derivative of a nowhere vanishing pseudoholomorphic function has type
`(1,0)`. -/
theorem isOfType_logDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    (logDeriv u hu hu₀).IsOfType J 1 0 :=
  isOfType_one_zero_iff.2 fun x v ↦ by
    have h := (J.dbarFunction_eq_zero_iff u x).1
      ((J.dbarFunction_eq_zero_iff_isPseudoholomorphicAt (hJ.mdifferentiable x)).2
        (hJ.isPseudoholomorphicAt x)) v
    rw [coe_logDeriv, mlogDeriv_apply, mlogDeriv_apply, Matrix.cons_val_zero, Matrix.cons_val_zero,
      h, mul_smul_comm]

include hJ in
/-- The conjugate of the logarithmic derivative of a nowhere vanishing pseudoholomorphic function
has type `(0,1)`. -/
theorem isOfType_mapCoeff_conj_logDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (logDeriv u hu hu₀)).IsOfType J 0 1 :=
  (isOfType_logDeriv hJ hu hu₀).mapCoeff_of_map_smul_conj (by simp)

include hJ in
/-- For a nowhere vanishing pseudoholomorphic function `u`, `∂ log |u|² = dlog u`. -/
theorem del_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.del (logNormSq u hu hu₀) = logDeriv u hu hu₀ := by
  rw [(isOfType_zero_zero _ J).del_eq, mextDerivₗ_logNormSq, map_add,
    (isOfType_logDeriv hJ hu hu₀).typeProjection_self,
    (isOfType_mapCoeff_conj_logDeriv hJ hu hu₀).typeProjection_of_ne (by simp), add_zero]

include hJ in
/-- For a nowhere vanishing pseudoholomorphic function `u`, `∂bar log |u|²` is the conjugate of
`dlog u`. -/
theorem delBar_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.delBar (logNormSq u hu hu₀) =
      mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (logDeriv u hu hu₀) := by
  rw [(isOfType_zero_zero _ J).delBar_eq, mextDerivₗ_logNormSq, map_add,
    (isOfType_mapCoeff_conj_logDeriv hJ hu hu₀).typeProjection_self,
    (isOfType_logDeriv hJ hu hu₀).typeProjection_of_ne (by simp)]
  exact zero_add _

include hJ in
/-- The logarithmic derivative of a nowhere vanishing pseudoholomorphic function is `∂`-closed. -/
theorem del_logDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.del (logDeriv u hu hu₀) = 0 := by
  rw [(isOfType_logDeriv hJ hu hu₀).del_eq, mextDerivₗ_logDeriv, map_zero]

include hJ in
/-- The logarithmic derivative of a nowhere vanishing pseudoholomorphic function is
`∂bar`-closed. -/
theorem delBar_logDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.delBar (logDeriv u hu hu₀) = 0 := by
  rw [(isOfType_logDeriv hJ hu hu₀).delBar_eq, mextDerivₗ_logDeriv, map_zero]

include hJ in
/-- The function `log |u|²` of a nowhere vanishing pseudoholomorphic function is pluriharmonic. -/
theorem del_delBar_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.del (J.delBar (logNormSq u hu hu₀)) = 0 := by
  rw [delBar_logNormSq hJ, ← mapCoeff_delBar_of_map_smul_conj J (by simp), delBar_logDeriv hJ,
    map_zero]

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
theorem mpullback_logDeriv (hf : ContMDiff I' I ∞ f) (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u)
    (hu₀ : ∀ x, u x ≠ 0) : mpullback f hf (logDeriv u hu hu₀) =
      logDeriv (u ∘ f) (hu.comp hf) fun x ↦ hu₀ (f x) :=
  SmoothBundleForm.ext fun x w ↦ by
    rw [mpullback_apply, coe_logDeriv, coe_logDeriv, mlogDeriv_apply, mlogDeriv_apply,
      mvfderiv_comp_apply x (hu.mdifferentiable (by simp) (f x)) (hf.mdifferentiable (by simp) x),
      Function.comp_apply]

end Pullback

end TauCeti.SmoothForm
