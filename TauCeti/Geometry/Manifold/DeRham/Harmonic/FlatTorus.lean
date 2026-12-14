/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.HodgeLaplacian
public import TauCeti.Analysis.InnerProductSpace.Euclidean.VolumeForm
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.DifferentialForm
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Orientation
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.HodgeStar

/-!
# Forms depending on one coordinate on the flat two-torus

On the flat torus `T² = ℝ² / ℤ²` (`TauCeti.FlatTorus 2`), with its flat metric and the standard
orientation (`TauCeti.FlatTorus.orientation`), with coordinates `x₀, x₁` read through the
projection `π : ℝ² → T²`, this file computes the Hodge theory of the forms which only depend on
`x₀`. For a smooth `1`-periodic function `g : ℝ → ℝ` let

* `g(x₀) dx₀ ∧ dx₁` be the two-form `TauCeti.FlatTorus.funVolumeForm g`, and
* `g(x₀) dx₁` the one-form `TauCeti.FlatTorus.funDxOne g`,

the descents of the corresponding translation-invariant forms of `ℝ²`
(`TauCeti.FlatTorus.mpullback_mk_funVolumeForm_apply`,
`TauCeti.FlatTorus.mpullback_mk_funDxOne_apply`). Both are linear in `g`. Their exterior
derivative and codifferential are

`d(g(x₀) dx₁) = g'(x₀) dx₀ ∧ dx₁`, `d*(g(x₀) dx₀ ∧ dx₁) = -g'(x₀) dx₁`

(`TauCeti.FlatTorus.mextDerivₗ_funDxOne`, `TauCeti.FlatTorus.codifferential_funVolumeForm`), so the
Hodge Laplacian `Δ = dd*` of `g(x₀) dx₀ ∧ dx₁` is `-g''(x₀) dx₀ ∧ dx₁`
(`TauCeti.FlatTorus.hodgeLaplacian_funVolumeForm`). These are computed on `ℝ²`, where the
codifferential is `-∑ᵢ ι_{eᵢ} ∂ᵢ`, and transported to `T²` along `π`, which is an
orientation-preserving local isometry.

In particular the constant multiples `c dx₀ ∧ dx₁` are harmonic
(`TauCeti.FlatTorus.funVolumeForm_const_mem_harmonicForms`), so each is its own harmonic
projection (`TauCeti.FlatTorus.harmonicProjectionTop_funVolumeForm_const`), for the harmonic
projection of `TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree`.

## Main definitions

* `TauCeti.FlatTorus.funVolumeForm g hg hp`: the two-form `g(x₀) dx₀ ∧ dx₁` on `T²`.
* `TauCeti.FlatTorus.funDxOne g hg hp`: the one-form `g(x₀) dx₁` on `T²`.

## Main results

* `TauCeti.FlatTorus.mpullback_mk_funVolumeForm_apply`,
  `TauCeti.FlatTorus.mpullback_mk_funDxOne_apply`: their pullbacks to `ℝ²`.
* `TauCeti.FlatTorus.mextDerivₗ_funDxOne`: `d(g(x₀) dx₁) = g'(x₀) dx₀ ∧ dx₁`.
* `TauCeti.FlatTorus.codifferential_funVolumeForm`: `d*(g(x₀) dx₀ ∧ dx₁) = -g'(x₀) dx₁`.
* `TauCeti.FlatTorus.hodgeLaplacian_funVolumeForm`: `Δ(g(x₀) dx₀ ∧ dx₁) = -g''(x₀) dx₀ ∧ dx₁`.
* `TauCeti.FlatTorus.funVolumeForm_const_mem_harmonicForms`,
  `TauCeti.FlatTorus.harmonicProjectionTop_funVolumeForm_const`: `c dx₀ ∧ dx₁` is harmonic.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.10 (the Green operator).
-/

public section

noncomputable section

open Module TauCeti.Manifold.Orientation
open scoped Manifold ContDiff

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

namespace FlatTorus

/-! ### Forms on the plane -/

/-- The plane `ℝ²` has dimension two. -/
private theorem fact_finrank_two : Fact (finrank ℝ (ℝ^2) = 2) :=
  ⟨by simp⟩

attribute [local instance] fact_finrank_two

/-- The standard orientation of `ℝ²`, in which the standard basis is positive. -/
private abbrev planeOrientation : Orientation ℝ (ℝ^2) (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- The coordinate one-form `dx₁` of `ℝ²`. -/
private def planeDxOne : (ℝ^2) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ^2) ℝ 0 (EuclideanSpace.proj (1 : Fin 2))

private theorem planeDxOne_apply (v : Fin 1 → ℝ^2) : planeDxOne v = v 0 1 :=
  (rfl)

variable {g : ℝ → ℝ}

/-- The derivative of `x ↦ g(x₀)` on `ℝ²` is `g'(x₀) dx₀`. -/
private theorem hasFDerivAt_comp_proj_zero (hg : Differentiable ℝ g) (x : ℝ^2) :
    HasFDerivAt (fun y : ℝ^2 ↦ g (y 0))
      (deriv g (x 0) • (EuclideanSpace.proj (0 : Fin 2) : (ℝ^2) →L[ℝ] ℝ)) x :=
  (hg (x 0)).hasDerivAt.comp_hasFDerivAt x
    (EuclideanSpace.proj (0 : Fin 2) : (ℝ^2) →L[ℝ] ℝ).hasFDerivAt

/-- `d(g(x₀) dx₁) = g'(x₀) dx₀ ∧ dx₁` on `ℝ²`. -/
private theorem extDeriv_smul_planeDxOne (hg : Differentiable ℝ g) (x : ℝ^2) :
    extDeriv (fun y : ℝ^2 ↦ g (y 0) • planeDxOne) x =
      deriv g (x 0) • planeOrientation.volumeFormL := by
  have hd := (hasFDerivAt_comp_proj_zero hg x).smul_const planeDxOne
  ext v
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hd.fderiv, smul_apply,
    Orientation.volumeFormL_apply, EuclideanSpace.volumeForm_basisFun_orientation_two,
    Fin.sum_univ_two]
  simp [Fin.removeNth, Fin.tail, planeDxOne_apply]
  ring

/-- `d*(g(x₀) dx₀ ∧ dx₁) = -g'(x₀) dx₁` on `ℝ²`: the codifferential is `-∑ᵢ ι_{eᵢ} ∂ᵢ`, and only
`∂₀` is nonzero, with `ι_{e₀}(dx₀ ∧ dx₁) = dx₁`. -/
private theorem codifferential_smul_volumeFormL (hg : Differentiable ℝ g) (x : ℝ^2) :
    planeOrientation.codifferential (by simp : 1 + 1 + 0 = finrank ℝ (ℝ^2))
      (fun y ↦ g (y 0) • planeOrientation.volumeFormL) x = -deriv g (x 0) • planeDxOne := by
  have hd := (hasFDerivAt_comp_proj_zero hg x).smul_const planeOrientation.volumeFormL
  rw [planeOrientation.codifferential_eq_neg_sum_curryLeft (EuclideanSpace.basisFun (Fin 2) ℝ),
    hd.fderiv]
  ext v
  simp [Fin.sum_univ_two, EuclideanSpace.volumeForm_basisFun_orientation_two, planeDxOne_apply]

/-- The function `x ↦ g(x₀)` on `ℝ²` is smooth when `g` is. -/
private theorem contDiff_comp_proj_zero (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y : ℝ^2 ↦ g (y 0)) :=
  hg.comp (EuclideanSpace.proj (0 : Fin 2) : (ℝ^2) →L[ℝ] ℝ).contDiff

variable {k : ℕ}

/-- The smooth `k`-form `g(x₀) α` on `ℝ²`, for a constant `k`-form `α`: the constant form `α`
multiplied by the smooth function `x ↦ g(x₀)`. -/
private def planeFunSmul (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (α : (ℝ^2) [⋀^Fin k]→L[ℝ] ℝ) :
    SmoothForm 𝓘(ℝ, ℝ^2) (ℝ^2) ℝ k :=
  SmoothForm.funSMulₗ ⟨fun y ↦ g (y 0), (contDiff_comp_proj_zero hg).contMDiff⟩
    (SmoothForm.const α)

/-- The value of `g(x₀) α` at `y`, read off `SmoothForm.coe_funSMulₗ` and
`SmoothForm.const_apply`. -/
private theorem coe_planeFunSmul (hg : ContDiff ℝ ∞ g) (α : (ℝ^2) [⋀^Fin k]→L[ℝ] ℝ) :
    ((planeFunSmul g hg α).val : (ℝ^2) → (ℝ^2) [⋀^Fin k]→L[ℝ] ℝ) = fun y ↦ g (y 0) • α :=
  (SmoothForm.coe_funSMulₗ _ (SmoothForm.const α)).trans <| funext fun y ↦
    congrArg (g (y 0) • ·) <| ContinuousAlternatingMap.ext fun v ↦
      -- The tangent spaces of `ℝ²` are `ℝ²`, and `fromTangentSpace` is the identity.
      (SmoothForm.const_apply α y v).trans (congrArg α rfl)

private theorem planeFunSmul_apply (hg : ContDiff ℝ ∞ g) (α : (ℝ^2) [⋀^Fin k]→L[ℝ] ℝ)
    (y : ℝ^2) (v : Fin k → ℝ^2) : (planeFunSmul g hg α).val y v = g (y 0) * α v :=
  congrFun (congrArg DFunLike.coe (congrFun (coe_planeFunSmul hg α) y)) v

/-- A `1`-periodic function of `x₀` is invariant under the translations by `ℤ²`. -/
private theorem apply_vadd_zero (hp : ∀ t, g (t + 1) = g t) (l : lattice 2) (x : ℝ^2) :
    g ((l +ᵥ x) 0) = g (x 0) := by
  obtain ⟨k, hk⟩ := mem_lattice_iff.1 l.property 0
  rw [Submodule.vadd_def, vadd_eq_add, PiLp.add_apply, hk, add_comm, ← mul_one (k : ℝ)]
  exact Function.Periodic.int_mul (c := 1) hp k (x 0)

/-- The form `g(x₀) α` of `ℝ²` is invariant under the translations by `ℤ²`. -/
private theorem mpullback_vadd_planeFunSmul (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t)
    (α : (ℝ^2) [⋀^Fin k]→L[ℝ] ℝ) (l : lattice 2) :
    SmoothForm.mpullback (l +ᵥ ·) (contMDiff_const_vadd l) (planeFunSmul g hg α) =
      planeFunSmul g hg α :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [SmoothForm.mpullback_apply, mfderiv_vadd]
    exact (planeFunSmul_apply hg α _ _).trans <|
      (congrArg (· * α v) (apply_vadd_zero hp l x)).trans (planeFunSmul_apply hg α x v).symm

/-! ### Descent to the torus -/

/-- The form `g(x₀) α` on the flat torus, the descent of the translation-invariant form
`g(x₀) α` of `ℝ²`. -/
private def funSmul (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t)
    (α : (ℝ^2) [⋀^Fin k]→L[ℝ] ℝ) : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ k :=
  SmoothForm.addDescend (planeFunSmul g hg α) (mpullback_vadd_planeFunSmul hg hp α)

private theorem mpullback_mk_funSmul (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t)
    (α : (ℝ^2) [⋀^Fin k]→L[ℝ] ℝ) :
    SmoothForm.mpullback mk contMDiff_mk (funSmul g hg hp α) = planeFunSmul g hg α :=
  mpullback_mk_addDescend _

/-- `g(x₀) α` is linear in `g`: two such forms agree when their coefficients are related
linearly. -/
private theorem funSmul_eq_smul_add_smul (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (hp₁ : ∀ t, g₁ (t + 1) = g₁ t)
    (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t) (α : (ℝ^2) [⋀^Fin k]→L[ℝ] ℝ)
    (a b : ℝ) (hg₁₂ : ∀ t, g t = a * g₁ t + b * g₂ t) :
    funSmul g hg hp α = a • funSmul g₁ hg₁ hp₁ α + b • funSmul g₂ hg₂ hp₂ α := by
  refine mpullback_mk_injective (Subtype.ext (funext fun x ↦ ?_))
  simp only [map_add, map_smul, mpullback_mk_funSmul, Submodule.coe_add, Submodule.coe_smul,
    Pi.add_apply, coe_planeFunSmul]
  -- The forms of `ℝ²` take values in the alternating maps on its tangent spaces, which are `ℝ²`.
  change g (x 0) • α = a • g₁ (x 0) • α + b • g₂ (x 0) • α
  rw [hg₁₂, add_smul, mul_smul, mul_smul]

variable (g)

/-- The two-form `g(x₀) dx₀ ∧ dx₁` on the flat torus `ℝ² / ℤ²`, for a smooth `1`-periodic function
`g`: the descent of the translation-invariant two-form `g(x₀) dx₀ ∧ dx₁` of `ℝ²`
(`TauCeti.FlatTorus.mpullback_mk_funVolumeForm_apply`). -/
def funVolumeForm (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t) :
    SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2 :=
  funSmul g hg hp planeOrientation.volumeFormL

/-- The one-form `g(x₀) dx₁` on the flat torus `ℝ² / ℤ²`, for a smooth `1`-periodic function `g`:
the descent of the translation-invariant one-form `g(x₀) dx₁` of `ℝ²`
(`TauCeti.FlatTorus.mpullback_mk_funDxOne_apply`). -/
def funDxOne (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t) :
    SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 1 :=
  funSmul g hg hp planeDxOne

variable {g} (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t)

private theorem mpullback_mk_funVolumeForm :
    SmoothForm.mpullback mk contMDiff_mk (funVolumeForm g hg hp) =
      planeFunSmul g hg planeOrientation.volumeFormL :=
  mpullback_mk_funSmul hg hp _

private theorem mpullback_mk_funDxOne :
    SmoothForm.mpullback mk contMDiff_mk (funDxOne g hg hp) = planeFunSmul g hg planeDxOne :=
  mpullback_mk_funSmul hg hp _

/-- Read on `ℝ²` along `π`, `g(x₀) dx₀ ∧ dx₁` evaluates on `(v, w)` as
`g(x₀) (v₀ w₁ - w₀ v₁)`. -/
@[simp]
theorem mpullback_mk_funVolumeForm_apply (x : ℝ^2) (v : Fin 2 → ℝ^2) :
    mpullback 𝓘(ℝ, ℝ^2) 𝓘(ℝ, ℝ^2) mk (funVolumeForm g hg hp).val x v =
      g (x 0) * (v 0 0 * v 1 1 - v 1 0 * v 0 1) := by
  rw [← SmoothForm.coe_mpullback _ contMDiff_mk, mpullback_mk_funVolumeForm, planeFunSmul_apply]
  exact congrArg (g (x 0) * ·) ((Orientation.volumeFormL_apply _ v).trans
    (EuclideanSpace.volumeForm_basisFun_orientation_two v))

/-- Read on `ℝ²` along `π`, `g(x₀) dx₁` evaluates on `v` as `g(x₀) v₁`. -/
@[simp]
theorem mpullback_mk_funDxOne_apply (x : ℝ^2) (v : Fin 1 → ℝ^2) :
    mpullback 𝓘(ℝ, ℝ^2) 𝓘(ℝ, ℝ^2) mk (funDxOne g hg hp).val x v = g (x 0) * v 0 1 := by
  rw [← SmoothForm.coe_mpullback _ contMDiff_mk, mpullback_mk_funDxOne, planeFunSmul_apply,
    planeDxOne_apply]

/-! ### Linearity in the coefficient -/

/-- `g(x₀) dx₀ ∧ dx₁` is linear in `g`: if `g = c h`, it is `c` times `h(x₀) dx₀ ∧ dx₁`. -/
theorem funVolumeForm_eq_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hph : ∀ t, h (t + 1) = h t)
    (c : ℝ) (hgh : ∀ t, g t = c * h t) :
    funVolumeForm g hg hp = c • funVolumeForm h hh hph := by
  rw [funVolumeForm, funSmul_eq_smul_add_smul hg hp hh hph hh hph _ c 0 (by simpa using hgh),
    zero_smul, add_zero, funVolumeForm]

/-- `g(x₀) dx₀ ∧ dx₁` is additive in `g`. -/
theorem funVolumeForm_eq_add {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁)
    (hp₁ : ∀ t, g₁ (t + 1) = g₁ t) (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t)
    (hg₁₂ : ∀ t, g t = g₁ t + g₂ t) :
    funVolumeForm g hg hp = funVolumeForm g₁ hg₁ hp₁ + funVolumeForm g₂ hg₂ hp₂ := by
  rw [funVolumeForm, funSmul_eq_smul_add_smul hg hp hg₁ hp₁ hg₂ hp₂ _ 1 1 (by simpa using hg₁₂),
    one_smul, one_smul, funVolumeForm, funVolumeForm]

/-- `g(x₀) dx₁` is linear in `g`: if `g = c h`, it is `c` times `h(x₀) dx₁`. -/
theorem funDxOne_eq_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hph : ∀ t, h (t + 1) = h t)
    (c : ℝ) (hgh : ∀ t, g t = c * h t) :
    funDxOne g hg hp = c • funDxOne h hh hph := by
  rw [funDxOne, funSmul_eq_smul_add_smul hg hp hh hph hh hph _ c 0 (by simpa using hgh),
    zero_smul, add_zero, funDxOne]

/-- `g(x₀) dx₁` is additive in `g`. -/
theorem funDxOne_eq_add {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (hp₁ : ∀ t, g₁ (t + 1) = g₁ t)
    (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t) (hg₁₂ : ∀ t, g t = g₁ t + g₂ t) :
    funDxOne g hg hp = funDxOne g₁ hg₁ hp₁ + funDxOne g₂ hg₂ hp₂ := by
  rw [funDxOne, funSmul_eq_smul_add_smul hg hp hg₁ hp₁ hg₂ hp₂ _ 1 1 (by simpa using hg₁₂),
    one_smul, one_smul, funDxOne, funDxOne]

/-! ### Exterior derivative, codifferential and Hodge Laplacian -/

variable {g' : ℝ → ℝ} (hg' : ContDiff ℝ ∞ g') (hp' : ∀ t, g' (t + 1) = g' t)

/-- **The exterior derivative of `g(x₀) dx₁`** on the flat torus is `g'(x₀) dx₀ ∧ dx₁`. -/
theorem mextDerivₗ_funDxOne (hgg' : deriv g = g') :
    mextDerivₗ 𝓘(ℝ, ℝ^2) 1 (funDxOne g hg hp) = funVolumeForm g' hg' hp' := by
  subst hgg'
  refine mpullback_mk_injective ?_
  rw [← SmoothForm.mextDerivₗ_mpullback, mpullback_mk_funDxOne, mpullback_mk_funVolumeForm]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv, coe_planeFunSmul, coe_planeFunSmul]
  exact extDeriv_smul_planeDxOne (hg.differentiable (by simp)) x

/-- **The codifferential of `g(x₀) dx₀ ∧ dx₁`** on the flat torus is `-g'(x₀) dx₁`. -/
theorem codifferential_funVolumeForm (hgg' : deriv g = g') :
    SmoothForm.codifferential (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
      (funVolumeForm g hg hp) = -funDxOne g' hg' hp' := by
  subst hgg'
  refine mpullback_mk_injective ?_
  rw [← isLocalRiemannianIsometry_mk.codifferential_mpullback isOrientationPreservingAt_mk,
    map_neg, mpullback_mk_funVolumeForm, mpullback_mk_funDxOne, euclideanSpace_eq_model]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [SmoothForm.codifferential_model_apply, coe_planeFunSmul, Submodule.coe_neg,
    Pi.neg_apply, coe_planeFunSmul, codifferential_smul_volumeFormL (hg.differentiable (by simp))]
  exact neg_smul _ _

include hg' hp' in
/-- **The Hodge Laplacian of `g(x₀) dx₀ ∧ dx₁`** on the flat torus, `Δ = dd*` in the top degree,
is `-g''(x₀) dx₀ ∧ dx₁`. -/
theorem hodgeLaplacian_funVolumeForm {g'' : ℝ → ℝ} (hg'' : ContDiff ℝ ∞ g'')
    (hp'' : ∀ t, g'' (t + 1) = g'' t) (hgg' : deriv g = g') (hg'g'' : deriv g' = g'') :
    SmoothForm.hodgeLaplacian (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
      (funVolumeForm g hg hp) = -funVolumeForm g'' hg'' hp'' := by
  rw [SmoothForm.hodgeLaplacian_add_one_zero, codifferential_funVolumeForm hg hp hg' hp' hgg',
    map_neg, mextDerivₗ_funDxOne hg' hp' hg'' hp'' hg'g'']

/-! ### Harmonic forms -/

/-- `c dx₀ ∧ dx₁` is harmonic on the flat torus. -/
theorem funVolumeForm_const_mem_harmonicForms (c : ℝ) :
    funVolumeForm (fun _ ↦ c) contDiff_const (fun _ ↦ rfl) ∈
      harmonicForms (orientation 2) (by norm_num : 1 + 1 + 0 = 2) := by
  rw [mem_harmonicForms, hodgeLaplacian_funVolumeForm _ _ contDiff_const (fun _ ↦ rfl)
      contDiff_const (fun _ ↦ rfl) (deriv_const' c) (deriv_const' (0 : ℝ)), neg_eq_zero,
    funVolumeForm_eq_smul _ _ contDiff_const (fun _ ↦ rfl) 0 fun _ ↦ (zero_mul (1 : ℝ)).symm,
    zero_smul]

/-- `c dx₀ ∧ dx₁` is its own harmonic projection. -/
theorem harmonicProjectionTop_funVolumeForm_const (c : ℝ) :
    (harmonicProjectionTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
        (funVolumeForm (fun _ ↦ c) contDiff_const (fun _ ↦ rfl)) :
        SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2) =
      funVolumeForm (fun _ ↦ c) contDiff_const (fun _ ↦ rfl) :=
  coe_harmonicProjectionTop_of_mem _ _ (funVolumeForm_const_mem_harmonicForms c)

end FlatTorus

end TauCeti
