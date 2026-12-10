/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.HodgeLaplacian
public import TauCeti.Analysis.Calculus.PeriodicDeriv
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree
public import TauCeti.Geometry.Manifold.DifferentialForm.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Orientation
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.HodgeStar

/-!
# The Green operator and the primitive selector on the flat two-torus

On the flat torus `T² = ℝ² / ℤ²` (`TauCeti.FlatTorus 2`), with its flat metric and the standard
orientation (`TauCeti.FlatTorus.orientation`), with coordinates `x₀, x₁` read through the
projection `π : ℝ² → T²`, this file computes the Hodge theory of the forms which only depend on
`x₀`. For a smooth `1`-periodic function `g : ℝ → ℝ` let

* `g(x₀) dx₀ ∧ dx₁` be the two-form `TauCeti.FlatTorus.funVolumeForm g`, and
* `g(x₀) dx₁` the one-form `TauCeti.FlatTorus.funDxOne g`,

the descents of the corresponding translation-invariant forms of `ℝ²`
(`TauCeti.FlatTorus.mpullback_mk_funVolumeForm_apply`,
`TauCeti.FlatTorus.mpullback_mk_funDxOne_apply`). Their exterior derivative and codifferential are

`d(g(x₀) dx₁) = g'(x₀) dx₀ ∧ dx₁`, `d*(g(x₀) dx₀ ∧ dx₁) = -g'(x₀) dx₁`

(`TauCeti.FlatTorus.mextDerivₗ_funDxOne`, `TauCeti.FlatTorus.codifferential_funVolumeForm`), so the
Hodge Laplacian `Δ = dd*` of `g(x₀) dx₀ ∧ dx₁` is `-g''(x₀) dx₀ ∧ dx₁`
(`TauCeti.FlatTorus.hodgeLaplacian_funVolumeForm`). These are computed on `ℝ²`, where the
codifferential is `-∑ᵢ ι_{eᵢ} ∂ᵢ`, and transported to `T²` along `π`, which is an
orientation-preserving local isometry.

**The primitive selector.** For the Fourier mode `η = cos(2πx₀) dx₀ ∧ dx₁` this gives
`Δη = 4π² η`, and `η = d((2π)⁻¹ sin(2πx₀) dx₁)` is exact, so its harmonic part vanishes. Hence
the Green operator of `TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree` is `G η = (4π²)⁻¹ η`
(`TauCeti.FlatTorus.greenOperatorTop_funVolumeForm_cos`), and the primitive selector
`S = d* ∘ G` gives the coexact primitive

`S η = d*((4π²)⁻¹ η) = (2π)⁻¹ sin(2πx₀) dx₁`,

with `d(S η) = η` (`TauCeti.FlatTorus.primitiveSelectorTop_funVolumeForm_cos`). This fixes the
sign convention of `d*`: with the opposite sign, `S η` would be `-(2π)⁻¹ sin(2πx₀) dx₁`, whose
exterior derivative is `-η`. In the angles `θ = 2πx₀`, `φ = 2πx₁` the form `η` is
`(4π²)⁻¹ cos θ dθ ∧ dφ` and `S η` is `(4π²)⁻¹ sin θ dφ`, the check on the flat torus
`(ℝ / 2πℤ)²` up to its rescaling to `ℝ² / ℤ²`.

**Harmonic parts.** The constant multiples `c dx₀ ∧ dx₁` are harmonic
(`TauCeti.FlatTorus.funVolumeForm_const_mem_harmonicForms`), so each is its own harmonic
projection (`TauCeti.FlatTorus.harmonicProjectionTop_funVolumeForm_const`), and since
`cos(2πx₀) dx₀ ∧ dx₁` is exact, the harmonic projection of `(1 + s cos(2πx₀)) dx₀ ∧ dx₁` is
`dx₀ ∧ dx₁` for every `s`
(`TauCeti.FlatTorus.harmonicProjectionTop_funVolumeForm_one_add_mul_cos`). So along the path of
area forms `(1 + (t / 2) cos(2πx₀)) dx₀ ∧ dx₁` the harmonic part is constant, the hypothesis of
Moser's argument, while along `(1 + t) dx₀ ∧ dx₁` it is `(1 + t) dx₀ ∧ dx₁`.

## Main definitions

* `TauCeti.FlatTorus.funVolumeForm g hg hp`: the two-form `g(x₀) dx₀ ∧ dx₁` on `T²`.
* `TauCeti.FlatTorus.funDxOne g hg hp`: the one-form `g(x₀) dx₁` on `T²`.

## Main results

* `TauCeti.FlatTorus.mpullback_mk_funVolumeForm_apply`,
  `TauCeti.FlatTorus.mpullback_mk_funDxOne_apply`: their pullbacks to `ℝ²`.
* `TauCeti.FlatTorus.mextDerivₗ_funDxOne`: `d(g(x₀) dx₁) = g'(x₀) dx₀ ∧ dx₁`.
* `TauCeti.FlatTorus.codifferential_funVolumeForm`: `d*(g(x₀) dx₀ ∧ dx₁) = -g'(x₀) dx₁`.
* `TauCeti.FlatTorus.hodgeLaplacian_funVolumeForm`: `Δ(g(x₀) dx₀ ∧ dx₁) = -g''(x₀) dx₀ ∧ dx₁`.
* `TauCeti.FlatTorus.greenOperatorTop_funVolumeForm_cos`: `G η = (4π²)⁻¹ η`.
* `TauCeti.FlatTorus.primitiveSelectorTop_funVolumeForm_cos`: `S η = (2π)⁻¹ sin(2πx₀) dx₁`.
* `TauCeti.FlatTorus.harmonicProjectionTop_funVolumeForm_one_add_mul_cos`,
  `TauCeti.FlatTorus.harmonicProjectionTop_funVolumeForm_const`: harmonic parts.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.10 (the Green operator).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press
  (2017), §3.2 (Moser's argument).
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

/-- The volume form of `ℝ²` is `dx₀ ∧ dx₁`. -/
private theorem planeOrientation_volumeForm_apply (v : Fin 2 → ℝ^2) :
    planeOrientation.volumeForm v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
  rw [planeOrientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply]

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
    Orientation.volumeFormL_apply, planeOrientation_volumeForm_apply, Fin.sum_univ_two]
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
  simp [Fin.sum_univ_two, planeOrientation_volumeForm_apply, planeDxOne_apply]

/-- The function `x ↦ g(x₀)` on `ℝ²` is smooth when `g` is. -/
private theorem contDiff_comp_proj_zero (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y : ℝ^2 ↦ g (y 0)) :=
  hg.comp (EuclideanSpace.proj (0 : Fin 2) : (ℝ^2) →L[ℝ] ℝ).contDiff

/-- The smooth two-form `g(x₀) dx₀ ∧ dx₁` on `ℝ²`. -/
private def planeFunVolumeForm (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    SmoothForm 𝓘(ℝ, ℝ^2) (ℝ^2) ℝ 2 :=
  ⟨fun y ↦ g (y 0) • planeOrientation.volumeFormL,
    (isSmoothForm_modelSpace_iff.2
      ((contDiff_comp_proj_zero hg).smul contDiff_const)).mem_smoothBundleForms⟩

/-- The smooth one-form `g(x₀) dx₁` on `ℝ²`. -/
private def planeFunDxOne (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : SmoothForm 𝓘(ℝ, ℝ^2) (ℝ^2) ℝ 1 :=
  ⟨fun y ↦ g (y 0) • planeDxOne,
    (isSmoothForm_modelSpace_iff.2
      ((contDiff_comp_proj_zero hg).smul contDiff_const)).mem_smoothBundleForms⟩

private theorem coe_planeFunVolumeForm (hg : ContDiff ℝ ∞ g) :
    ((planeFunVolumeForm g hg).val : (ℝ^2) → (ℝ^2) [⋀^Fin 2]→L[ℝ] ℝ) =
      fun y ↦ g (y 0) • planeOrientation.volumeFormL :=
  (rfl)

private theorem coe_planeFunDxOne (hg : ContDiff ℝ ∞ g) :
    ((planeFunDxOne g hg).val : (ℝ^2) → (ℝ^2) [⋀^Fin 1]→L[ℝ] ℝ) =
      fun y ↦ g (y 0) • planeDxOne :=
  (rfl)

/-- A translation of `ℝ²` has derivative the identity. -/
private theorem mfderiv_vadd (l : lattice 2) (x : ℝ^2) (v : ℝ^2) :
    mfderiv 𝓘(ℝ, ℝ^2) 𝓘(ℝ, ℝ^2) (l +ᵥ · : (ℝ^2) → ℝ^2) x v = v := by
  have ht : (l +ᵥ · : (ℝ^2) → ℝ^2) = fun u ↦ (l : ℝ^2) + u :=
    funext fun u ↦ by rw [Submodule.vadd_def, vadd_eq_add]
  rw [ht]
  exact DFunLike.congr_fun ((hasFDerivAt_id x).const_add (l : ℝ^2)).hasMFDerivAt.mfderiv v

/-- A `1`-periodic function of `x₀` is invariant under the translations by `ℤ²`. -/
private theorem apply_vadd_zero (hp : ∀ t, g (t + 1) = g t) (l : lattice 2) (x : ℝ^2) :
    g ((l +ᵥ x) 0) = g (x 0) := by
  obtain ⟨k, hk⟩ := mem_lattice_iff.1 l.property 0
  rw [Submodule.vadd_def, vadd_eq_add, PiLp.add_apply, hk, add_comm, ← mul_one (k : ℝ)]
  exact Function.Periodic.int_mul (c := 1) hp k (x 0)

/-- The two-form `g(x₀) dx₀ ∧ dx₁` of `ℝ²` is invariant under the translations by `ℤ²`. -/
private theorem mpullback_vadd_planeFunVolumeForm (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t, g (t + 1) = g t) (l : lattice 2) :
    SmoothForm.mpullback (l +ᵥ ·) (contMDiff_const_vadd l) (planeFunVolumeForm g hg) =
      planeFunVolumeForm g hg :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [SmoothForm.mpullback_apply, funext fun i ↦ mfderiv_vadd l x (v i)]
    exact congrArg (· • planeOrientation.volumeFormL v) (apply_vadd_zero hp l x)

/-- The one-form `g(x₀) dx₁` of `ℝ²` is invariant under the translations by `ℤ²`. -/
private theorem mpullback_vadd_planeFunDxOne (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t)
    (l : lattice 2) :
    SmoothForm.mpullback (l +ᵥ ·) (contMDiff_const_vadd l) (planeFunDxOne g hg) =
      planeFunDxOne g hg :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [SmoothForm.mpullback_apply, funext fun i ↦ mfderiv_vadd l x (v i)]
    exact congrArg (· • planeDxOne v) (apply_vadd_zero hp l x)

/-! ### Descent to the torus -/

/-- The pullback along `π` of the descent of a translation-invariant form is that form. -/
private theorem mpullback_mk_addDescend {k : ℕ} {α : SmoothForm 𝓘(ℝ, ℝ^2) (ℝ^2) ℝ k}
    (hα : ∀ l : lattice 2, SmoothForm.mpullback (l +ᵥ ·) (contMDiff_const_vadd l) α = α) :
    SmoothForm.mpullback mk contMDiff_mk
      (SmoothForm.addDescend α hα : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ k) = α := by
  -- The projection `π` is the orbit map of the lattice.
  have key : ∀ (f : (ℝ^2) → FlatTorus 2) (hf : ContMDiff 𝓘(ℝ, ℝ^2) 𝓘(ℝ, ℝ^2) ∞ f),
      f = Quotient.mk _ →
        SmoothForm.mpullback f hf
          (SmoothForm.addDescend α hα : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ k) = α := by
    rintro f hf rfl
    exact SmoothForm.mpullback_addQuotientMk_addDescend
  exact key mk contMDiff_mk (funext mk_def)

/-- Pullback of forms along `π : ℝ² → T²` is injective. -/
private theorem mpullback_mk_injective {k : ℕ} :
    Function.Injective (SmoothForm.mpullback (F := ℝ) (k := k) (mk : (ℝ^2) → FlatTorus 2)
      contMDiff_mk) :=
  SmoothForm.mpullback_injective_of_surjective _ mk_surjective fun x ↦ by
    rw [mfderiv_mk]
    exact Function.surjective_id

variable (g)

/-- The two-form `g(x₀) dx₀ ∧ dx₁` on the flat torus `ℝ² / ℤ²`, for a smooth `1`-periodic function
`g`: the descent of the translation-invariant two-form `g(x₀) dx₀ ∧ dx₁` of `ℝ²`
(`TauCeti.FlatTorus.mpullback_mk_funVolumeForm_apply`). -/
def funVolumeForm (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t) :
    SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2 :=
  SmoothForm.addDescend (planeFunVolumeForm g hg) (mpullback_vadd_planeFunVolumeForm hg hp)

/-- The one-form `g(x₀) dx₁` on the flat torus `ℝ² / ℤ²`, for a smooth `1`-periodic function `g`:
the descent of the translation-invariant one-form `g(x₀) dx₁` of `ℝ²`
(`TauCeti.FlatTorus.mpullback_mk_funDxOne_apply`). -/
def funDxOne (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t) :
    SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 1 :=
  SmoothForm.addDescend (planeFunDxOne g hg) (mpullback_vadd_planeFunDxOne hg hp)

variable {g} (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t)

private theorem mpullback_mk_funVolumeForm :
    SmoothForm.mpullback mk contMDiff_mk (funVolumeForm g hg hp) = planeFunVolumeForm g hg :=
  mpullback_mk_addDescend _

private theorem mpullback_mk_funDxOne :
    SmoothForm.mpullback mk contMDiff_mk (funDxOne g hg hp) = planeFunDxOne g hg :=
  mpullback_mk_addDescend _

/-- Read on `ℝ²` along `π`, `g(x₀) dx₀ ∧ dx₁` evaluates on `(v, w)` as
`g(x₀) (v₀ w₁ - w₀ v₁)`. -/
theorem mpullback_mk_funVolumeForm_apply (x : ℝ^2) (v : Fin 2 → ℝ^2) :
    (SmoothForm.mpullback mk contMDiff_mk (funVolumeForm g hg hp)).val x v =
      g (x 0) * (v 0 0 * v 1 1 - v 1 0 * v 0 1) := by
  rw [mpullback_mk_funVolumeForm]
  exact congrArg (g (x 0) * ·)
    ((Orientation.volumeFormL_apply _ v).trans (planeOrientation_volumeForm_apply v))

/-- Read on `ℝ²` along `π`, `g(x₀) dx₁` evaluates on `v` as `g(x₀) v₁`. -/
theorem mpullback_mk_funDxOne_apply (x : ℝ^2) (v : Fin 1 → ℝ^2) :
    (SmoothForm.mpullback mk contMDiff_mk (funDxOne g hg hp)).val x v = g (x 0) * v 0 1 :=
  congrArg (fun φ : SmoothForm 𝓘(ℝ, ℝ^2) (ℝ^2) ℝ 1 ↦ φ.val x v) (mpullback_mk_funDxOne hg hp)

/-! ### Linearity in the coefficient -/

/-- `g(x₀) dx₀ ∧ dx₁` is linear in `g`: if `g = c h`, it is `c` times `h(x₀) dx₀ ∧ dx₁`. -/
theorem funVolumeForm_eq_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hph : ∀ t, h (t + 1) = h t)
    (c : ℝ) (hgh : ∀ t, g t = c * h t) :
    funVolumeForm g hg hp = c • funVolumeForm h hh hph := by
  refine mpullback_mk_injective ?_
  rw [map_smul, mpullback_mk_funVolumeForm, mpullback_mk_funVolumeForm]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [Submodule.coe_smul, Pi.smul_apply, coe_planeFunVolumeForm, coe_planeFunVolumeForm]
  exact (congrArg (· • planeOrientation.volumeFormL) (hgh (x 0))).trans (mul_smul _ _ _)

/-- `g(x₀) dx₀ ∧ dx₁` is additive in `g`. -/
theorem funVolumeForm_eq_add {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁)
    (hp₁ : ∀ t, g₁ (t + 1) = g₁ t) (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t)
    (hg₁₂ : ∀ t, g t = g₁ t + g₂ t) :
    funVolumeForm g hg hp = funVolumeForm g₁ hg₁ hp₁ + funVolumeForm g₂ hg₂ hp₂ := by
  refine mpullback_mk_injective ?_
  rw [map_add, mpullback_mk_funVolumeForm, mpullback_mk_funVolumeForm, mpullback_mk_funVolumeForm]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [Submodule.coe_add, Pi.add_apply, coe_planeFunVolumeForm, coe_planeFunVolumeForm,
    coe_planeFunVolumeForm]
  exact (congrArg (· • planeOrientation.volumeFormL) (hg₁₂ (x 0))).trans (add_smul _ _ _)

/-- `g(x₀) dx₁` is linear in `g`: if `g = c h`, it is `c` times `h(x₀) dx₁`. -/
theorem funDxOne_eq_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hph : ∀ t, h (t + 1) = h t)
    (c : ℝ) (hgh : ∀ t, g t = c * h t) :
    funDxOne g hg hp = c • funDxOne h hh hph := by
  refine mpullback_mk_injective ?_
  rw [map_smul, mpullback_mk_funDxOne, mpullback_mk_funDxOne]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [Submodule.coe_smul, Pi.smul_apply, coe_planeFunDxOne, coe_planeFunDxOne]
  exact (congrArg (· • planeDxOne) (hgh (x 0))).trans (mul_smul _ _ _)

/-- `g(x₀) dx₁` is additive in `g`. -/
theorem funDxOne_eq_add {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (hp₁ : ∀ t, g₁ (t + 1) = g₁ t)
    (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t) (hg₁₂ : ∀ t, g t = g₁ t + g₂ t) :
    funDxOne g hg hp = funDxOne g₁ hg₁ hp₁ + funDxOne g₂ hg₂ hp₂ := by
  refine mpullback_mk_injective ?_
  rw [map_add, mpullback_mk_funDxOne, mpullback_mk_funDxOne, mpullback_mk_funDxOne]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [Submodule.coe_add, Pi.add_apply, coe_planeFunDxOne, coe_planeFunDxOne, coe_planeFunDxOne]
  exact (congrArg (· • planeDxOne) (hg₁₂ (x 0))).trans (add_smul _ _ _)

/-! ### Exterior derivative, codifferential and Hodge Laplacian -/

variable {g' : ℝ → ℝ} (hg' : ContDiff ℝ ∞ g') (hp' : ∀ t, g' (t + 1) = g' t)

/-- **The exterior derivative of `g(x₀) dx₁`** on the flat torus is `g'(x₀) dx₀ ∧ dx₁`. -/
theorem mextDerivₗ_funDxOne (hgg' : deriv g = g') :
    mextDerivₗ 𝓘(ℝ, ℝ^2) 1 (funDxOne g hg hp) = funVolumeForm g' hg' hp' := by
  subst hgg'
  refine mpullback_mk_injective ?_
  rw [← SmoothForm.mextDerivₗ_mpullback, mpullback_mk_funDxOne, mpullback_mk_funVolumeForm]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv, coe_planeFunDxOne, coe_planeFunVolumeForm]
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
  rw [SmoothForm.codifferential_model_apply, coe_planeFunVolumeForm, Submodule.coe_neg,
    Pi.neg_apply, coe_planeFunDxOne, codifferential_smul_volumeFormL (hg.differentiable (by simp))]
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

/-! ### The Fourier mode `cos(2πx₀)` -/

open Real

private theorem deriv_cos_two_pi_mul :
    deriv (fun t : ℝ ↦ cos (2 * π * t)) = fun t ↦ -(2 * π) * sin (2 * π * t) := by
  funext t
  have h := ((hasDerivAt_id t).const_mul (2 * π)).cos
  simp only [id, mul_one] at h
  rw [h.deriv]
  ring

private theorem deriv_neg_mul_sin_two_pi_mul :
    deriv (fun t : ℝ ↦ -(2 * π) * sin (2 * π * t)) = fun t ↦ -(4 * π ^ 2) * cos (2 * π * t) := by
  funext t
  have h := (((hasDerivAt_id t).const_mul (2 * π)).sin).const_mul (-(2 * π))
  simp only [id, mul_one] at h
  rw [h.deriv]
  ring

private theorem deriv_sin_two_pi_mul_div :
    deriv (fun t : ℝ ↦ sin (2 * π * t) / (2 * π)) = fun t ↦ cos (2 * π * t) := by
  funext t
  have h := (((hasDerivAt_id t).const_mul (2 * π)).sin).div_const (2 * π)
  simp only [id, mul_one] at h
  rw [h.deriv]
  field_simp

private theorem deriv_cos_two_pi_mul_div :
    deriv (fun t : ℝ ↦ cos (2 * π * t) / (4 * π ^ 2)) =
      fun t ↦ -(sin (2 * π * t) / (2 * π)) := by
  funext t
  have h := (((hasDerivAt_id t).const_mul (2 * π)).cos).div_const (4 * π ^ 2)
  simp only [id, mul_one] at h
  rw [h.deriv]
  field_simp
  ring

/-- `cos(2πx₀) dx₀ ∧ dx₁ = d((2π)⁻¹ sin(2πx₀) dx₁)` on the flat torus. -/
theorem mextDerivₗ_funDxOne_sin :
    mextDerivₗ 𝓘(ℝ, ℝ^2) 1
        (funDxOne (fun t ↦ sin (2 * π * t) / (2 * π)) (by fun_prop)
          (fun t ↦ by simp [mul_add])) =
      funVolumeForm (fun t ↦ cos (2 * π * t)) (by fun_prop) (fun t ↦ by simp [mul_add]) :=
  mextDerivₗ_funDxOne _ _ _ _ deriv_sin_two_pi_mul_div

/-- **The Hodge Laplacian of `cos(2πx₀) dx₀ ∧ dx₁`** on the flat torus is `4π²` times it. -/
theorem hodgeLaplacian_funVolumeForm_cos :
    SmoothForm.hodgeLaplacian (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
        (funVolumeForm (fun t ↦ cos (2 * π * t)) (by fun_prop) (fun t ↦ by simp [mul_add])) =
      (4 * π ^ 2) •
        funVolumeForm (fun t ↦ cos (2 * π * t)) (by fun_prop) (fun t ↦ by simp [mul_add]) := by
  rw [hodgeLaplacian_funVolumeForm _ _ (g' := fun t ↦ -(2 * π) * sin (2 * π * t)) (by fun_prop)
      (fun t ↦ by simp [mul_add]) (g'' := fun t ↦ -(4 * π ^ 2) * cos (2 * π * t)) (by fun_prop)
      (fun t ↦ by simp [mul_add]) deriv_cos_two_pi_mul deriv_neg_mul_sin_two_pi_mul,
    neg_eq_iff_eq_neg,
    funVolumeForm_eq_smul _ _ (by fun_prop) (fun t ↦ by simp [mul_add]) (-(4 * π ^ 2)) fun _ ↦ rfl]
  exact neg_smul (M := SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2) _ _

/-- `cos(2πx₀) dx₀ ∧ dx₁` is exact, so its harmonic projection vanishes. -/
theorem harmonicProjectionTop_funVolumeForm_cos :
    harmonicProjectionTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
      (funVolumeForm (fun t ↦ cos (2 * π * t)) (by fun_prop) (fun t ↦ by simp [mul_add])) = 0 :=
  (harmonicProjectionTop_eq_zero_iff _ _).2 ((exactForms_succ _ 1).ge ⟨_, mextDerivₗ_funDxOne_sin⟩)

/-- **The Green operator of `cos(2πx₀) dx₀ ∧ dx₁`** on the flat torus is `(4π²)⁻¹` times it. -/
theorem greenOperatorTop_funVolumeForm_cos :
    greenOperatorTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
        (funVolumeForm (fun t ↦ cos (2 * π * t)) (by fun_prop) (fun t ↦ by simp [mul_add])) =
      (4 * π ^ 2)⁻¹ •
        funVolumeForm (fun t ↦ cos (2 * π * t)) (by fun_prop) (fun t ↦ by simp [mul_add]) := by
  refine (greenOperatorTop_eq_iff _ _).2 ⟨?_, ?_⟩
  · rw [map_smul, harmonicProjectionTop_funVolumeForm_cos, smul_zero]
  · rw [map_smul, hodgeLaplacian_funVolumeForm_cos, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul, harmonicProjectionTop_funVolumeForm_cos,
      Submodule.coe_zero, sub_zero]

/-- **The primitive selector of `cos(2πx₀) dx₀ ∧ dx₁`** on the flat torus is the coexact primitive
`(2π)⁻¹ sin(2πx₀) dx₁`: `S η = d*(G η) = d*((4π²)⁻¹ η)`. -/
theorem primitiveSelectorTop_funVolumeForm_cos :
    primitiveSelectorTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
        (funVolumeForm (fun t ↦ cos (2 * π * t)) (by fun_prop) (fun t ↦ by simp [mul_add])) =
      funDxOne (fun t ↦ sin (2 * π * t) / (2 * π)) (by fun_prop) (fun t ↦ by simp [mul_add]) := by
  rw [primitiveSelectorTop_apply, greenOperatorTop_funVolumeForm_cos, map_smul,
    codifferential_funVolumeForm _ _ (g' := fun t ↦ -(2 * π) * sin (2 * π * t)) (by fun_prop)
      (fun t ↦ by simp [mul_add]) deriv_cos_two_pi_mul,
    funDxOne_eq_smul _ _ (h := fun t ↦ sin (2 * π * t) / (2 * π)) (by fun_prop)
      (fun t ↦ by simp [mul_add]) (-(4 * π ^ 2)) fun t ↦ by field_simp; ring,
    smul_neg, smul_smul, ← neg_smul, show -((4 * π ^ 2)⁻¹ * -(4 * π ^ 2)) = 1 by field_simp]
  exact one_smul ℝ _

/-- **The harmonic part of `(1 + s cos(2πx₀)) dx₀ ∧ dx₁`** on the flat torus is `dx₀ ∧ dx₁`, for
every `s`. -/
theorem harmonicProjectionTop_funVolumeForm_one_add_mul_cos (s : ℝ) :
    (harmonicProjectionTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
        (funVolumeForm (fun t ↦ 1 + s * cos (2 * π * t)) (by fun_prop)
          (fun t ↦ by simp [mul_add])) :
        SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2) =
      funVolumeForm (fun _ ↦ 1) contDiff_const (fun _ ↦ rfl) := by
  rw [funVolumeForm_eq_add _ _ contDiff_const (fun _ ↦ rfl)
      (g₂ := fun t ↦ s * cos (2 * π * t)) (by fun_prop) (fun t ↦ by simp [mul_add]) fun _ ↦ rfl,
    funVolumeForm_eq_smul (g := fun t ↦ s * cos (2 * π * t)) _ _ (by fun_prop)
      (fun t ↦ by simp [mul_add]) s fun _ ↦ rfl,
    map_add, map_smul, harmonicProjectionTop_funVolumeForm_cos, smul_zero, add_zero,
    harmonicProjectionTop_funVolumeForm_const]

end FlatTorus

end TauCeti
