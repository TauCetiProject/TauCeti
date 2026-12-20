/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.HodgeLaplacian
public import TauCeti.Analysis.InnerProductSpace.Euclidean.VolumeForm
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.DifferentialForm
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Orientation
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.HodgeStar

/-!
# Forms depending on one coordinate on the flat torus

On the flat torus `Tⁿ = ℝⁿ / ℤⁿ` (`TauCeti.FlatTorus n`), with its flat metric and the standard
orientation (`TauCeti.FlatTorus.orientation`), with coordinates `x₀, …, xₙ₋₁` read through the
projection `π : ℝⁿ → Tⁿ`, this file computes the exterior derivative, codifferential and Hodge
Laplacian of some forms which only depend on one coordinate. For a smooth `1`-periodic function
`g : ℝ → ℝ` and a coordinate `i` let

* `g(xᵢ)` be the function `TauCeti.FlatTorus.funCoord i g`, as a `0`-form, and
* `g(xᵢ) dxᵢ` the one-form `TauCeti.FlatTorus.funDx i g`,

and on the two-torus `T²` let

* `g(x₀) dx₀ ∧ dx₁` be the two-form `TauCeti.FlatTorus.funVolumeForm g`, and
* `g(x₀) dx₁` the one-form `TauCeti.FlatTorus.funDxOne g`,

the descents of the corresponding translation-invariant forms of `ℝⁿ`
(`TauCeti.FlatTorus.mpullback_mk_funCoord_apply`, `TauCeti.FlatTorus.mpullback_mk_funDx_apply`,
`TauCeti.FlatTorus.mpullback_mk_funVolumeForm_apply`,
`TauCeti.FlatTorus.mpullback_mk_funDxOne_apply`). All of them are linear in `g`. Their exterior
derivatives and codifferentials are

`d(g(xᵢ)) = g'(xᵢ) dxᵢ`, `d(g(xᵢ) dxᵢ) = 0`, `d*(g(xᵢ) dxᵢ) = -g'(xᵢ)`,

`d(g(x₀) dx₁) = g'(x₀) dx₀ ∧ dx₁`, `d*(g(x₀) dx₀ ∧ dx₁) = -g'(x₀) dx₁`

(`TauCeti.FlatTorus.mextDerivₗ_funCoord`, `TauCeti.FlatTorus.mextDerivₗ_funDx`,
`TauCeti.FlatTorus.codifferential_funDx`, `TauCeti.FlatTorus.mextDerivₗ_funDxOne`,
`TauCeti.FlatTorus.codifferential_funVolumeForm`), so the Hodge Laplacian takes `g(xᵢ)`,
`g(xᵢ) dxᵢ` and `g(x₀) dx₀ ∧ dx₁` to the same forms with coefficient `-g''`
(`TauCeti.FlatTorus.hodgeLaplacian_funCoord`, `TauCeti.FlatTorus.hodgeLaplacian_funDx`,
`TauCeti.FlatTorus.hodgeLaplacian_funVolumeForm`). On the flat circle `ℝ / ℤ` the formula for the
codifferential reads `d*(g dx) = -g'`, so `g dx` is coclosed exactly when `g` is constant
(`TauCeti.FlatTorus.codifferential_funDx_eq_zero_iff`). These are computed on `ℝⁿ`, where the
codifferential is `-∑ⱼ ι_{eⱼ} ∂ⱼ`, and transported to `Tⁿ` along `π`, which is an
orientation-preserving local isometry.

## Main definitions

* `TauCeti.FlatTorus.funCoord i g hg hp`: the function `g(xᵢ)` on `Tⁿ`, as a `0`-form.
* `TauCeti.FlatTorus.funDx i g hg hp`: the one-form `g(xᵢ) dxᵢ` on `Tⁿ`.
* `TauCeti.FlatTorus.funVolumeForm g hg hp`: the two-form `g(x₀) dx₀ ∧ dx₁` on `T²`.
* `TauCeti.FlatTorus.funDxOne g hg hp`: the one-form `g(x₀) dx₁` on `T²`.

## Main results

* `TauCeti.FlatTorus.mextDerivₗ_funCoord`: `d(g(xᵢ)) = g'(xᵢ) dxᵢ`.
* `TauCeti.FlatTorus.codifferential_funDx`: `d*(g(xᵢ) dxᵢ) = -g'(xᵢ)`.
* `TauCeti.FlatTorus.hodgeLaplacian_funCoord`, `TauCeti.FlatTorus.hodgeLaplacian_funDx`:
  `Δ(g(xᵢ)) = -g''(xᵢ)` and `Δ(g(xᵢ) dxᵢ) = -g''(xᵢ) dxᵢ`.
* `TauCeti.FlatTorus.mextDerivₗ_funDxOne`: `d(g(x₀) dx₁) = g'(x₀) dx₀ ∧ dx₁`.
* `TauCeti.FlatTorus.codifferential_funVolumeForm`: `d*(g(x₀) dx₀ ∧ dx₁) = -g'(x₀) dx₁`.
* `TauCeti.FlatTorus.hodgeLaplacian_funVolumeForm`: `Δ(g(x₀) dx₀ ∧ dx₁) = -g''(x₀) dx₀ ∧ dx₁`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2 (the codifferential and the Hodge Laplacian).
-/

public section

noncomputable section

open Module TauCeti.Manifold.Orientation
open scoped Manifold ContDiff

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

namespace FlatTorus

/-! ### Forms depending on one coordinate -/

variable {n k : ℕ} {g : ℝ → ℝ}

/-- The derivative of `x ↦ g(xᵢ)` on `ℝⁿ` is `g'(xᵢ) dxᵢ`. -/
private theorem hasFDerivAt_comp_proj (hg : Differentiable ℝ g) (i : Fin n) (x : ℝ^n) :
    HasFDerivAt (fun y : ℝ^n ↦ g (y i))
      (deriv g (x i) • (EuclideanSpace.proj i : (ℝ^n) →L[ℝ] ℝ)) x :=
  (hg (x i)).hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj i : (ℝ^n) →L[ℝ] ℝ).hasFDerivAt

/-- The function `x ↦ g(xᵢ)` on `ℝⁿ` is smooth when `g` is. -/
private theorem contDiff_comp_proj (hg : ContDiff ℝ ∞ g) (i : Fin n) :
    ContDiff ℝ ∞ (fun y : ℝ^n ↦ g (y i)) :=
  hg.comp (EuclideanSpace.proj i : (ℝ^n) →L[ℝ] ℝ).contDiff

/-- The smooth `k`-form `g(xᵢ) α` on `ℝⁿ`, for a constant `k`-form `α`: the constant form `α`
multiplied by the smooth function `x ↦ g(xᵢ)`. -/
private def euclideanFunSmul (i : Fin n) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) : SmoothForm 𝓘(ℝ, ℝ^n) (ℝ^n) ℝ k :=
  SmoothForm.funSMulₗ ⟨fun y ↦ g (y i), (contDiff_comp_proj hg i).contMDiff⟩
    (SmoothForm.const α)

/-- The value of `g(xᵢ) α` at `y`, read off `SmoothForm.coe_funSMulₗ` and
`SmoothForm.const_apply`. -/
private theorem coe_euclideanFunSmul (i : Fin n) (hg : ContDiff ℝ ∞ g)
    (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) :
    ((euclideanFunSmul i g hg α).val : (ℝ^n) → (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) = fun y ↦ g (y i) • α :=
  (SmoothForm.coe_funSMulₗ _ (SmoothForm.const α)).trans <| funext fun y ↦
    congrArg (g (y i) • ·) <| ContinuousAlternatingMap.ext fun v ↦
      -- The tangent spaces of `ℝⁿ` are `ℝⁿ`, and `fromTangentSpace` is the identity.
      (SmoothForm.const_apply α y v).trans (congrArg α rfl)

private theorem euclideanFunSmul_apply (i : Fin n) (hg : ContDiff ℝ ∞ g)
    (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) (y : ℝ^n) (v : Fin k → ℝ^n) :
    (euclideanFunSmul i g hg α).val y v = g (y i) * α v :=
  congrFun (congrArg DFunLike.coe (congrFun (coe_euclideanFunSmul i hg α) y)) v

/-- A `1`-periodic function of `xᵢ` is invariant under the translations by `ℤⁿ`. -/
private theorem apply_vadd_apply (hp : ∀ t, g (t + 1) = g t) (i : Fin n) (l : lattice n)
    (x : ℝ^n) : g ((l +ᵥ x) i) = g (x i) := by
  obtain ⟨k, hk⟩ := mem_lattice_iff.1 l.property i
  rw [Submodule.vadd_def, vadd_eq_add, PiLp.add_apply, hk, add_comm, ← mul_one (k : ℝ)]
  exact Function.Periodic.int_mul (c := 1) hp k (x i)

/-- The form `g(xᵢ) α` of `ℝⁿ` is invariant under the translations by `ℤⁿ`. -/
private theorem mpullback_vadd_euclideanFunSmul (i : Fin n) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t, g (t + 1) = g t) (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) (l : lattice n) :
    SmoothForm.mpullback (l +ᵥ ·) (contMDiff_const_vadd l) (euclideanFunSmul i g hg α) =
      euclideanFunSmul i g hg α :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [SmoothForm.mpullback_apply, mfderiv_vadd]
    exact (euclideanFunSmul_apply i hg α _ _).trans <|
      (congrArg (· * α v) (apply_vadd_apply hp i l x)).trans
        (euclideanFunSmul_apply i hg α x v).symm

/-- The form `g(xᵢ) α` on the flat torus, the descent of the translation-invariant form
`g(xᵢ) α` of `ℝⁿ`. -/
private def funSmul (i : Fin n) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t)
    (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) ℝ k :=
  SmoothForm.addDescend (euclideanFunSmul i g hg α) (mpullback_vadd_euclideanFunSmul i hg hp α)

private theorem mpullback_mk_funSmul (i : Fin n) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t, g (t + 1) = g t) (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) :
    SmoothForm.mpullback mk contMDiff_mk (funSmul i g hg hp α) = euclideanFunSmul i g hg α :=
  mpullback_mk_addDescend _

/-- `g(xᵢ) α` is linear in `g`: two such forms agree when their coefficients are related
linearly. -/
private theorem funSmul_eq_smul_add_smul (i : Fin n) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t, g (t + 1) = g t) {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁)
    (hp₁ : ∀ t, g₁ (t + 1) = g₁ t) (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t)
    (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) (a b : ℝ) (hg₁₂ : ∀ t, g t = a * g₁ t + b * g₂ t) :
    funSmul i g hg hp α = a • funSmul i g₁ hg₁ hp₁ α + b • funSmul i g₂ hg₂ hp₂ α := by
  refine mpullback_mk_injective (Subtype.ext (funext fun x ↦ ?_))
  simp only [map_add, map_smul, mpullback_mk_funSmul, Submodule.coe_add, Submodule.coe_smul,
    Pi.add_apply, coe_euclideanFunSmul]
  -- The forms of `ℝⁿ` take values in the alternating maps on its tangent spaces, which are `ℝⁿ`.
  change g (x i) • α = a • g₁ (x i) • α + b • g₂ (x i) • α
  rw [hg₁₂, add_smul, mul_smul, mul_smul]

/-- The constant `0`-form `1` of `ℝⁿ`. -/
private def euclideanOne : (ℝ^n) [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ^n) (Fin 0) 1

private theorem euclideanOne_apply (v : Fin 0 → ℝ^n) :
    (euclideanOne : (ℝ^n) [⋀^Fin 0]→L[ℝ] ℝ) v = 1 :=
  (rfl)

/-- The coordinate one-form `dxᵢ` of `ℝⁿ`. -/
private def euclideanDx (i : Fin n) : (ℝ^n) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ^n) ℝ 0 (EuclideanSpace.proj i)

private theorem euclideanDx_apply (i : Fin n) (v : Fin 1 → ℝ^n) : euclideanDx i v = v 0 i :=
  (rfl)

/-- `d(g(xᵢ)) = g'(xᵢ) dxᵢ` on `ℝⁿ`. -/
private theorem extDeriv_smul_euclideanOne (hg : Differentiable ℝ g) (i : Fin n) (x : ℝ^n) :
    extDeriv (fun y : ℝ^n ↦ g (y i) • euclideanOne) x = deriv g (x i) • euclideanDx i := by
  have hd := (hasFDerivAt_comp_proj hg i x).smul_const (euclideanOne (n := n))
  ext v
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hd.fderiv]
  simp [euclideanOne_apply, euclideanDx_apply]

/-- `d(g(xᵢ) dxᵢ) = g'(xᵢ) dxᵢ ∧ dxᵢ = 0` on `ℝⁿ`. -/
private theorem extDeriv_smul_euclideanDx (hg : Differentiable ℝ g) (i : Fin n) (x : ℝ^n) :
    extDeriv (fun y : ℝ^n ↦ g (y i) • euclideanDx i) x = 0 := by
  have hd := (hasFDerivAt_comp_proj hg i x).smul_const (euclideanDx i)
  ext v
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hd.fderiv,
    Fin.sum_univ_two]
  simp [Fin.removeNth, Fin.tail, euclideanDx_apply]
  ring

/-- `d*(g(xᵢ) dxᵢ) = -g'(xᵢ)` on `ℝⁿ`, for either orientation: the codifferential is
`-∑ⱼ ι_{eⱼ} ∂ⱼ`, and `∂ⱼ(g(xᵢ) dxᵢ)` is `g'(xᵢ) dxᵢ` for `j = i` and zero otherwise, with
`ι_{eᵢ} dxᵢ = 1`. -/
private theorem codifferential_smul_euclideanDx {l : ℕ} [Fact (finrank ℝ (ℝ^n) = n)]
    (o : Orientation ℝ (ℝ^n) (Fin n)) (hl : 0 + 1 + l = finrank ℝ (ℝ^n))
    (hg : Differentiable ℝ g) (i : Fin n) (x : ℝ^n) :
    o.codifferential hl (fun y ↦ g (y i) • euclideanDx i) x =
      -deriv g (x i) • euclideanOne := by
  have hd := (hasFDerivAt_comp_proj hg i x).smul_const (euclideanDx i)
  rw [o.codifferential_eq_neg_sum_curryLeft (EuclideanSpace.basisFun (Fin n) ℝ), hd.fderiv]
  ext v
  simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    PiLp.proj_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul,
    zero_smul, neg_apply, sum_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    neg_inj, euclideanOne_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp), ite_eq_left rfl,
    smul_apply, euclideanDx_apply]
  simp

/-- The derivative of a smooth function is smooth. -/
private theorem contDiff_deriv (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  (contDiff_infty_iff_deriv.1 hg).2

/-- The derivative of a `1`-periodic function is `1`-periodic. -/
private theorem deriv_add_one (hp : ∀ t, g (t + 1) = g t) (t : ℝ) :
    deriv g (t + 1) = deriv g t := by
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · t) (funext hp)

/-- If the form `g(xᵢ) α` of the torus vanishes, then `g(yᵢ) α(v) = 0` for all `y` and `v`. -/
private theorem apply_mul_eq_zero_of_funSmul_eq_zero (i : Fin n) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t, g (t + 1) = g t) {α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ} (h : funSmul i g hg hp α = 0)
    (y : ℝ^n) (v : Fin k → ℝ^n) : g (y i) * α v = 0 := by
  have h₁ := euclideanFunSmul_apply i hg α y v
  rw [← mpullback_mk_funSmul i hg hp, h, map_zero] at h₁
  exact h₁.symm.trans (SmoothBundleForm.val_zero_apply (V := Bundle.Trivial (ℝ^n) ℝ) y v)

/-! ### Functions and one-forms of one coordinate on the flat torus -/

section OneCoordinate

/-- The function `g(xᵢ)` on the flat torus `ℝⁿ / ℤⁿ`, as a `0`-form, for a smooth `1`-periodic
function `g`: the descent of the function `x ↦ g(xᵢ)` of `ℝⁿ`
(`TauCeti.FlatTorus.mpullback_mk_funCoord_apply`). -/
def funCoord (i : Fin n) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t) :
    SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) ℝ 0 :=
  funSmul i g hg hp euclideanOne

/-- The one-form `g(xᵢ) dxᵢ` on the flat torus `ℝⁿ / ℤⁿ`, for a smooth `1`-periodic function `g`:
the descent of the translation-invariant one-form `g(xᵢ) dxᵢ` of `ℝⁿ`
(`TauCeti.FlatTorus.mpullback_mk_funDx_apply`). -/
def funDx (i : Fin n) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t) :
    SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) ℝ 1 :=
  funSmul i g hg hp (euclideanDx i)

variable (i : Fin n) (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t)

/-- Read on `ℝⁿ` along `π`, the function `g(xᵢ)` takes the value `g(xᵢ)` at `x`. -/
@[simp]
theorem mpullback_mk_funCoord_apply (x : ℝ^n) (v : Fin 0 → ℝ^n) :
    mpullback 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) mk (funCoord i g hg hp).val x v = g (x i) := by
  rw [← SmoothForm.coe_mpullback _ contMDiff_mk, funCoord, mpullback_mk_funSmul,
    euclideanFunSmul_apply, euclideanOne_apply, mul_one]

/-- Read on `ℝⁿ` along `π`, `g(xᵢ) dxᵢ` evaluates on `v` as `g(xᵢ) vᵢ`. -/
@[simp]
theorem mpullback_mk_funDx_apply (x : ℝ^n) (v : Fin 1 → ℝ^n) :
    mpullback 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) mk (funDx i g hg hp).val x v = g (x i) * v 0 i := by
  rw [← SmoothForm.coe_mpullback _ contMDiff_mk, funDx, mpullback_mk_funSmul,
    euclideanFunSmul_apply, euclideanDx_apply]

/-- `g(xᵢ)` is linear in `g`: if `g = c h`, it is `c` times `h(xᵢ)`. -/
theorem funCoord_eq_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hph : ∀ t, h (t + 1) = h t)
    (c : ℝ) (hgh : ∀ t, g t = c * h t) :
    funCoord i g hg hp = c • funCoord i h hh hph := by
  rw [funCoord, funSmul_eq_smul_add_smul i hg hp hh hph hh hph _ c 0 (by simpa using hgh),
    zero_smul, add_zero, funCoord]

/-- `g(xᵢ)` is additive in `g`. -/
theorem funCoord_eq_add {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (hp₁ : ∀ t, g₁ (t + 1) = g₁ t)
    (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t) (hg₁₂ : ∀ t, g t = g₁ t + g₂ t) :
    funCoord i g hg hp = funCoord i g₁ hg₁ hp₁ + funCoord i g₂ hg₂ hp₂ := by
  rw [funCoord, funSmul_eq_smul_add_smul i hg hp hg₁ hp₁ hg₂ hp₂ _ 1 1 (by simpa using hg₁₂),
    one_smul, one_smul, funCoord, funCoord]

/-- `g(xᵢ) dxᵢ` is linear in `g`: if `g = c h`, it is `c` times `h(xᵢ) dxᵢ`. -/
theorem funDx_eq_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hph : ∀ t, h (t + 1) = h t)
    (c : ℝ) (hgh : ∀ t, g t = c * h t) :
    funDx i g hg hp = c • funDx i h hh hph := by
  rw [funDx, funSmul_eq_smul_add_smul i hg hp hh hph hh hph _ c 0 (by simpa using hgh),
    zero_smul, add_zero, funDx]

/-- `g(xᵢ) dxᵢ` is additive in `g`. -/
theorem funDx_eq_add {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (hp₁ : ∀ t, g₁ (t + 1) = g₁ t)
    (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t) (hg₁₂ : ∀ t, g t = g₁ t + g₂ t) :
    funDx i g hg hp = funDx i g₁ hg₁ hp₁ + funDx i g₂ hg₂ hp₂ := by
  rw [funDx, funSmul_eq_smul_add_smul i hg hp hg₁ hp₁ hg₂ hp₂ _ 1 1 (by simpa using hg₁₂),
    one_smul, one_smul, funDx, funDx]

/-- The function `g(xᵢ)` vanishes exactly when `g` does. -/
theorem funCoord_eq_zero_iff : funCoord i g hg hp = 0 ↔ ∀ t, g t = 0 := by
  refine ⟨fun h t ↦ ?_, fun h ↦ ?_⟩
  · -- Read `g(xᵢ)` on `ℝⁿ` at the point `t eᵢ`.
    rw [funCoord] at h
    simpa [euclideanOne_apply] using
      apply_mul_eq_zero_of_funSmul_eq_zero i hg hp h (EuclideanSpace.single i t) Fin.elim0
  · rw [funCoord_eq_smul i hg hp hg hp 0 fun t ↦ by rw [h, zero_mul], zero_smul]

/-- `g(xᵢ) dxᵢ` vanishes exactly when `g` does. -/
theorem funDx_eq_zero_iff : funDx i g hg hp = 0 ↔ ∀ t, g t = 0 := by
  refine ⟨fun h t ↦ ?_, fun h ↦ ?_⟩
  · -- Evaluate `g(xᵢ) dxᵢ` on `ℝⁿ` at the point `t eᵢ` on the vector `eᵢ`.
    rw [funDx] at h
    simpa [euclideanDx_apply] using apply_mul_eq_zero_of_funSmul_eq_zero i hg hp h
      (EuclideanSpace.single i t) ![EuclideanSpace.single i 1]
  · rw [funDx_eq_smul i hg hp hg hp 0 fun t ↦ by rw [h, zero_mul], zero_smul]

variable {g' : ℝ → ℝ} (hg' : ContDiff ℝ ∞ g') (hp' : ∀ t, g' (t + 1) = g' t)

/-- **The exterior derivative of `g(xᵢ)`** on the flat torus is `g'(xᵢ) dxᵢ`. -/
theorem mextDerivₗ_funCoord (hgg' : deriv g = g') :
    mextDerivₗ 𝓘(ℝ, ℝ^n) 0 (funCoord i g hg hp) = funDx i g' hg' hp' := by
  subst hgg'
  refine mpullback_mk_injective ?_
  rw [← SmoothForm.mextDerivₗ_mpullback, funCoord, funDx, mpullback_mk_funSmul,
    mpullback_mk_funSmul]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv, coe_euclideanFunSmul, coe_euclideanFunSmul]
  exact extDeriv_smul_euclideanOne (hg.differentiable (by simp)) i x

/-- **The one-forms `g(xᵢ) dxᵢ` on the flat torus are closed.** -/
@[simp]
theorem mextDerivₗ_funDx : mextDerivₗ 𝓘(ℝ, ℝ^n) 1 (funDx i g hg hp) = 0 := by
  refine mpullback_mk_injective ?_
  rw [← SmoothForm.mextDerivₗ_mpullback, funDx, mpullback_mk_funSmul, map_zero]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv, coe_euclideanFunSmul,
    extDeriv_smul_euclideanDx (hg.differentiable (by simp)) i x]
  -- The zero rough form is the coercion of the zero smooth form.
  rfl

/-- **The codifferential of `g(xᵢ) dxᵢ`** on the flat torus is `-g'(xᵢ)`. On the flat circle
`ℝ / ℤ` this is `d*(g dx) = -g'`. -/
theorem codifferential_funDx {l : ℕ} (hl : 0 + 1 + l = n) (hgg' : deriv g = g') :
    SmoothForm.codifferential (orientation n) hl (funDx i g hg hp) = -funCoord i g' hg' hp' := by
  subst hgg'
  have : Fact (finrank ℝ (ℝ^n) = n) := ⟨finrank_euclideanSpace_fin⟩
  refine mpullback_mk_injective ?_
  rw [← isLocalRiemannianIsometry_mk.codifferential_mpullback isOrientationPreservingAt_mk,
    map_neg, funDx, funCoord, mpullback_mk_funSmul, mpullback_mk_funSmul, euclideanSpace_eq_model]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [SmoothForm.codifferential_model_apply (V := ℝ^n) (n := n), coe_euclideanFunSmul,
    Submodule.coe_neg, Pi.neg_apply, coe_euclideanFunSmul,
    codifferential_smul_euclideanDx _ _ (hg.differentiable (by simp))]
  exact neg_smul _ _

/-- **`g(xᵢ) dxᵢ` is coclosed exactly when `g` is constant**, that is when `g' = 0`. -/
theorem codifferential_funDx_eq_zero_iff {l : ℕ} (hl : 0 + 1 + l = n) :
    SmoothForm.codifferential (orientation n) hl (funDx i g hg hp) = 0 ↔ ∀ t, deriv g t = 0 := by
  rw [codifferential_funDx i hg hp (contDiff_deriv hg) (deriv_add_one hp) hl rfl, neg_eq_zero,
    funCoord_eq_zero_iff]

/-- **The Hodge Laplacian of `g(xᵢ)`** on the flat torus, `Δ = d*d` on functions, is
`-g''(xᵢ)`. -/
theorem hodgeLaplacian_funCoord {l : ℕ} (hl : 0 + (l + 1) = n) {g'' : ℝ → ℝ}
    (hg'' : ContDiff ℝ ∞ g'') (hp'' : ∀ t, g'' (t + 1) = g'' t) (hgg' : deriv g = g')
    (hg'g'' : deriv g' = g'') :
    SmoothForm.hodgeLaplacian (orientation n) hl (funCoord i g hg hp) =
      -funCoord i g'' hg'' hp'' := by
  subst hgg'
  rw [SmoothForm.hodgeLaplacian_zero_add_one _ hl (by omega),
    mextDerivₗ_funCoord i hg hp (contDiff_deriv hg) (deriv_add_one hp) rfl,
    codifferential_funDx i _ _ hg'' hp'' _ hg'g'']

/-- **The Hodge Laplacian of `g(xᵢ) dxᵢ`** on the flat torus is `-g''(xᵢ) dxᵢ`. -/
theorem hodgeLaplacian_funDx {l : ℕ} (hl : 1 + l = n) {g'' : ℝ → ℝ} (hg'' : ContDiff ℝ ∞ g'')
    (hp'' : ∀ t, g'' (t + 1) = g'' t) (hgg' : deriv g = g') (hg'g'' : deriv g' = g'') :
    SmoothForm.hodgeLaplacian (orientation n) hl (funDx i g hg hp) = -funDx i g'' hg'' hp'' := by
  subst hgg'
  have hd := codifferential_funDx i hg hp (contDiff_deriv hg) (deriv_add_one hp) (by omega) rfl
  have hdd := mextDerivₗ_funCoord i (contDiff_deriv hg) (deriv_add_one hp) hg'' hp'' hg'g''
  -- `Δ = d*d + dd*`, without the first term in the top degree, and `d(g(xᵢ) dxᵢ) = 0`.
  rcases l with _ | l
  · rw [SmoothForm.hodgeLaplacian_add_one_zero, hd, map_neg, hdd]
  · rw [SmoothForm.hodgeLaplacian_add_one_add_one _ hl (by omega), mextDerivₗ_funDx, map_zero,
      zero_add, hd, map_neg, hdd]

end OneCoordinate

/-! ### Forms on the plane -/

/-- The plane `ℝ²` has dimension two. -/
private theorem fact_finrank_two : Fact (finrank ℝ (ℝ^2) = 2) :=
  ⟨by simp⟩

attribute [local instance] fact_finrank_two

/-- The standard orientation of `ℝ²`, in which the standard basis is positive. -/
private abbrev planeOrientation : Orientation ℝ (ℝ^2) (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- `d(g(x₀) dx₁) = g'(x₀) dx₀ ∧ dx₁` on `ℝ²`. -/
private theorem extDeriv_smul_euclideanDx_one (hg : Differentiable ℝ g) (x : ℝ^2) :
    extDeriv (fun y : ℝ^2 ↦ g (y 0) • euclideanDx 1) x =
      deriv g (x 0) • planeOrientation.volumeFormL := by
  have hd := (hasFDerivAt_comp_proj hg 0 x).smul_const (euclideanDx (1 : Fin 2))
  ext v
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hd.fderiv, smul_apply,
    Orientation.volumeFormL_apply, EuclideanSpace.volumeForm_basisFun_orientation_two,
    Fin.sum_univ_two]
  simp [Fin.removeNth, Fin.tail, euclideanDx_apply]
  ring

/-- `d*(g(x₀) dx₀ ∧ dx₁) = -g'(x₀) dx₁` on `ℝ²`: the codifferential is `-∑ᵢ ι_{eᵢ} ∂ᵢ`, and only
`∂₀` is nonzero, with `ι_{e₀}(dx₀ ∧ dx₁) = dx₁`. -/
private theorem codifferential_smul_volumeFormL (hg : Differentiable ℝ g) (x : ℝ^2) :
    planeOrientation.codifferential (by simp : 1 + 1 + 0 = finrank ℝ (ℝ^2))
      (fun y ↦ g (y 0) • planeOrientation.volumeFormL) x = -deriv g (x 0) • euclideanDx 1 := by
  have hd := (hasFDerivAt_comp_proj hg 0 x).smul_const planeOrientation.volumeFormL
  rw [planeOrientation.codifferential_eq_neg_sum_curryLeft (EuclideanSpace.basisFun (Fin 2) ℝ),
    hd.fderiv]
  ext v
  simp [Fin.sum_univ_two, EuclideanSpace.volumeForm_basisFun_orientation_two, euclideanDx_apply]

variable (g)

/-- The two-form `g(x₀) dx₀ ∧ dx₁` on the flat torus `ℝ² / ℤ²`, for a smooth `1`-periodic function
`g`: the descent of the translation-invariant two-form `g(x₀) dx₀ ∧ dx₁` of `ℝ²`
(`TauCeti.FlatTorus.mpullback_mk_funVolumeForm_apply`). -/
def funVolumeForm (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t) :
    SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2 :=
  funSmul 0 g hg hp planeOrientation.volumeFormL

/-- The one-form `g(x₀) dx₁` on the flat torus `ℝ² / ℤ²`, for a smooth `1`-periodic function `g`:
the descent of the translation-invariant one-form `g(x₀) dx₁` of `ℝ²`
(`TauCeti.FlatTorus.mpullback_mk_funDxOne_apply`). -/
def funDxOne (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t) :
    SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 1 :=
  funSmul 0 g hg hp (euclideanDx 1)

variable {g} (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t)

private theorem mpullback_mk_funVolumeForm :
    SmoothForm.mpullback mk contMDiff_mk (funVolumeForm g hg hp) =
      euclideanFunSmul 0 g hg planeOrientation.volumeFormL :=
  mpullback_mk_funSmul 0 hg hp _

private theorem mpullback_mk_funDxOne :
    SmoothForm.mpullback mk contMDiff_mk (funDxOne g hg hp) =
      euclideanFunSmul 0 g hg (euclideanDx 1) :=
  mpullback_mk_funSmul 0 hg hp _

/-- Read on `ℝ²` along `π`, `g(x₀) dx₀ ∧ dx₁` evaluates on `(v, w)` as
`g(x₀) (v₀ w₁ - w₀ v₁)`. -/
@[simp]
theorem mpullback_mk_funVolumeForm_apply (x : ℝ^2) (v : Fin 2 → ℝ^2) :
    mpullback 𝓘(ℝ, ℝ^2) 𝓘(ℝ, ℝ^2) mk (funVolumeForm g hg hp).val x v =
      g (x 0) * (v 0 0 * v 1 1 - v 1 0 * v 0 1) := by
  rw [← SmoothForm.coe_mpullback _ contMDiff_mk, mpullback_mk_funVolumeForm, euclideanFunSmul_apply]
  exact congrArg (g (x 0) * ·) ((Orientation.volumeFormL_apply _ v).trans
    (EuclideanSpace.volumeForm_basisFun_orientation_two v))

/-- Read on `ℝ²` along `π`, `g(x₀) dx₁` evaluates on `v` as `g(x₀) v₁`. -/
@[simp]
theorem mpullback_mk_funDxOne_apply (x : ℝ^2) (v : Fin 1 → ℝ^2) :
    mpullback 𝓘(ℝ, ℝ^2) 𝓘(ℝ, ℝ^2) mk (funDxOne g hg hp).val x v = g (x 0) * v 0 1 := by
  rw [← SmoothForm.coe_mpullback _ contMDiff_mk, mpullback_mk_funDxOne, euclideanFunSmul_apply,
    euclideanDx_apply]

/-! ### Linearity in the coefficient -/

/-- `g(x₀) dx₀ ∧ dx₁` is linear in `g`: if `g = c h`, it is `c` times `h(x₀) dx₀ ∧ dx₁`. -/
theorem funVolumeForm_eq_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hph : ∀ t, h (t + 1) = h t)
    (c : ℝ) (hgh : ∀ t, g t = c * h t) :
    funVolumeForm g hg hp = c • funVolumeForm h hh hph := by
  rw [funVolumeForm, funSmul_eq_smul_add_smul 0 hg hp hh hph hh hph _ c 0 (by simpa using hgh),
    zero_smul, add_zero, funVolumeForm]

/-- `g(x₀) dx₀ ∧ dx₁` is additive in `g`. -/
theorem funVolumeForm_eq_add {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁)
    (hp₁ : ∀ t, g₁ (t + 1) = g₁ t) (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t)
    (hg₁₂ : ∀ t, g t = g₁ t + g₂ t) :
    funVolumeForm g hg hp = funVolumeForm g₁ hg₁ hp₁ + funVolumeForm g₂ hg₂ hp₂ := by
  rw [funVolumeForm, funSmul_eq_smul_add_smul 0 hg hp hg₁ hp₁ hg₂ hp₂ _ 1 1 (by simpa using hg₁₂),
    one_smul, one_smul, funVolumeForm, funVolumeForm]

/-- `g(x₀) dx₁` is linear in `g`: if `g = c h`, it is `c` times `h(x₀) dx₁`. -/
theorem funDxOne_eq_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hph : ∀ t, h (t + 1) = h t)
    (c : ℝ) (hgh : ∀ t, g t = c * h t) :
    funDxOne g hg hp = c • funDxOne h hh hph := by
  rw [funDxOne, funSmul_eq_smul_add_smul 0 hg hp hh hph hh hph _ c 0 (by simpa using hgh),
    zero_smul, add_zero, funDxOne]

/-- `g(x₀) dx₁` is additive in `g`. -/
theorem funDxOne_eq_add {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (hp₁ : ∀ t, g₁ (t + 1) = g₁ t)
    (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t) (hg₁₂ : ∀ t, g t = g₁ t + g₂ t) :
    funDxOne g hg hp = funDxOne g₁ hg₁ hp₁ + funDxOne g₂ hg₂ hp₂ := by
  rw [funDxOne, funSmul_eq_smul_add_smul 0 hg hp hg₁ hp₁ hg₂ hp₂ _ 1 1 (by simpa using hg₁₂),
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
  rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv, coe_euclideanFunSmul, coe_euclideanFunSmul]
  exact extDeriv_smul_euclideanDx_one (hg.differentiable (by simp)) x

/-- **The codifferential of `g(x₀) dx₀ ∧ dx₁`** on the flat torus is `-g'(x₀) dx₁`. -/
theorem codifferential_funVolumeForm (hgg' : deriv g = g') :
    SmoothForm.codifferential (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
      (funVolumeForm g hg hp) = -funDxOne g' hg' hp' := by
  subst hgg'
  refine mpullback_mk_injective ?_
  rw [← isLocalRiemannianIsometry_mk.codifferential_mpullback isOrientationPreservingAt_mk,
    map_neg, mpullback_mk_funVolumeForm, mpullback_mk_funDxOne, euclideanSpace_eq_model]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [SmoothForm.codifferential_model_apply, coe_euclideanFunSmul, Submodule.coe_neg,
    Pi.neg_apply, coe_euclideanFunSmul,
    codifferential_smul_volumeFormL (hg.differentiable (by simp))]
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

end FlatTorus

end TauCeti
