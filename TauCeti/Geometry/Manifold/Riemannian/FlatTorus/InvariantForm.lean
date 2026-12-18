/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.DifferentialForm
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Translation
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.HodgeStar
import TauCeti.Analysis.Calculus.DifferentialForm.HodgeLaplacian

/-!
# Translation-invariant forms on the flat torus

On the flat torus `ℝⁿ / ℤⁿ` (`TauCeti.FlatTorus n`) the tangent space at every point is `ℝⁿ`, read
in the charts of the torus. So a continuous alternating `k`-form `α` on `ℝⁿ` defines a `k`-form
on the torus with the value `α` at every point, the **constant form**
`TauCeti.FlatTorus.constForm α`: the descent of the constant form `SmoothForm.const α` of `ℝⁿ`,
which is invariant under the translations by `ℤⁿ` (`TauCeti.FlatTorus.mpullback_mk_constForm`,
`TauCeti.FlatTorus.constForm_apply`).

* **Invariance.** The translations `τ_v` of the torus (`TauCeti.FlatTorus.translate`) have
  derivative the identity, so they fix every constant form
  (`TauCeti.FlatTorus.mpullback_translate_constForm`). Conversely, a form `φ` fixed by every
  translation is constant, with value its value at the origin: since `τ_x` carries the origin to
  `π x`, the value of `φ` at `π x` is its value at the origin. So the constant forms are exactly
  the translation-invariant forms (`TauCeti.FlatTorus.mem_range_constForm_iff`), and they form a
  copy of the space of alternating `k`-forms on `ℝⁿ` (`TauCeti.FlatTorus.constForm_injective`).
* **Closed and coclosed.** The constant forms are closed
  (`TauCeti.FlatTorus.mextDerivₗ_constForm`) and coclosed
  (`TauCeti.FlatTorus.codifferential_constForm`). Along the projection `π : ℝⁿ → ℝⁿ / ℤⁿ`, which is
  an orientation-preserving local isometry, `d` and `d*` become the exterior derivative and the
  codifferential `-∑ᵢ ι_{eᵢ} ∂ᵢ` of `ℝⁿ`, which vanish on constant forms.

On the compact oriented flat torus the constant forms are therefore harmonic, and they are all the
harmonic forms (`TauCeti.Geometry.Manifold.DeRham.Harmonic.FlatTorus`).

## Main definitions

* `TauCeti.FlatTorus.constForm`: the constant forms on the flat torus, as a linear map from the
  alternating forms on `ℝⁿ`.

## Main results

* `TauCeti.FlatTorus.mpullback_mk_apply`, `TauCeti.FlatTorus.mpullback_translate_apply`: pulling a
  form back along the projection or a translation evaluates it at the image point.
* `TauCeti.FlatTorus.constForm_apply`: the value of `constForm α` at every point is `α`.
* `TauCeti.FlatTorus.mem_range_constForm_iff`: the constant forms are the translation-invariant
  forms.
* `TauCeti.FlatTorus.mextDerivₗ_constForm`, `TauCeti.FlatTorus.codifferential_constForm`: the
  constant forms are closed and coclosed.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6 (the Hodge theorem, with the flat torus as an
  example).
-/

public section

noncomputable section

open TauCeti.Manifold.Orientation
open scoped Manifold ContDiff

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

namespace FlatTorus

variable {n k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Pullbacks along the projection and the translations -/

/-- Since the projection `π : ℝⁿ → ℝⁿ / ℤⁿ` has derivative the identity, the pullback of a form
`φ` along `π` takes at `x` the value of `φ` at `π x`. -/
theorem mpullback_mk_apply (φ : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) F k) (x : ℝ^n)
    (w : Fin k → TangentSpace 𝓘(ℝ, ℝ^n) x) :
    (SmoothForm.mpullback mk contMDiff_mk φ).val x w = φ.val (mk x) w := by
  rw [SmoothForm.mpullback_apply]
  -- `π` has derivative the identity of `ℝⁿ`, the tangent spaces of both sides being `ℝⁿ`.
  exact congrArg (φ.val (mk x)) (funext fun i ↦ by rw [mfderiv_mk]; rfl)

/-- Since a translation `τ_v` of the flat torus has derivative the identity, the pullback of a
form `φ` along `τ_v` takes at `p` the value of `φ` at `τ_v p`. -/
theorem mpullback_translate_apply (v : ℝ^n) (φ : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) F k)
    (p : FlatTorus n) (w : Fin k → TangentSpace 𝓘(ℝ, ℝ^n) p) :
    (SmoothForm.mpullback (translate v) (contMDiff_translate v) φ).val p w =
      φ.val (translate v p) w := by
  rw [SmoothForm.mpullback_apply]
  -- `τ_v` has derivative the identity of `ℝⁿ`, the tangent spaces of the torus being `ℝⁿ`.
  exact congrArg (φ.val (translate v p)) (funext fun i ↦ by rw [mfderiv_translate]; rfl)

/-! ### Constant forms -/

/-- A constant form of `ℝⁿ` is invariant under the translations by `ℤⁿ`, which have derivative
the identity. -/
private theorem mpullback_vadd_const (α : (ℝ^n) [⋀^Fin k]→L[ℝ] F) (l : lattice n) :
    SmoothForm.mpullback (l +ᵥ ·) (contMDiff_const_vadd l) (SmoothForm.const α) =
      SmoothForm.const α :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ by
    rw [SmoothForm.mpullback_apply, mfderiv_vadd, SmoothForm.const_apply, SmoothForm.const_apply]
    -- Both sides evaluate `α` on `w`, the tangent spaces of `ℝⁿ` being `ℝⁿ`.
    rfl

/-- The descent of the constant form `SmoothForm.const α` of `ℝⁿ` to the flat torus. -/
private def constFormFun (α : (ℝ^n) [⋀^Fin k]→L[ℝ] F) :
    SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) F k :=
  SmoothForm.addDescend (SmoothForm.const α) (mpullback_vadd_const α)

private theorem mpullback_mk_constFormFun (α : (ℝ^n) [⋀^Fin k]→L[ℝ] F) :
    SmoothForm.mpullback mk contMDiff_mk (constFormFun α) = SmoothForm.const α :=
  mpullback_mk_addDescend _

/-- The **constant form** with value `α` on the flat torus `ℝⁿ / ℤⁿ`, whose tangent spaces are
`ℝⁿ`: the form taking the value `α` at every point (`TauCeti.FlatTorus.constForm_apply`), the
descent of the constant form `SmoothForm.const α` of `ℝⁿ`. -/
def constForm : ((ℝ^n) [⋀^Fin k]→L[ℝ] F) →ₗ[ℝ] SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) F k where
  toFun := constFormFun
  map_add' α β := mpullback_mk_injective <| by
    rw [map_add, mpullback_mk_constFormFun, mpullback_mk_constFormFun, mpullback_mk_constFormFun]
    exact Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ by
      simp [SmoothForm.const_apply]
  map_smul' c α := mpullback_mk_injective <| by
    rw [map_smul, mpullback_mk_constFormFun, mpullback_mk_constFormFun]
    exact Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ by
      simp [SmoothForm.const_apply]

/-- Read on `ℝⁿ` along the projection `π`, the constant form `constForm α` of the torus is the
constant form `α` of `ℝⁿ`. -/
@[simp]
theorem mpullback_mk_constForm (α : (ℝ^n) [⋀^Fin k]→L[ℝ] F) :
    SmoothForm.mpullback mk contMDiff_mk (constForm α) = SmoothForm.const α :=
  mpullback_mk_constFormFun α

/-- **The value of a constant form** at every point of the flat torus is `α`. -/
@[simp]
theorem constForm_apply (α : (ℝ^n) [⋀^Fin k]→L[ℝ] F) (p : FlatTorus n)
    (w : Fin k → TangentSpace 𝓘(ℝ, ℝ^n) p) : (constForm α).val p w = α w := by
  obtain ⟨x, rfl⟩ := mk_surjective p
  have h := mpullback_mk_apply (constForm α) x w
  rw [mpullback_mk_constForm] at h
  exact h.symm.trans (SmoothForm.const_apply α x w)

/-- A constant form determines its value. -/
theorem constForm_injective : Function.Injective (constForm (n := n) (k := k) (F := F)) := by
  intro α β h
  ext w
  have hα := constForm_apply α (mk 0) w
  have hβ := constForm_apply β (mk 0) w
  rw [h] at hα
  exact hα.symm.trans hβ

/-! ### Constant forms are the translation-invariant forms -/

/-- **The constant forms are invariant under the translations** of the flat torus. -/
@[simp]
theorem mpullback_translate_constForm (v : ℝ^n) (α : (ℝ^n) [⋀^Fin k]→L[ℝ] F) :
    SmoothForm.mpullback (translate v) (contMDiff_translate v) (constForm α) = constForm α := by
  refine Subtype.ext <| funext fun p ↦ ContinuousAlternatingMap.ext fun w ↦ ?_
  rw [mpullback_translate_apply]
  exact (constForm_apply α (translate v p) w).trans (constForm_apply α p w).symm

/-- **The constant forms are exactly the translation-invariant forms** on the flat torus: a form
is constant if and only if its pullback along every translation `τ_v` is the form itself. -/
theorem mem_range_constForm_iff {φ : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) F k} :
    φ ∈ LinearMap.range constForm ↔
      ∀ v, SmoothForm.mpullback (translate v) (contMDiff_translate v) φ = φ := by
  refine ⟨?_, fun h ↦ ⟨φ.val (mk 0), ?_⟩⟩
  · rintro ⟨α, rfl⟩ v
    exact mpullback_translate_constForm v α
  -- The translation `τ_x` carries the origin to `π x`, so `φ` has the same value at both.
  refine Subtype.ext <| funext fun p ↦ ContinuousAlternatingMap.ext fun w ↦ ?_
  obtain ⟨x, rfl⟩ := mk_surjective p
  have hx := mpullback_translate_apply x φ (mk 0) w
  rw [h x, translate_mk, add_zero] at hx
  exact (constForm_apply _ _ w).trans hx

/-! ### Constant forms are closed and coclosed -/

/-- **The constant forms on the flat torus are closed.** -/
@[simp]
theorem mextDerivₗ_constForm (α : (ℝ^n) [⋀^Fin k]→L[ℝ] F) :
    mextDerivₗ 𝓘(ℝ, ℝ^n) k (constForm α) = 0 := by
  refine mpullback_mk_injective ?_
  rw [← SmoothForm.mextDerivₗ_mpullback, mpullback_mk_constForm, map_zero]
  refine Subtype.ext ?_
  rw [mextDerivₗ_apply, (SmoothForm.isClosed_def _).1 (SmoothForm.isClosed_const α)]
  -- The zero rough form is the coercion of the zero smooth form.
  rfl

/-- **The constant forms on the flat torus are coclosed**, for its standard orientation and flat
metric. -/
@[simp]
theorem codifferential_constForm {l : ℕ} (hkl : k + 1 + l = n)
    (α : (ℝ^n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    SmoothForm.codifferential (orientation n) hkl (constForm α) = 0 := by
  have : Fact (Module.finrank ℝ (ℝ^n) = n) := ⟨finrank_euclideanSpace_fin⟩
  refine mpullback_mk_injective ?_
  rw [← isLocalRiemannianIsometry_mk.codifferential_mpullback isOrientationPreservingAt_mk,
    map_zero, mpullback_mk_constForm, euclideanSpace_eq_model]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [SmoothForm.codifferential_model_apply (V := ℝ^n) (n := n), SmoothForm.const_toRoughForm]
  -- The constant form of `ℝⁿ` is the constant function `α`, its tangent spaces being `ℝⁿ`.
  have hconst : (fun y : ℝ^n ↦ α.compContinuousLinearMap
      (NormedSpace.fromTangentSpace y).toContinuousLinearMap) = fun _ ↦ α :=
    funext fun y ↦ ContinuousAlternatingMap.ext fun w ↦ by
      -- `fromTangentSpace y` is the identity of `ℝⁿ`.
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rfl
  rw [hconst, Orientation.codifferential_eq_neg_sum_curryLeft _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  -- The constant function `α` has derivative zero, and the zero form vanishes at `x`.
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  simp only [fderiv_fun_const, zero_apply, ContinuousAlternatingMap.curryLeft_zero,
    Finset.sum_const_zero, neg_zero]
  exact (SmoothBundleForm.val_zero_apply (V := Bundle.Trivial (ℝ^n) ℝ) x w).symm

end FlatTorus

end TauCeti
