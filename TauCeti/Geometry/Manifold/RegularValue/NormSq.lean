/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Regular values of the squared norm

On a real inner product space every nonzero value of `x ↦ ‖x‖²` is regular
(`TauCeti.isRegularValue_norm_sq`): the derivative at `x` is `v ↦ 2 ⟪x, v⟫`, which is onto as soon
as `x ≠ 0`. The same holds for every nonzero value of `x ↦ -‖x‖²`
(`TauCeti.isRegularValue_neg_norm_sq`), whose derivative is the negated one. More generally, for a
subspace `K` with orthogonal projection `P`, the map `x ↦ ‖P x‖²` has derivative `v ↦ 2 ⟪P x, v⟫`
(`Submodule.hasFDerivAt_norm_sq_starProjection`), so every nonzero value of it is regular
(`Submodule.isRegularValue_norm_sq_starProjection`). Likewise, for a symmetric `A`, every nonzero
value of the quadratic form `x ↦ ⟪A x, x⟫` is regular
(`LinearMap.IsSymmetric.isRegularValue_inner_apply_self`): on the level `⟪A x, x⟫ = c ≠ 0`, the
derivative `v ↦ 2 ⟪A x, v⟫` is onto.
-/

public section

open scoped ContDiff Manifold RealInnerProductSpace

namespace Submodule

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E)
  [K.HasOrthogonalProjection]

/-- The squared norm of the orthogonal projection onto `K` is smooth. -/
theorem contMDiff_norm_sq_starProjection :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ ‖K.starProjection x‖ ^ (2 : ℕ)) :=
  ((contDiff_norm_sq ℝ).comp K.starProjection.contDiff).contMDiff

/-- Every nonzero value of `x ↦ ‖P x‖²` is a regular value: the derivative `v ↦ 2 ⟪P x, v⟫` at a
point with `P x ≠ 0` is onto. -/
theorem isRegularValue_norm_sq_starProjection {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ‖K.starProjection x‖ ^ (2 : ℕ)) c := by
  rw [isRegularValue_iff]
  intro x hx
  have hx2 : ‖K.starProjection x‖ ^ 2 ≠ 0 := by
    intro h
    exact hc (hx.symm.trans h)
  rw [isRegularPoint_iff_surjective_fderiv, (K.hasFDerivAt_norm_sq_starProjection x).fderiv]
  intro t
  refine ⟨(t / (2 * ‖K.starProjection x‖ ^ 2)) • K.starProjection x, ?_⟩
  have hx1 : ‖K.starProjection x‖ ≠ 0 := fun h ↦ hx2 (by rw [h]; ring)
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_right,
    real_inner_self_eq_norm_sq, smul_eq_mul]
  field_simp

end Submodule

section Quadric

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic form `x ↦ ⟪A x, x⟫` is smooth. -/
theorem ContinuousLinearMap.contMDiff_inner_apply_self (A : E →L[ℝ] E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ ⟪A x, x⟫) :=
  (A.contDiff.inner ℝ contDiff_id).contMDiff

/-- For a symmetric `A`, every nonzero value `c` of `x ↦ ⟪A x, x⟫` is a regular value: on the
level, `2 ⟪A x, x⟫ = 2 c ≠ 0`, so the derivative `v ↦ 2 ⟪A x, v⟫` is onto. -/
theorem LinearMap.IsSymmetric.isRegularValue_inner_apply_self {A : E →L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ⟪A x, x⟫) c := by
  have hf : (fun x : E ↦ ⟪A x, x⟫) = A.reApplyInnerSelf := by
    ext x
    simp [ContinuousLinearMap.reApplyInnerSelf_apply]
  rw [isRegularValue_iff]
  intro x hx
  rw [isRegularPoint_iff_surjective_fderiv, hf,
    (hA.hasStrictFDerivAt_reApplyInnerSelf x).hasFDerivAt.fderiv]
  intro t
  refine ⟨(t / (2 * c)) • x, ?_⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_right, hx,
    nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

end Quadric

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every nonzero value of the squared norm on a real inner product space is a regular value:
the derivative `v ↦ 2 ⟪x, v⟫` at a point `x ≠ 0` is onto. -/
theorem isRegularValue_norm_sq {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ‖x‖ ^ 2) c := by
  simpa [Submodule.starProjection_top] using
    (⊤ : Submodule ℝ E).isRegularValue_norm_sq_starProjection hc

/-- The negated squared norm is smooth on the flat space. -/
theorem contMDiff_neg_norm_sq_model_space {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) k fun x : E ↦ -‖x‖ ^ 2 :=
  (contDiff_norm_sq ℝ).neg.contMDiff

/-- Every nonzero value of the negated squared norm on a real inner product space is a regular
value: its derivative at a point is the negation of that of the squared norm, which is onto at
every point of the level `‖x‖² = -c`. -/
theorem isRegularValue_neg_norm_sq {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ -‖x‖ ^ 2) c :=
  isRegularValue_neg_iff.2 (isRegularValue_norm_sq (neg_ne_zero.2 hc))

end TauCeti
