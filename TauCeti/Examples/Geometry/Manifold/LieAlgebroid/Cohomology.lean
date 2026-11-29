/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LieAlgebroid.ChevalleyEilenberg
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
public import TauCeti.Geometry.Manifold.VectorField.Real
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Example: the rescaled tangent Lie algebroid on `ℝ`

We construct the Lie algebroid `scaledTangentReal` on `Tℝ` whose anchor is `ρ(∂_x) = x ∂_x` and
whose bracket is `[f ∂_x, g ∂_x] = x (f g' - g f') ∂_x`, and compute its degree-zero
Chevalley–Eilenberg differential `d_A f (∂_x) = x f'(x)`. Its degree-zero cocycles are precisely
the constant functions (`scaledTangentReal_extDeriv_zero_eq_zero_iff`).
-/

public section
noncomputable section

open Bundle Manifold VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti.LieAlgebroid

local notation "VFℝ" => Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯
local notation "C∞ℝ" => C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯

private theorem tangent_real_bracket_eq (u v : VFℝ) :
    (tangent 𝓘(ℝ, ℝ) ℝ).bracket u v = (u.realFieldCoord * lineDerivation ℝ 1 v.realFieldCoord -
      v.realFieldCoord * lineDerivation ℝ 1 u.realFieldCoord) • constVectorFieldSection ∞ 1 := by
  ext x; simp [ContMDiffSection.mlieBracket_realField_apply, ContMDiffSection.smul_apply]

/-- The Lie algebroid on `Tℝ` with rescaled anchor `ρ(∂_x) = x ∂_x` and bracket
`[f ∂_x, g ∂_x] = x (f g' - g f') ∂_x`. -/
def scaledTangentReal : LieAlgebroid 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) where
  anchor := (ContMDiffMap.id : C∞ℝ) • (tangent 𝓘(ℝ, ℝ) ℝ).anchor
  bracket := LinearMap.mk₂ ℝ (fun u v ↦ (ContMDiffMap.id : C∞ℝ) • (tangent 𝓘(ℝ, ℝ) ℝ).bracket u v)
    (fun _ _ _ ↦ by simp [map_add, smul_add]) (fun c _ _ ↦ by simp [smul_comm c])
    (fun _ _ _ ↦ by simp [map_add, smul_add]) (fun c _ _ ↦ by simp [smul_comm c])
  bracket_self _ := by simp [(tangent 𝓘(ℝ, ℝ) ℝ).bracket_self]
  bracket_bracket u v w := by
    simp only [LinearMap.mk₂_apply, tangent_real_bracket_eq, ← mul_smul,
      ContMDiffSection.realFieldCoord_smul_constVectorFieldSection, ← add_smul, Derivation.leibniz,
      map_sub, smul_eq_mul]; congr 1; ring
  bracket_smul_apply u v f x := by
    simp only [LinearMap.mk₂_apply, ContMDiffSection.smul_apply,
      (tangent 𝓘(ℝ, ℝ) ℝ).bracket_smul_apply, tangent_anchor_apply, FunLike.coe_smul,
      Pi.smul_apply, map_smul, ContMDiffMap.id_apply]; module

@[simp] theorem scaledTangentReal_anchor_apply (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    scaledTangentReal.anchor x v = x • v := by simp [scaledTangentReal, ContMDiffSection.smul_apply]
/-- The Lie bracket of `scaledTangentReal` rescales the vector-field Lie bracket by `x`. -/
theorem scaledTangentReal_bracket (u v : VFℝ) : scaledTangentReal.bracket u v =
    (ContMDiffMap.id : C∞ℝ) • (tangent 𝓘(ℝ, ℝ) ℝ).bracket u v := by simp [scaledTangentReal]
@[simp] theorem scaledTangentReal_bracket_apply (u v : VFℝ) (x : ℝ) :
    scaledTangentReal.bracket u v x = x • mlieBracket 𝓘(ℝ, ℝ) u v x := by
  simp [scaledTangentReal_bracket, ContMDiffSection.smul_apply]
/-- Degree-zero Chevalley–Eilenberg differential on `scaledTangentReal`: `d_A f (∂_x) = x f'(x)`. -/
theorem scaledTangentReal_extDeriv_zero_apply (f : C∞ℝ) (x : ℝ) :
    (scaledTangentReal.extDeriv 0
        (ContMDiffSection.constOfIsEmptyEquiv 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ)) (Fin 0) f)) x
          ![constVectorFieldSection ∞ (1 : ℝ) x] = x * fderiv ℝ f x 1 := by
  rw [scaledTangentReal.extDeriv_zero_apply]
  simp [mvfderiv_eq_fderiv]
/-- `d_A x` on `scaledTangentReal` evaluates on `∂_x` to `x` and vanishes at `0`. -/
theorem scaledTangentReal_extDeriv_zero_id (x : ℝ) :
    (scaledTangentReal.extDeriv 0
        (ContMDiffSection.constOfIsEmptyEquiv 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ)) (Fin 0)
          ContMDiffMap.id)) x ![constVectorFieldSection ∞ (1 : ℝ) x] = x := by
  rw [scaledTangentReal_extDeriv_zero_apply, ContMDiffMap.coe_id]; simp
/-- Degree-zero cocycles of `scaledTangentReal` on `ℝ` are precisely the constant functions. -/
theorem scaledTangentReal_extDeriv_zero_eq_zero_iff
    (η : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ [⋀^Fin 0]→L[ℝ] ℝ,
      fun x ↦ TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 0]→L[ℝ] ℝ⟯) :
    scaledTangentReal.extDeriv 0 η = 0 ↔ ∃ c : ℝ,
      η = ContMDiffSection.constOfIsEmptyEquiv 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ)) (Fin 0)
        (ContMDiffMap.const c) := by
  constructor
  · intro hη
    let f :=
      (ContMDiffSection.constOfIsEmptyEquiv 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ)) (Fin 0)).symm η
    have hηf : η =
        ContMDiffSection.constOfIsEmptyEquiv 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ)) (Fin 0) f :=
      (ContMDiffSection.constOfIsEmptyEquiv 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ))
        (Fin 0)).apply_symm_apply η |>.symm
    have hcompl : ∀ x ∈ ({0}ᶜ : Set ℝ), lineDerivation ℝ (1 : ℝ) f x = 0 := fun x hx ↦ by
      have hx' := congr($hη x ![constVectorFieldSection ∞ (1 : ℝ) x])
      rw [hηf, scaledTangentReal_extDeriv_zero_apply, ← lineDerivation_apply_apply] at hx'
      exact (mul_eq_zero.mp hx').resolve_left hx
    have hfderiv (x : ℝ) : fderiv ℝ f x = 0 := by
      ext; rw [← lineDerivation_apply_apply]
      exact congr_fun ((lineDerivation ℝ (1 : ℝ) f).contMDiff.continuous.ext_on
        (dense_compl_singleton (0 : ℝ)) continuous_const hcompl) x
    refine ⟨f 0, ?_⟩; rw [hηf]; congr 1; ext x
    exact is_const_of_fderiv_eq_zero (f.contMDiff.contDiff.differentiable (by simp)) hfderiv x 0
  · rintro ⟨c, rfl⟩
    refine ContMDiffSection.eq_of_evalAlternating_eq ?_
    ext s
    have hs : s = ![s 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hs, scaledTangentReal.evalAlternating_extDeriv_zero_constOfIsEmptyEquiv,
      anchorDeriv_const_right]
    simp
end TauCeti.LieAlgebroid
