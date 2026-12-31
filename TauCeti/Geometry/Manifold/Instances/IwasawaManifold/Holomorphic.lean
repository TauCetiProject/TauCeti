/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.IwasawaManifold.Coframe
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz

/-!
# Holomorphicity of the Iwasawa coframe

All three forms have type `(1,0)` and are killed by `∂bar`. The central one has
`∂γ = -α ∧ β`, which is nowhere zero and represents a nonzero Dolbeault class.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.IwasawaManifold

open SmoothAlmostComplexStructure

local notation "Iᵣ" => 𝓘(ℝ, Cover)
local notation "I𝕔" => 𝓘(ℂ, Cover)
local notation "W" => SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
local notation "J" => ofComplexManifold Cover IwasawaManifold

private theorem coframe_smul (x : IwasawaManifold) (c : ℂ) (v : Cover) :
    (alpha.val x ![c • v], beta.val x ![c • v], gamma.val x ![c • v]) =
      c • (alpha.val x ![v], beta.val x ![v], gamma.val x ![v]) :=
  (coframe_apply x _).symm.trans <| ((coframe x).map_smul c v).trans <|
    congrArg (c • ·) (coframe_apply x v)

/-- The first coordinate form has type `(1,0)`. -/
theorem isOfType_alpha : alpha.IsOfType J 1 0 := by
  refine SmoothForm.isOfType_one_zero_iff.mpr fun x v ↦ ?_
  rw [ofComplexManifold_apply_tangentSpace]
  exact congrArg Prod.fst (coframe_smul x Complex.I v)

/-- The second coordinate form has type `(1,0)`. -/
theorem isOfType_beta : beta.IsOfType J 1 0 := by
  refine SmoothForm.isOfType_one_zero_iff.mpr fun x v ↦ ?_
  rw [ofComplexManifold_apply_tangentSpace]
  exact congrArg (fun w ↦ w.2.1) (coframe_smul x Complex.I v)

/-- The central invariant form has type `(1,0)`. -/
theorem isOfType_gamma : gamma.IsOfType J 1 0 := by
  refine SmoothForm.isOfType_one_zero_iff.mpr fun x v ↦ ?_
  rw [ofComplexManifold_apply_tangentSpace]
  exact congrArg (fun w ↦ w.2.2) (coframe_smul x Complex.I v)

/-- The wedge of the two closed forms has pure type `(2,0)`. -/
theorem isOfType_wedgeWith_alpha_beta : (W alpha beta).IsOfType J 2 0 :=
  SmoothForm.IsOfType.wedgeWith (μ := ContinuousLinearMap.mul ℝ ℂ)
    (fun c a b ↦ mul_assoc c a b) (fun c a b ↦ mul_left_comm a c b)
    isOfType_alpha isOfType_beta

@[simp] theorem delBar_alpha : (J).delBar alpha = 0 := by
  rw [isOfType_alpha.delBar_eq, mextDerivₗ_alpha, map_zero]

@[simp] theorem delBar_beta : (J).delBar beta = 0 := by
  rw [isOfType_beta.delBar_eq, mextDerivₗ_beta, map_zero]

@[simp] theorem delBar_gamma : (J).delBar gamma = 0 := by
  rw [isOfType_gamma.delBar_eq, mextDerivₗ_gamma, map_neg,
    isOfType_wedgeWith_alpha_beta.typeProjection_of_ne (by decide : (1, 1) ≠ (2, 0)), neg_zero]

@[simp] theorem del_alpha : (J).del alpha = 0 := by
  rw [isOfType_alpha.del_eq, mextDerivₗ_alpha, map_zero]

@[simp] theorem del_beta : (J).del beta = 0 := by
  rw [isOfType_beta.del_eq, mextDerivₗ_beta, map_zero]

/-- The nontrivial holomorphic structure equation of the Iwasawa manifold. -/
@[simp] theorem del_gamma : (J).del gamma = -W alpha beta := by
  rw [isOfType_gamma.del_eq, mextDerivₗ_gamma, map_neg,
    isOfType_wedgeWith_alpha_beta.typeProjection_self]

/-- The horizontal two-form is nonzero at every point. -/
theorem wedgeWith_alpha_beta_apply_ne_zero (x : IwasawaManifold) :
    (W alpha beta).val x ≠ 0 := by
  let u : Cover := (coframe x).symm (1, 0, 0)
  let v : Cover := (coframe x).symm (0, 1, 0)
  obtain ⟨hu, hu', _⟩ := Prod.mk.inj (coframe_symm_apply x (1, 0, 0)) |>.imp_right Prod.mk.inj
  obtain ⟨hv, hv', _⟩ := Prod.mk.inj (coframe_symm_apply x (0, 1, 0)) |>.imp_right Prod.mk.inj
  have he : (W alpha beta).val x ![u, v] = 1 := by
    refine (SmoothForm.wedgeWith_apply_one_one _ alpha beta x u v).trans ?_
    rw [hu, hv', hv, hu']
    exact (show (1 : ℂ) * 1 - 0 * 0 = 1 by simp)
  intro h
  rw [h] at he
  exact zero_ne_one he

/-- The central holomorphic one-form is not closed. -/
theorem del_gamma_ne_zero : (J).del gamma ≠ 0 := by
  rw [del_gamma, neg_ne_zero]
  intro h
  exact wedgeWith_alpha_beta_apply_ne_zero (mk 0) (congrArg (fun η ↦ η.val (mk 0)) h)

/-- The cocycle `∂γ` of bidegree `(2,0)` in the Dolbeault complex. -/
def delGamma : Dolbeault.closedForms Cover IwasawaManifold ℂ 2 0 :=
  ⟨⟨(J).del gamma, ((J).mem_typeForms _ _ _).mpr isOfType_gamma.del⟩,
    (Dolbeault.mem_closedForms _ _ _).mpr <| by
      change (J).delBar ((J).del gamma) = 0
      rw [delBar_del_ofComplexManifold, delBar_gamma, map_zero, neg_zero]⟩

/-- The cocycle is represented by the holomorphic differential of the central form. -/
theorem coe_delGamma : delGamma.val.val = (J).del gamma :=
  (rfl)

/-- The class of `∂γ` is nonzero in Dolbeault cohomology. There are no boundaries at `q = 0`. -/
theorem mk_delGamma_ne_zero : dolbeaultCohomology.mk 2 0 delGamma ≠ 0 := by
  intro h
  rw [← dolbeaultCohomology.mkZeroEquiv_apply] at h
  rw [LinearEquiv.map_eq_zero_iff] at h
  exact del_gamma_ne_zero (congrArg (fun η ↦ η.val.val) h)

end TauCeti.IwasawaManifold
