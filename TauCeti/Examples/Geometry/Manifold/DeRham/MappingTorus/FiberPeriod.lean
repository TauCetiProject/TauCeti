/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.FiberPeriod
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle

/-!
# Examples: the area transgression on the torus

The area transgression of loops of seamed paths
(`TauCeti.SmoothMappingTorus.areaTransgression`) is evaluated here for the identity of the torus
`T² = ℝ² / ℤ²` with its area form `dx ∧ dy` (`TauCeti.Examples.SeamedArea.areaForm`). The seamed
paths of the identity are the loops of `T²`, and its mapping torus is `T² × S¹`.

The loop of loops `γ_s(t) = ([t], [s])` (`TauCeti.Examples.SeamedArea.horizontalLoop`) sweeps out
the torus `(t, s) ↦ [γ_s(t), t]`, which projects onto `T²` by the identity in the orientation
`dt ∧ ds`. Its area transgression is `∫_{T²} dx ∧ dy = 1`
(`TauCeti.Examples.SeamedArea.areaTransgression_horizontalLoop`). Every map of a sphere into `T²`
is null-homotopic, so `dx ∧ dy` has zero area on spheres; the transgression is nonzero all the
same, because the swept torus is a torus in the mapping torus, not the image of a sphere of `T²`.
A loop of constant loops `γ_s ≡ x_s` sweeps out a torus
lying over the circle `s ↦ x_s` instead, and has area transgression `0`
(`TauCeti.SmoothMappingTorus.areaTransgression_torusClassHom_eq_zero_of_const`).
-/

public section

noncomputable section

open Set Function TauCeti
open scoped Manifold ContDiff

namespace TauCeti.Examples.SeamedArea

/-- The torus `T² = ℝ² / ℤ²`. -/
abbrev T2 : Type := UnitAddCircle × UnitAddCircle

/-- The area form `dx ∧ dy` of the torus, the wedge of the time forms of the two circles. -/
def areaForm : SmoothTwoForm (𝓘(ℝ).prod 𝓘(ℝ)) T2 :=
  SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
    (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm 1))

/-- The area form `dx ∧ dy` evaluates on two tangent vectors of the torus as their determinant. -/
@[simp]
theorem areaForm_apply (x : T2) (v : Fin 2 → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x) :
    areaForm.val x v = (v 0).1 * (v 1).2 - (v 1).1 * (v 0).2 := by
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  exact (SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans
    (AddCircle.eval₂_wedge_timeForm 1 1 x (v 0) (v 1))

/-- The area form of the torus is closed. -/
theorem isClosed_areaForm : areaForm.IsClosed :=
  SmoothForm.mem_closedForms_iff_isClosed.1 (SmoothForm.wedge_mem_closedForms
    ((AddCircle.isClosed_timeForm 1).mpullback _ _).mem_closedForms
    ((AddCircle.isClosed_timeForm 1).mpullback _ _).mem_closedForms)

/-- The identity of the torus preserves its area form. -/
theorem mpullback_refl_areaForm :
    SmoothForm.mpullback (Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) T2 ∞)
      (Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) T2 ∞).contMDiff areaForm = areaForm :=
  -- The identity diffeomorphism is the identity map, whose pullback is the identity.
  LinearMap.congr_fun SmoothForm.mpullback_id areaForm

/-- The loop of seamed paths `s ↦ (t ↦ ([t], [s]))` of the identity of the torus: each path runs
once around the first circle, at the height `[s]` in the second. -/
def horizontalLoop :
    C(UnitAddCircle, SeamedPath (Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) T2 ∞).toHomeomorph.symm) where
  toFun s := ⟨⟨fun t ↦ (((t : ℝ) : UnitAddCircle), s), by fun_prop⟩, by simp⟩
  continuous_toFun :=
    (ContinuousMap.continuous_of_continuous_uncurry _
      (by fun_prop : Continuous fun p : UnitAddCircle × unitInterval ↦
        (((p.2 : ℝ) : UnitAddCircle), p.1))).subtype_mk fun _ ↦ by simp

/-- The paths of the loop `TauCeti.Examples.SeamedArea.horizontalLoop`. -/
theorem horizontalLoop_apply (s : UnitAddCircle) (t : unitInterval) :
    (horizontalLoop s).val t = (((t : ℝ) : UnitAddCircle), s) :=
  (rfl)

/-- **The area transgression of the horizontal loop of the torus is the area of the torus.** For
the identity of `T²` and its area form `dx ∧ dy`, the loop of seamed paths `γ_s(t) = ([t], [s])`
(`TauCeti.Examples.SeamedArea.horizontalLoop`) sweeps out the torus `(t, s) ↦ [γ_s(t), t]` in the
mapping torus `T² × S¹`, which projects onto `T²` by the identity in the orientation `dt ∧ ds`. Its
area transgression is `∫_{T²} dx ∧ dy = 1`. -/
theorem areaTransgression_horizontalLoop :
    SmoothMappingTorus.areaTransgression mpullback_refl_areaForm isClosed_areaForm
      (ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily _ horizontalLoop).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1)) = 1 := by
  -- The loop is traced by `u (s, t) = ([t], [s])`, the quotient map after exchanging coordinates.
  let u : ℝ × ℝ → T2 := fun z ↦ ((z.2 : UnitAddCircle), (z.1 : UnitAddCircle))
  -- Its derivative exchanges the two coordinates.
  have hd (z : ℝ × ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) u z
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
    ContinuousLinearMap.id_comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) ▸ (AddCircle.hasMFDerivAt_prodMap_coe 1 1 (z.2, z.1)).comp z
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasMFDerivAt
  have hv (z v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) u z v = v.swap := by
    rw [(hd z).mfderiv]
    exact ContinuousLinearMap.prod_apply _ _ v
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ u :=
    (AddCircle.isLocalDiffeomorph_prodMap_coe 1 1 ∞).contMDiff.comp
      (contDiff_snd.prodMk contDiff_fst).contMDiff
  -- The integrand is `(dx ∧ dy)((0, 1), (1, 0)) = -1`.
  have hval (z : ℝ × ℝ) : areaForm.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) u z (0, 1)] = -1 := by
    -- `areaForm` is the wedge of the time forms, so the integrand is `eval₂_wedge_timeForm` at
    -- `(0, 1)` and `(1, 0)`.
    rw [hv, hv, Prod.swap_prod_mk, Prod.swap_prod_mk, areaForm]
    exact (SmoothBundleForm.eval₂_apply _ (u z) (0, 1) (1, 0)).symm.trans
      ((AddCircle.eval₂_wedge_timeForm 1 1 (u z) _ _).trans (by norm_num))
  rw [SmoothMappingTorus.areaTransgression_singularHomologyMap_sectionFamily _ _ hu
    (fun s t ↦ by simp [u]) horizontalLoop (fun s t ↦ rfl), neg_eq_iff_eq_neg, rectangleIntegral_eq]
  simp only [hval]
  -- The bounds `(0, 0).1`, `(1, 1).1`, `(0, 0).2`, `(1, 1).2` of the iterated integral are `0, 1`.
  exact (by simp : ∫ _ in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..1, (-1 : ℝ) = -1)

end TauCeti.Examples.SeamedArea
