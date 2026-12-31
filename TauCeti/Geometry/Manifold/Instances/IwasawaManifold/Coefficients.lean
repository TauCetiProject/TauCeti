/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.IwasawaManifold.Holomorphic
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Opens.Contraction
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Naturality
import Mathlib.Geometry.Manifold.Complex

/-!
# Holomorphic one-forms on the Iwasawa manifold have constant coefficients

The pullback of a holomorphic one-form has entire coefficients in the coordinate basis.
The inverse shear giving the dual invariant frame is holomorphic as well. Evaluation on
this frame therefore gives holomorphic functions on the compact connected quotient.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.IwasawaManifold

open SmoothAlmostComplexStructure

local notation "Iᵣ" => 𝓘(ℝ, Cover)
local notation "I𝕔" => 𝓘(ℂ, Cover)
local notation "J" => ofComplexManifold Cover IwasawaManifold
local notation "Z" => Dolbeault.closedForms Cover IwasawaManifold ℂ 1 0

/-- A holomorphic one-form is complex-linear on the tangent space. -/
private def evalAt (η : Z) (x : IwasawaManifold) : Cover →ₗ[ℂ] ℂ where
  toFun v := η.val.val.val x ![v]
  map_add' v w := ContinuousAlternatingMap.vecCons_add _ ![] v w
  map_smul' c v := by
    have h : (η.val.val.val x : Cover [⋀^Fin 1]→L[ℝ] ℂ).IsOfType
        (Complex.I • ContinuousLinearMap.id ℝ Cover) 1 0 := by
      have hη := ((J).mem_typeForms _ _ _).mp η.val.property
      simpa only [toEndomorphism_ofComplexManifold] using hη.apply x
    have key (A : Cover [⋀^Fin 1]→L[ℝ] ℂ)
        (hA : A.IsOfType (Complex.I • ContinuousLinearMap.id ℝ Cover) 1 0) :
        A ![c • v] = c • A ![v] := hA.map_smul_complex c v
    exact key _ h

/-- Evaluation on the derivatives of the constant vector fields of the cover. -/
private def liftEval (η : Z) (p : Cover) : Cover →ₗ[ℂ] ℂ :=
  (evalAt η (mk p)).comp (mfderiv I𝕔 I𝕔 mk p).toLinearMap

private theorem differentiable_liftEval (η : Z) (v : Cover) :
    Differentiable ℂ (fun p ↦ liftEval η p v) := by
  let U : TopologicalSpace.Opens Cover := ⊤
  have hc : ContMDiff Iᵣ Iᵣ ∞ (mk ∘ (Subtype.val : U → Cover)) :=
    contMDiff_mk_real.comp contMDiff_subtypeVal
  have hj : IsPseudoholomorphic (ofComplexManifold Cover U) J (mk ∘ Subtype.val) :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr <|
      mdifferentiable_mk.comp (contMDiff_subtypeVal.mdifferentiable one_ne_zero)
  have ht := (((J).mem_typeForms _ _ _).mp η.val.property).mpullback hc hj
  have hd : (ofComplexManifold Cover U).delBar (SmoothForm.mpullback _ hc η.val.val) = 0 := by
    rw [← (ofComplexManifold Cover U).mpullback_delBar hc hj,
      (Dolbeault.mem_closedForms _ _ η.val).mp η.property, map_zero]
  have he (p : U) : liftEval η p v =
      (SmoothForm.mpullback _ hc η.val.val).val p ![v] := by
    refine (eval_mfderiv_mk η.val.val p v).trans ?_
    exact (SmoothForm.mpullback_apply _ contMDiff_mk_real η.val.val p.val ![v]).trans
      (SmoothForm.mpullback_comp_subtypeVal_apply hc η.val.val p ![v]).symm
  intro p
  let z : U := ⟨p, Set.mem_univ _⟩
  have h := ht.mdifferentiable_apply_of_delBar_eq_zero hd ![v] z
  apply mdifferentiableAt_iff_differentiableAt.1
  apply (Manifold.mdifferentiableAt_comp_subtype_val_iff (x := z)).1
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall he)

/-- Evaluation of a holomorphic one-form on the dual invariant frame, extended linearly
to arbitrary constant combinations of its three vectors. -/
def coframeCoeff (η : Z) (x : IwasawaManifold) : (ℂ × ℂ × ℂ) →ₗ[ℂ] ℂ :=
  (evalAt η x).comp (coframe x).symm.toLinearEquiv.toLinearMap

theorem coframeCoeff_apply (η : Z) (x : IwasawaManifold) (w : ℂ × ℂ × ℂ) :
    coframeCoeff η x w = η.val.val.val x ![(coframe x).symm w] :=
  (rfl)

private theorem coframeCoeff_mk (η : Z) (p : Cover) (w : ℂ × ℂ × ℂ) :
    coframeCoeff η (mk p) w = liftEval η p (Cover.shear p.x (Cover.toProd.symm w)) := by
  refine congrArg (evalAt η (mk p)) ?_
  apply (coframe (mk p)).injective
  refine ((coframe (mk p)).apply_symm_apply w).trans ?_
  refine Eq.trans ?_ (coframe_mfderiv_mk p _).symm
  rw [← Cover.coframe_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

private theorem differentiable_coframeCoeff_mk (η : Z) (w : ℂ × ℂ × ℂ) :
    Differentiable ℂ (fun p ↦ coframeCoeff η (mk p) w) := by
  let v := Cover.toProd.symm w
  have he (p : Cover) : coframeCoeff η (mk p) w =
      liftEval η p v + (p.x * v.y) * liftEval η p (Cover.mk 0 0 1) := by
    have hs : Cover.shear p.x v = v + (p.x * v.y) • Cover.mk 0 0 1 := by
      ext <;> simp
    rw [coframeCoeff_mk, hs, map_add, map_smul, smul_eq_mul]
  have hx : Differentiable ℂ Cover.x := by
    rw [← show ⇑Cover.xCLM = Cover.x from funext Cover.xCLM_apply]
    exact Cover.xCLM.differentiable
  rw [funext he]
  exact (differentiable_liftEval η v).add <|
    (hx.mul_const v.y).mul (differentiable_liftEval η _)

/-- The coefficients with respect to the invariant coframe are holomorphic functions. -/
theorem mdifferentiable_coframeCoeff (η : Z) (w : ℂ × ℂ × ℂ) :
    MDifferentiable I𝕔 𝓘(ℂ) (fun x ↦ coframeCoeff η x w) := by
  intro x
  obtain ⟨p, rfl⟩ := mk_surjective x
  have h := isLocalDiffeomorph_mk (n := 1) p
  have hd := (differentiable_coframeCoeff_mk η w).mdifferentiable
  have hi := h.contMDiffAt_localInverse.mdifferentiableAt one_ne_zero
  refine ((hd _).comp (mk p) hi).congr_of_eventuallyEq ?_
  exact (h.localInverse_eventuallyEq_right.fun_comp (fun y ↦ coframeCoeff η y w)).symm

/-- A holomorphic one-form has constant coefficients in the invariant coframe. -/
theorem coframeCoeff_eq (η : Z) (x y : IwasawaManifold) :
    coframeCoeff η x = coframeCoeff η y :=
  LinearMap.ext fun w ↦
    MDifferentiable.apply_eq_of_compactSpace (mdifferentiable_coframeCoeff η w) x y

end TauCeti.IwasawaManifold
