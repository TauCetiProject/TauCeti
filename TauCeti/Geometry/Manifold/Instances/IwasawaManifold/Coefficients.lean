/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.IwasawaManifold.Holomorphic
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Opens.Contraction
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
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

private theorem liftEval_apply (η : Z) (p v : Cover) :
    liftEval η p v = evalAt η (mk p) (mfderiv I𝕔 I𝕔 mk p v) := by
  -- The source and target tangent spaces of the derivative are both modelled on `Cover`.
  erw [liftEval, LinearMap.comp_apply]

private theorem evalAt_apply (η : Z) (x : IwasawaManifold) (v : Cover) :
    evalAt η x v = η.val.val.val x ![v] :=
  (rfl)

private theorem differentiable_liftEval (η : Z) (v : Cover) :
    Differentiable ℂ (fun p ↦ liftEval η p v) := by
  let U : TopologicalSpace.Opens Cover := ⊤
  have hc : ContMDiff Iᵣ Iᵣ ∞ (mk ∘ (Subtype.val : U → Cover)) :=
    contMDiff_mk_real.comp contMDiff_subtypeVal
  have hj : IsPseudoholomorphic (ofComplexManifold Cover U) J (mk ∘ Subtype.val) :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr <|
      mdifferentiable_mk.comp (contMDiff_subtypeVal.mdifferentiable one_ne_zero)
  intro p
  have ht := ((J).mem_typeForms _ _ _).mp η.val.property
  refine ht.differentiableAt_mpullback_coeff ((Dolbeault.mem_closedForms _ _ η.val).mp
    η.property) hc hj ![v] (fun z ↦ ?_) (show p ∈ U from Set.mem_univ _)
  -- Identify the real and complex model fibres at the projection using `eval_mfderiv_mk`.
  erw [liftEval_apply, evalAt_apply, eval_mfderiv_mk]
  exact (SmoothForm.mpullback_apply _ contMDiff_mk_real η.val.val z.val ![v]).trans
    (SmoothForm.mpullback_comp_subtypeVal_apply hc η.val.val z ![v]).symm

/-- Evaluation of a holomorphic one-form on the dual invariant frame, extended linearly
to arbitrary constant combinations of its three vectors. -/
def coframeCoeff (η : Z) (x : IwasawaManifold) : (ℂ × ℂ × ℂ) →ₗ[ℂ] ℂ :=
  (evalAt η x).comp (coframe x).symm.toLinearEquiv.toLinearMap

theorem coframeCoeff_apply (η : Z) (x : IwasawaManifold) (w : ℂ × ℂ × ℂ) :
    coframeCoeff η x w = η.val.val.val x ![(coframe x).symm w] :=
  (rfl)

private theorem coframeCoeff_mk (η : Z) (p : Cover) (w : ℂ × ℂ × ℂ) :
    coframeCoeff η (mk p) w = liftEval η p (Cover.shear p.x (Cover.toProd.symm w)) := by
  -- Read the inverse coframe in the model fibre, as in `liftEval_apply`.
  erw [coframeCoeff, LinearMap.comp_apply, liftEval_apply]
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
  rw [funext he]
  exact (differentiable_liftEval η v).add <|
    (Cover.differentiable_x.mul_const v.y).mul (differentiable_liftEval η _)

/-- The coefficients with respect to the invariant coframe are holomorphic functions. -/
theorem mdifferentiable_coframeCoeff (η : Z) (w : ℂ × ℂ × ℂ) :
    MDifferentiable I𝕔 𝓘(ℂ) (fun x ↦ coframeCoeff η x w) := by
  intro x
  obtain ⟨p, rfl⟩ := mk_surjective x
  exact ((isLocalDiffeomorph_mk (n := 1) p).mdifferentiableAt_comp_iff one_ne_zero).mp
    ((differentiable_coframeCoeff_mk η w).mdifferentiable p)

/-- A holomorphic one-form has constant coefficients in the invariant coframe. -/
theorem coframeCoeff_eq (η : Z) (x y : IwasawaManifold) :
    coframeCoeff η x = coframeCoeff η y :=
  LinearMap.ext fun w ↦
    MDifferentiable.apply_eq_of_compactSpace (mdifferentiable_coframeCoeff η w) x y

end TauCeti.IwasawaManifold
