/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Symplectic.Liouville.Plane

/-!
# The variable-coordinate exterior derivative on the real plane

This file transfers the flat calculation `d(x dy) = dx ∧ dy` to the self-model manifold
`ℝ × ℝ`. It supplies the variable-coefficient half of the standard planar exterior-calculus
normalization; the constant-coordinate identity is the companion half of the same calculation.

The proof uses the model-space comparison for `mextDeriv` and the canonical flat calculation;
no new coordinate or wedge construction is introduced here.

The same form, bundled as a smooth form on the manifold `ℝ × ℝ`
(`TauCeti.Prod.realPlaneXDyForm`), is therefore not closed
(`TauCeti.Prod.not_isClosed_realPlaneXDyForm`). This makes it a test case for statements about
smooth one-forms that are not closed, such as the exact magnetic forms `ω + π^*dσ` of a cotangent
bundle, which differ from the canonical form exactly when `σ` is not closed.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

/-- The first coordinate `x` of the plane, as a smooth function. -/
private def planeFst : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯ :=
  ⟨fun p ↦ p.1, contDiff_fst.contMDiff⟩

private theorem planeFst_apply (p : ℝ × ℝ) : planeFst p = p.1 :=
  (rfl)

namespace Prod

/-- The manifold exterior derivative of `x dy` is the standard area form `dx ∧ dy`. -/
@[simp]
theorem mextDeriv_realPlaneXDy :
    mextDeriv (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) (F := ℝ) (k := 1)
        ((fun p ↦ _root_.Prod.realPlaneXDy p) :
          RoughForm (𝓘(ℝ, ℝ × ℝ)) (ℝ × ℝ) ℝ 1) =
      ((fun p ↦ (_root_.Prod.realPlaneDx p).wedge (_root_.Prod.realPlaneDy p)) :
        RoughForm (𝓘(ℝ, ℝ × ℝ)) (ℝ × ℝ) ℝ 2) := by
  funext p
  have h := mextDeriv_eq_extDeriv
    ((fun p ↦ _root_.Prod.realPlaneXDy p) :
      RoughForm (𝓘(ℝ, ℝ × ℝ)) (ℝ × ℝ) ℝ 1) p
  exact h.trans (_root_.Prod.extDeriv_realPlaneXDy p)

/-- The coordinate one-form `x dy` on the plane `ℝ × ℝ`, viewed as a manifold, as a smooth form. -/
def realPlaneXDyForm : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  SmoothForm.funSMulₗ planeFst (SmoothForm.const (_root_.Prod.realPlaneDy 0))

/-- The smooth form `x dy` is the coordinate one-form `Prod.realPlaneXDy` at every point. -/
@[simp]
theorem realPlaneXDyForm_val :
    realPlaneXDyForm.val =
      ((fun p ↦ _root_.Prod.realPlaneXDy p) : RoughForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1) := by
  funext p
  ext v
  rw [realPlaneXDyForm, SmoothForm.coe_funSMulₗ]
  simp only [SmoothForm.const_apply, planeFst_apply, NormedSpace.fromTangentSpace_apply (𝕜 := ℝ),
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact (congrArg (p.1 * ·) (_root_.Prod.realPlaneDy_apply 0 v)).trans
    (_root_.Prod.realPlaneXDy_apply p v).symm

/-- The one-form `x dy` on the plane is not closed: its exterior derivative is `dx ∧ dy`. -/
theorem not_isClosed_realPlaneXDyForm : ¬realPlaneXDyForm.IsClosed := by
  rw [SmoothForm.isClosed_def, realPlaneXDyForm_val, mextDeriv_realPlaneXDy]
  intro h
  have h0 : (_root_.Prod.realPlaneDx (0 : ℝ × ℝ)).wedge (_root_.Prod.realPlaneDy 0) = 0 :=
    congrFun h 0
  have h1 := _root_.Prod.realPlaneDx_wedge_realPlaneDy_finTwoProd (0 : ℝ × ℝ)
  rw [h0] at h1
  simp at h1

end Prod

end TauCeti
