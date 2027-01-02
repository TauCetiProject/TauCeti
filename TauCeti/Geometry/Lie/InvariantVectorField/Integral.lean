/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Lie.InvariantVectorField.Exponential
import TauCeti.MeasureTheory.Group.Translation.Deriv

/-!
# Integration by parts for invariant derivatives on a Lie group

Let `G` be a real Lie group with a right-invariant measure `μ`. For `X` in the Lie algebra, the
right differentiation `R_X f (g) = d/dt|₀ f (g exp(tX))` is the derivative along the left-invariant
vector field of `X`, whose flow consists of right translations and so preserves `μ`. Hence the
integral of `R_X f` vanishes for every integrable differentiable function `f`, and the product rule
gives the integration by parts formula `∫ L(f, R_X h) dμ = -∫ L(R_X f, h) dμ` for a continuous
bilinear map `L`.

Without integrability of `f` the first statement is false: on `ℝ` the function `arctan` has an
integrable derivative with integral `π`.

## Main results

* `TauCeti.integral_frameDeriv_mulInvariantVectorField_eq_zero`: `∫ R_X f dμ = 0`.
* `TauCeti.integral_bilinear_frameDeriv_mulInvariantVectorField_right_eq_neg_left`: integration by
  parts.
-/

public section

open MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {μ : Measure G} [μ.IsMulRightInvariant]

/-- **The integral of a right derivative vanishes**: `∫ R_X f dμ = 0` for a right-invariant measure
`μ` on a Lie group and an integrable differentiable function `f`. If `R_X f` is not integrable, its
integral is zero by convention. -/
theorem integral_frameDeriv_mulInvariantVectorField_eq_zero {f : G → F}
    (hf : MDifferentiable I 𝓘(ℝ, F) f) (hfi : Integrable f μ) (X : GroupLieAlgebra I G) :
    ∫ g, frameDeriv I mulInvariantVectorField X f g ∂μ = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  exact integral_eq_zero_of_hasDerivAt_mul_right
    (GroupLieAlgebra.continuous_mulInvariantExp_smul X).measurable hfi
    (.of_forall fun g t _ ↦ (hf _).hasDerivAt_apply_mul_mulInvariantExp_smul)

/-- **Integration by parts for right derivatives**: `∫ L(f, R_X h) dμ = -∫ L(R_X f, h) dμ` for a
continuous bilinear map `L`, a right-invariant measure `μ` on a Lie group and differentiable
functions `f` and `h`, if the three products `L(f, h)`, `L(R_X f, h)` and `L(f, R_X h)` are
integrable. -/
theorem integral_bilinear_frameDeriv_mulInvariantVectorField_right_eq_neg_left
    (L : F →L[ℝ] F' →L[ℝ] F'') {f : G → F} {h : G → F'} {X : GroupLieAlgebra I G}
    (hf'h : Integrable (fun g ↦ L (frameDeriv I mulInvariantVectorField X f g) (h g)) μ)
    (hfh' : Integrable (fun g ↦ L (f g) (frameDeriv I mulInvariantVectorField X h g)) μ)
    (hfh : Integrable (fun g ↦ L (f g) (h g)) μ)
    (hf : MDifferentiable I 𝓘(ℝ, F) f) (hh : MDifferentiable I 𝓘(ℝ, F') h) :
    ∫ g, L (f g) (frameDeriv I mulInvariantVectorField X h g) ∂μ =
      -∫ g, L (frameDeriv I mulInvariantVectorField X f g) (h g) ∂μ := by
  have hL : MDifferentiable I 𝓘(ℝ, F'') fun g ↦ L (f g) (h g) := fun g ↦
    (L.differentiableAt.comp_mdifferentiableAt (hf g)).clm_apply (hh g)
  have h0 := integral_frameDeriv_mulInvariantVectorField_eq_zero hL hfh X
  rw [frameDeriv_of_bilinear _ X L hf hh, integral_add' hfh' hf'h] at h0
  exact eq_neg_of_add_eq_zero_left h0

end TauCeti
