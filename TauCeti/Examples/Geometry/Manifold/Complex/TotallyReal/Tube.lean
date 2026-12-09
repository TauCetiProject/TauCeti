/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.TotallyReal.Tube
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean

/-!
# Regression examples: the `J`-normal tube of the real line in `ℂ`

For the inclusion of the real line into `ℂ`, with multiplication by `I` as almost complex
structure and the Euclidean metric, the `J`-normal exponential sends the tangent vector `y` at `x`
to `x + y I`, and its differential at the zero section sends the vertical vector `1` to `I`. So
the tube is normalized: the length of a tangent vector of the real line is the distance travelled
in the normal direction, which a reparametrization of the fibres, such as `y ↦ 2 y`, would
change.
-/

public section

open Complex Bundle
open scoped Manifold

namespace TauCeti.Examples.TotallyRealTube

/-- Multiplication by `I`, as a constant almost complex structure on `ℂ`. -/
noncomputable def mulI : ContMDiffAlmostComplexStructure 𝓘(ℝ, ℂ) ⊤ ℂ :=
  .const ⊤ (ContinuousLinearMap.lsmul ℝ ℂ I) fun v ↦ by simp [← mul_assoc]

/-- The `J`-normal exponential of `ℝ ⊂ ℂ` is `(x, y) ↦ x + y I`. -/
example (x y : ℝ) :
    mulI.normalExp (ofRealCLM : ℝ → ℂ) (⟨x, y⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) = x + y * I := by
  simp only [mulI, ContMDiffAlmostComplexStructure.normalExp_apply, ofRealCLM_apply,
    ContMDiffAlmostComplexStructure.const_toEndomorphism_apply, ContinuousLinearMap.mfderiv_eq,
    Manifold.riemannianExp_model_space, NormedSpace.fromTangentSpace_apply]
  -- The tangent vectors of `ℂ` are complex numbers only up to the `TangentSpace` synonym, which
  -- blocks the `simp` lemmas for `lsmul` and `ofRealCLM`; `erw` sees through it.
  erw [ContinuousLinearMap.lsmul_apply, ofRealCLM_apply, smul_eq_mul, mul_comm]

/-- The vertical derivative of the `J`-normal exponential of `ℝ ⊂ ℂ` along the zero section is
`I`: the unit tangent vector of the real line is sent to the unit normal vector `I`. -/
example (x : ℝ) :
    mfderiv 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℂ) (mulI.normalExp (ofRealCLM : ℝ → ℂ))
        (zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) (M := ℝ)) x)
        ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℝ)) x).symm (0, 1)) = I := by
  rw [ContMDiffAlmostComplexStructure.mfderiv_normalExp_zeroSection_apply _ _ le_top
    (k := ⊤) ofRealCLM.contMDiff le_top]
  rw [map_zero, zero_add]
  simp only [mulI, ContinuousLinearMap.mfderiv_eq,
    ContMDiffAlmostComplexStructure.const_toEndomorphism_apply]
  -- As above, `erw` sees through the `TangentSpace` synonym.
  erw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  exact (congrArg (I * ·) ofReal_one).trans (mul_one I)

end TauCeti.Examples.TotallyRealTube
