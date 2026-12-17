/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.Tube
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean

/-!
# Regression examples: the `J`-normal tube of the real line in `ℂ`

For the inclusion of the real line into `ℂ`, with multiplication by `I` as almost complex
structure (`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold`) and the Euclidean metric,
the `J`-normal exponential sends the tangent vector `y` at `x` to `x + y I`, and its differential
at the zero section sends the vertical vector `1` to `I`. So the tube is normalized: the length of
a tangent vector of the real line is the distance travelled in the normal direction, which a
reparametrization of the fibres, such as `y ↦ 2 y`, would change.
-/

public section

open Complex Bundle TauCeti.SmoothAlmostComplexStructure
open scoped Manifold

namespace TauCeti.Examples.TotallyRealTube

/-- The `J`-normal exponential of `ℝ ⊂ ℂ` is `(x, y) ↦ x + y I`. -/
example (x y : ℝ) :
    ((ofComplexManifold ℂ ℂ).toContMDiff ⊤).normalExp (ofRealCLM : ℝ → ℂ)
      (⟨x, y⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) = x + y * I := by
  rw [ContMDiffAlmostComplexStructure.normalExp_apply, Manifold.riemannianExp_model_space,
    NormedSpace.fromTangentSpace_apply, toContMDiff_apply, ofComplexManifold_apply_tangentSpace,
    ContinuousLinearMap.mfderiv_eq]
  -- The tangent vectors of `ℝ` are real numbers only up to the `TangentSpace` synonym, which
  -- blocks the `simp` lemma for `ofRealCLM`; `exact` unfolds it.
  exact congrArg ((x : ℂ) + ·) (mul_comm I y)

/-- The vertical derivative of the `J`-normal exponential of `ℝ ⊂ ℂ` along the zero section is
`I`: the unit tangent vector of the real line is sent to the unit normal vector `I`. -/
example (x : ℝ) :
    mfderiv 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℂ)
        (((ofComplexManifold ℂ ℂ).toContMDiff ⊤).normalExp (ofRealCLM : ℝ → ℂ))
        (zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) (M := ℝ)) x)
        ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℝ)) x).symm (0, 1)) = I := by
  rw [ContMDiffAlmostComplexStructure.mfderiv_normalExp_zeroSection_apply _ _ le_top
    (k := ⊤) ofRealCLM.contMDiff le_top, map_zero, zero_add, toContMDiff_apply,
    ofComplexManifold_apply_tangentSpace, ContinuousLinearMap.mfderiv_eq]
  -- As above, `exact` sees through the `TangentSpace` synonym.
  exact (congrArg (I * ·) ofReal_one).trans (mul_one I)

end TauCeti.Examples.TotallyRealTube
