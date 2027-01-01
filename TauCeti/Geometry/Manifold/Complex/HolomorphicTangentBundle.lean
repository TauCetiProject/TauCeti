/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars

/-!
# The almost complex structure on the holomorphic tangent bundle

Let `M` be a complex manifold. The fibrewise identification `TangentSpace.complexToRealEquiv` of
its holomorphic tangent bundle with the tangent bundle of the underlying real manifold is complex
linear, when multiplication by `i` on the real tangent bundle is the almost complex structure of
`M` (`TangentSpace.complexToRealEquiv_I_smul`,
`TangentSpace.complexToRealEquiv_symm_ofComplexManifold`). That it is a smooth isomorphism of real
vector bundles is in `TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars`.
-/

public section

open Bundle
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TangentSpace

open TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Multiplication by `i` on the holomorphic tangent bundle is the almost complex structure of the
underlying real manifold. -/
theorem complexToRealEquiv_I_smul (x : M) (v : TangentSpace 𝓘(ℂ, E) x) :
    complexToRealEquiv x (Complex.I • v) = ofComplexManifold E M x (complexToRealEquiv x v) := by
  rw [complexToRealEquiv_apply, complexToRealEquiv_apply, map_smul]
  -- The model identifications `tangentSpaceCastModel` are the identity of `E` by definition.
  exact (ofComplexManifold_apply_tangentSpace (E := E) x _).symm

/-- The almost complex structure of a complex manifold is multiplication by `i` on the holomorphic
tangent bundle. -/
theorem complexToRealEquiv_symm_ofComplexManifold (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    (complexToRealEquiv x).symm (ofComplexManifold E M x v) =
      Complex.I • (complexToRealEquiv x).symm v := by
  rw [ContinuousLinearEquiv.symm_apply_eq, complexToRealEquiv_I_smul,
    ContinuousLinearEquiv.apply_symm_apply]

end TangentSpace
