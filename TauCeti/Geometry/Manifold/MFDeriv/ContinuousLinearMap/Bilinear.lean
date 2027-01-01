/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The product rule for a fixed bilinear map on a manifold

For a continuous bilinear map `B` and vector-valued maps `f` and `g` on a manifold which are
differentiable at a point, `d (B(f, g)) = B(df, g) + B(f, dg)` there
(`ContinuousLinearMap.mvfderiv_of_bilinear`). It is the case of a constant family of the product
rule `TauCeti.mvfderiv_clm_apply`.
-/

public section

open scoped Manifold

namespace ContinuousLinearMap

variable {𝕜 E H M F F' F'' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']

/-- The **product rule** for a fixed continuous bilinear map `B` applied to two vector-valued maps
on a manifold: `d (B(f, g)) = B(df, g) + B(f, dg)`. -/
theorem mvfderiv_of_bilinear (B : F →L[𝕜] F' →L[𝕜] F'') {f : M → F} {g : M → F'} {x : M}
    (hf : MDiffAt f x) (hg : MDiffAt g x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ B (f y) (g y)) x v =
      B (mvfderiv I f x v) (g x) + B (f x) (mvfderiv I g x v) := by
  have h := TauCeti.mvfderiv_clm_apply (B.mdifferentiableAt.comp x hf) hg v
  rwa [B.mvfderiv_comp_apply hf v] at h

end ContinuousLinearMap
