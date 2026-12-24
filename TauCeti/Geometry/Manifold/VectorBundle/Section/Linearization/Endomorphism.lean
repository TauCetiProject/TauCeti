/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The linearization of a field of tangent endomorphisms in a chart

A field `η` of endomorphisms of the tangent spaces of a manifold `X` is a section of the bundle
`End(TX)`. This file identifies its linearization `TauCeti.sectionLinearization` at a point `p` with
the derivative at the chart centre of `η` read in the chart at `p`
(`TauCeti.sectionLinearization_endomorphism_eq_fderiv_inCoordinates`). The preferred trivialization
of `End(TX)` at `p` is the identity over `p` itself
(`TauCeti.Manifold.symmL_trivializationAt_endomorphism_self`), so no coordinate change appears.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 V H X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 V H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

/-- In the preferred trivialization of `End(TX)` at `p`, an endomorphism of the tangent space at `p`
itself is its own coordinate expression. -/
theorem Manifold.symmL_trivializationAt_endomorphism_self (p : X) (L : V →L[𝕜] V) :
    (trivializationAt (V →L[𝕜] V)
      (fun y : X ↦ TangentSpace I y →L[𝕜] TangentSpace I y) p).symmL 𝕜 p L = L := by
  have hp := FiberBundle.mem_baseSet_trivializationAt (V →L[𝕜] V)
    (fun y : X ↦ TangentSpace I y →L[𝕜] TangentSpace I y) p
  have hL : (trivializationAt (V →L[𝕜] V)
      (fun y : X ↦ TangentSpace I y →L[𝕜] TangentSpace I y) p).continuousLinearMapAt 𝕜 p L =
        L := by
    refine (Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hp L).trans ?_
    rw [hom_trivializationAt_apply]
    ext v
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    exact (Manifold.continuousLinearMapAt_trivializationAt_self p _).trans
      (congrArg L (Manifold.symmL_trivializationAt_self p v))
  exact (congrArg _ hL.symm).trans (Trivialization.symmL_continuousLinearMapAt (R := 𝕜) _ hp L)

/-- The linearization at `p` of a field `η` of tangent endomorphisms is the derivative at the chart
centre of `η` read in the chart at `p`. -/
theorem sectionLinearization_endomorphism_eq_fderiv_inCoordinates [I.Boundaryless]
    (η : (y : X) → TangentSpace I y →L[𝕜] TangentSpace I y) (p : X) (w : TangentSpace I p) :
    sectionLinearization (F := V →L[𝕜] V)
        (E := fun y : X ↦ TangentSpace I y →L[𝕜] TangentSpace I y) I id η p w =
      fderiv 𝕜 (fun z : V ↦ ContinuousLinearMap.inCoordinates V (TangentSpace I) V (TangentSpace I)
        p ((extChartAt I p).symm z) p ((extChartAt I p).symm z) (η ((extChartAt I p).symm z)))
        (extChartAt I p p) w := by
  rw [sectionLinearization_def, ContinuousLinearMap.comp_apply,
    mvfderiv_eq_fderiv_comp_extChartAt_symm]
  exact Manifold.symmL_trivializationAt_endomorphism_self (I := I) p _

end TauCeti
