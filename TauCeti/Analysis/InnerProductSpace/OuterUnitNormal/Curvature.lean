/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.OuterUnitNormal
public import TauCeti.Analysis.InnerProductSpace.Compression
public import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.InnerProductSpace.Trace.Projection

/-!
# Sum of the principal curvatures

At a smooth boundary point in finite dimensions, the trace of the derivative of the
outer unit normal on the tangent hyperplane is the sum of the principal curvatures.
Its expression in an orthonormal tangent frame gives the curvature term in the
Dirichlet boundary identity for the Hessian energy.

See P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Chapter 3.
-/

public section

open Submodule
open scoped InnerProductSpace

namespace Set

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The sum of the principal curvatures with respect to the outer unit normal. This is the
trace of the tangential derivative of the normal, without division by the boundary dimension.
It is intended for use at points of a `C²` boundary in finite dimensions. -/
noncomputable def sumPrincipalCurvatures (Ω : Set F) (x : F) : ℝ :=
  let T := (ℝ ∙ Ω.outerUnitNormal x)ᗮ
  LinearMap.trace ℝ T (T.orthogonalCompression
    (fderivWithin ℝ Ω.outerUnitNormal (frontier Ω) x).toLinearMap)

/-- The sum of principal curvatures as a trace on the tangent hyperplane. -/
theorem sumPrincipalCurvatures_def (Ω : Set F) (x : F) :
    Ω.sumPrincipalCurvatures x =
      let T := (ℝ ∙ Ω.outerUnitNormal x)ᗮ
      LinearMap.trace ℝ T (T.orthogonalCompression
        (fderivWithin ℝ Ω.outerUnitNormal (frontier Ω) x).toLinearMap) := (rfl)

/-- In any orthonormal tangent frame, the sum of the principal curvatures is the sum of
the diagonal entries of the second fundamental form. -/
theorem sumPrincipalCurvatures_eq_sum_inner (Ω : Set F) (x : F) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (ℝ ∙ Ω.outerUnitNormal x)ᗮ) :
    Ω.sumPrincipalCurvatures x =
      ∑ i, ⟪(b i : F), fderivWithin ℝ Ω.outerUnitNormal (frontier Ω) x (b i)⟫_ℝ := by
  simp only [sumPrincipalCurvatures_def, Submodule.orthogonalCompression_def]
  exact LinearMap.trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner _ _ b

end Set
