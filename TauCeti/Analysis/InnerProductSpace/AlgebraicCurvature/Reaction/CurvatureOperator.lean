/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Cone
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.ODE
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Sharp

/-!
# Reaction invariance of the cone of nonnegative curvature operators

Hamilton's theorem that nonnegative curvature operator is preserved by the Ricci flow rests, by
his maximum principle for systems, on the corresponding statement for the reaction ODE
`R' = Q(R)` on algebraic curvature tensors. On the operator side `Q(R) = 2 (R² + R#)`, and both
summands are nonnegative when `R` is: `R²` because `R` is symmetric, and the sharp product `R#` by
its expression in an eigenbasis of `R`
(`FourTensor.IsBivectorSymmetric.inner_curvatureEndomorphism_reactionTensor_nonneg`).
So `Q` maps the cone of nonnegative curvature operators into itself, which puts `Q(r)` in the
positive tangent cone at every point `r` of the cone, in every dimension.

## Main results

* `TauCeti.FourTensor.isReactionInvariant_nonnegCurvatureOperatorCone`: the cone of algebraic
  curvature tensors with nonnegative curvature operator is invariant under `R' = Q(R)`.

## References

* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, Section 2.
* C. Böhm and B. Wilking, *Manifolds with positive curvature operators are space forms*,
  Ann. of Math. 167 (2008), 1079–1097, Section 2.
-/

public section

open Module Set

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Hamilton's invariance of nonnegative curvature operator.** The cone of algebraic curvature
tensors with nonnegative curvature operator is invariant under the reaction ODE `R' = Q(R)`, in
every dimension. -/
theorem isReactionInvariant_nonnegCurvatureOperatorCone :
    IsReactionInvariant
      (Subtype.val '' (nonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V))) :=
  isReactionInvariant_of_forall_reactionTensor_mem fun s hs ↦
    mem_nonnegCurvatureOperatorCone.mpr
      ((mem_algebraicCurvatureSubmodule.mp s.property).isBivectorSymmetric
        |>.inner_curvatureEndomorphism_reactionTensor_nonneg
          (mem_nonnegCurvatureOperatorCone.mp hs))

end TauCeti.FourTensor
