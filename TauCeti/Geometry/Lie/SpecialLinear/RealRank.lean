/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealRank
public import TauCeti.Geometry.Lie.SpecialLinear.Basic
import Mathlib.Algebra.Lie.Semisimple.Lemmas
import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Killing
import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.RealRank

/-!
# The real rank of the real special linear group

The Lie algebra of `SL_n(ℝ)` is semisimple, being the algebra `𝔰𝔩_n(ℝ)` of trace-zero matrices, and
the real rank of `SL_{r+1}(ℝ)` is `r`. In particular `SL_{r+1}(ℝ)` has higher rank exactly when
`2 ≤ r`.

## Main results

* `TauCeti.Lie.isSemisimple_leftInvariantDerivation_specialLinearGroup`: the Lie algebra of
  `SL_n(ℝ)` is semisimple.
* `TauCeti.Lie.groupRealRank_specialLinearGroup`: the real rank of `SL_{r+1}(ℝ)` is `r`.
* `TauCeti.Lie.isHigherRank_specialLinearGroup_iff`: `SL_{r+1}(ℝ)` has higher rank exactly when
  `2 ≤ r`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4, and Appendix C.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear Matrix
open Matrix.SpecialLinearGroup (Model realLieAlgebraLieEquiv)
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The Lie algebra of `SL_n(ℝ)` is semisimple. -/
instance isSemisimple_leftInvariantDerivation_specialLinearGroup :
    IsSemisimple ℝ (LeftInvariantDerivation 𝓘(ℝ, Model n ℝ) (SpecialLinearGroup n ℝ)) :=
  have : IsKilling ℝ (sl n ℝ) :=
    (isCartanInvolution_cartanInvolution (n := n) (K := ℝ)).isKilling
  have := (realLieAlgebraLieEquiv n).symm.isKilling
  inferInstance

/-- **The real rank of `SL_{r+1}(ℝ)` is `r`.** -/
@[simp]
theorem groupRealRank_specialLinearGroup (r : ℕ) :
    groupRealRank 𝓘(ℝ, Model (Fin (r + 1)) ℝ) (SpecialLinearGroup (Fin (r + 1)) ℝ) = r := by
  rw [groupRealRank_def, realRank_congr (realLieAlgebraLieEquiv _),
    realRank_sl r]

/-- `SL_{r+1}(ℝ)` has higher rank exactly when `2 ≤ r`. -/
theorem isHigherRank_specialLinearGroup_iff (r : ℕ) :
    IsHigherRank 𝓘(ℝ, Model (Fin (r + 1)) ℝ) (SpecialLinearGroup (Fin (r + 1)) ℝ) ↔ 2 ≤ r := by
  rw [isHigherRank_iff, groupRealRank_specialLinearGroup]

end TauCeti.Lie
