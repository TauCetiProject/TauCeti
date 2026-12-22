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

* `Matrix.SpecialLinearGroup.isSemisimple_leftInvariantDerivation`: the Lie algebra of `SL_n(ℝ)` is
  semisimple.
* `Matrix.SpecialLinearGroup.groupRealRank_eq`: the real rank of `SL_{r+1}(ℝ)` is `r`.
* `Matrix.SpecialLinearGroup.isHigherRank_iff`: `SL_{r+1}(ℝ)` has higher rank exactly when `2 ≤ r`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4, and Appendix C.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Matrix.SpecialLinearGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The Lie algebra of `SL_n(ℝ)` is `𝔰𝔩_n(ℝ)`, without the restriction of scalars that
`Matrix.SpecialLinearGroup.lieAlgebraLieEquiv` needs over a general `RCLike` field. -/
private noncomputable def realLieEquiv :
    LeftInvariantDerivation 𝓘(ℝ, Model n ℝ) (SpecialLinearGroup n ℝ) ≃ₗ⁅ℝ⁆ sl n ℝ :=
  (lieAlgebraLieEquiv n ℝ).trans
    ((LieEquiv.ofInjective _ ((sl n ℝ).restrictScalarsIncl_injective ℝ)).trans
      (LieEquiv.ofEq _ _ <| congrArg _ <| LieSubalgebra.ext _ _ fun x ↦
        (sl n ℝ).mem_range_restrictScalarsIncl ℝ x))

/-- The Lie algebra of `SL_n(ℝ)` is semisimple. -/
instance isSemisimple_leftInvariantDerivation :
    IsSemisimple ℝ (LeftInvariantDerivation 𝓘(ℝ, Model n ℝ) (SpecialLinearGroup n ℝ)) :=
  have : IsKilling ℝ (sl n ℝ) :=
    (isCartanInvolution_cartanInvolution (n := n) (K := ℝ)).isKilling
  have := (realLieEquiv n).symm.isKilling
  inferInstance

/-- **The real rank of `SL_{r+1}(ℝ)` is `r`.** -/
@[simp]
theorem groupRealRank_eq (r : ℕ) :
    groupRealRank 𝓘(ℝ, Model (Fin (r + 1)) ℝ) (SpecialLinearGroup (Fin (r + 1)) ℝ) = r :=
  (realRank_congr (realLieEquiv _)).trans (realRank_sl r)

/-- `SL_{r+1}(ℝ)` has higher rank exactly when `2 ≤ r`. -/
theorem isHigherRank_iff (r : ℕ) :
    IsHigherRank 𝓘(ℝ, Model (Fin (r + 1)) ℝ) (SpecialLinearGroup (Fin (r + 1)) ℝ) ↔ 2 ≤ r := by
  rw [TauCeti.Lie.isHigherRank_iff, groupRealRank_eq]

end Matrix.SpecialLinearGroup
