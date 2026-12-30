/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# Continuity of the values of characters over a splitting algebra

Let `T = Spec H` be an affine group over `k` which becomes diagonalizable over `L`, and let `X` be
the group of its characters over `L`. Assume that `L` has no zero divisors and that `L ⊗[k] H` is
torsion-free over `L`. Then the points of `T` with values in an `L`-algebra `A` correspond to the
homomorphisms `X →* Aˣ` (`TauCeti.MultiplicativeType.splitPointsMulEquiv`). This file shows that the
value of a character at a point depends continuously on the point.

## Main results

* `TauCeti.MultiplicativeType.continuous_splitPointsMulEquiv_apply`: the value of a character at a
  point is continuous in the point.
-/

public section

open TensorProduct WithConv
open scoped TauCeti.PointTopology

namespace TauCeti.MultiplicativeType

variable {k L H : Type*} [CommSemiring k] [CommRing L] [NoZeroDivisors L] [Algebra k L]
  [CommSemiring H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
  (A : Type*) [CommSemiring A] [Algebra L A] [Algebra k A] [IsScalarTower k L A]
  (hsplit : SplitsOver k L H)

/-- The homomorphism attached to a point `b` sends a character over `L` to its value at the point of
the scalar extension `L ⊗[k] H` given by `b`. -/
theorem splitPointsMulEquiv_apply (b : WithConv (H →ₐ[k] A)) (χ : CharacterGroup k L H) :
    splitPointsMulEquiv A hsplit b χ =
      χ.characterValue A (AlgHom.baseChangePointsMulEquiv (K := L) b) :=
  Units.ext <| by
    rw [val_splitPointsMulEquiv_apply, GroupLike.val_characterValue,
      AlgHom.baseChangePointsMulEquiv_apply_ofConv]

/-- The value at a character over `L` of the homomorphism attached to a point is continuous in the
point. -/
theorem continuous_splitPointsMulEquiv_apply [TopologicalSpace A] [IsTopologicalSemiring A]
    (χ : CharacterGroup k L H) :
    Continuous fun b : WithConv (H →ₐ[k] A) ↦ splitPointsMulEquiv A hsplit b χ := by
  simp only [splitPointsMulEquiv_apply, ← PointTopology.baseChangePointsContinuousMulEquiv_apply]
  exact (χ.continuous_characterValue).comp
    (PointTopology.baseChangePointsContinuousMulEquiv (K := L)).continuous

end TauCeti.MultiplicativeType
