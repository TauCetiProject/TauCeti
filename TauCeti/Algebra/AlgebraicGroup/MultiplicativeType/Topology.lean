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
value of a character at a point depends continuously on the point, and that, for a T1 topological
ring of coefficients, the characters embed the points as a closed subspace of a product.

## Main results

* `TauCeti.MultiplicativeType.continuous_splitPointsMulEquiv_apply`: the value of a character at a
  point is continuous in the point.
* `TauCeti.MultiplicativeType.isClosedEmbedding_splitPointsMulEquiv`: for a T1 topological
  ring of coefficients, the values of all the characters embed the points as a closed subspace of a
  product.
-/

public section

open TensorProduct Topology WithConv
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

/-- The values of all the characters over `L` embed the points with values in a T1 ring `B` as a
closed subspace of the product of copies of `B` indexed by the characters. -/
theorem isClosedEmbedding_splitPointsMulEquiv (B : Type*) [CommRing B] [Algebra L B] [Algebra k B]
    [IsScalarTower k L B] [TopologicalSpace B] [IsTopologicalSemiring B] [T1Space B] :
    IsClosedEmbedding fun (b : WithConv (H →ₐ[k] B)) (χ : CharacterGroup k L H) ↦
      (splitPointsMulEquiv B hsplit b χ : B) := by
  have h : Algebra.adjoin L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤ :=
    Algebra.toSubmodule_eq_top.1 (top_le_iff.1 (hsplit.symm.trans_le (Algebra.span_le_adjoin _ _)))
  convert (PointTopology.isClosedEmbedding_eval_generators (R := B) h).comp
    (PointTopology.isHomeomorph_ofConv.isClosedEmbedding.comp
      (PointTopology.baseChangePointsContinuousMulEquiv (k := k) (K := L) (A := H)
        (R := B)).toHomeomorph.isClosedEmbedding) using 3
  rw [val_splitPointsMulEquiv_apply, ← AlgHom.baseChangePointsMulEquiv_apply_ofConv,
    ← PointTopology.baseChangePointsContinuousMulEquiv_apply]
  simp only [ContinuousMulEquiv.toHomeomorph_eq_ofClass, Homeomorph.coe_ofClass,
    Function.comp_apply]

end TauCeti.MultiplicativeType
