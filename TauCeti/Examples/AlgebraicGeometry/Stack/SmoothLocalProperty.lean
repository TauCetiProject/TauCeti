/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.Stack.SmoothLocalProperty
public import TauCeti.RingTheory.Node.Basic
import TauCeti.RingTheory.Node.Normalization
import TauCeti.RingTheory.Node.Reduced

/-!
# Examples of reduced and regular stacks

Schemes regarded as algebraic stacks, over a field `k`: affine space is regular, the node
`Spec k[x,y]/(xy)` is reduced and not regular, and the spectrum of the dual numbers `k[ε]` is not
reduced.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable (k : Type u) [Field k]

/-- Affine space over a field is a regular stack. -/
theorem isRegularStack_ofScheme_affineSpace (n : Type u) [Finite n] :
    IsRegularStack (StackInGroupoids.ofScheme 𝔸(n; Spec (.of k))).toSchPseudofunctor :=
  isRegularStack_ofScheme_iff.2 (.of_smooth (𝔸(n; Spec (.of k)) ↘ Spec (.of k)))

/-- The node `Spec k[x,y]/(xy)` is a reduced stack. -/
theorem isReducedStack_ofScheme_node :
    IsReducedStack
      (StackInGroupoids.ofScheme (Spec (.of (NodeAlgebra k (0 : k))))).toSchPseudofunctor :=
  isReducedStack_ofScheme_iff.2 ((affine_isReduced_iff _).2 (NodeAlgebra.isReduced (0 : k)))

/-- The node `Spec k[x,y]/(xy)` is not a regular stack: a regular ring is integrally closed in its
total ring of fractions. -/
theorem not_isRegularStack_ofScheme_node :
    ¬ IsRegularStack
      (StackInGroupoids.ofScheme (Spec (.of (NodeAlgebra k (0 : k))))).toSchPseudofunctor := by
  intro h
  have : IsRegularRing (NodeAlgebra k (0 : k)) :=
    (isRegular_Spec_iff _).1 (isRegularStack_ofScheme_iff.1 h)
  exact NodeAlgebra.not_isIntegrallyClosed k (IsRegularRing.isIntegrallyClosed _)

/-- The spectrum of the dual numbers is not a reduced stack. -/
theorem not_isReducedStack_ofScheme_dualNumber :
    ¬ IsReducedStack
      (StackInGroupoids.ofScheme (Spec (.of (DualNumber k)))).toSchPseudofunctor := by
  intro h
  have : _root_.IsReduced (DualNumber k) :=
    (affine_isReduced_iff _).1 (isReducedStack_ofScheme_iff.1 h)
  have h0 : (DualNumber.eps : DualNumber k) = 0 :=
    IsNilpotent.eq_zero ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  exact one_ne_zero ((DualNumber.snd_eps (R := k)).symm.trans (congrArg TrivSqZeroExt.snd h0))

end TauCeti.AlgebraicGeometry
