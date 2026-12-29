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

Schemes regarded as algebraic stacks: affine space over a regular scheme is regular, the node
`Spec R[x,y]/(xy)` is reduced for `R` reduced and not regular for `R` a domain, and the spectrum of
the dual numbers `R[ε]` is not reduced unless `R` is trivial. In particular, over a field `k`, the
stack of `𝔸ⁿ_k` is regular, that of `k[x,y]/(xy)` is reduced and not regular, and that of `k[ε]` is
not reduced.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- Finite-dimensional affine space over a regular scheme, for instance over a field, is a regular
stack. -/
theorem isRegularStack_ofScheme_affineSpace (n : Type u) [Finite n] (S : Scheme.{u})
    [IsRegular S] : IsRegularStack (StackInGroupoids.ofScheme 𝔸(n; S)).toSchPseudofunctor :=
  isRegularStack_ofScheme_iff.2 (.of_smooth (𝔸(n; S) ↘ S))

variable (R : Type u) [CommRing R]

/-- The smoothings `Spec R[x,y]/(xy - a)` of the node over a reduced ring `R` are reduced stacks. -/
theorem isReducedStack_ofScheme_node [_root_.IsReduced R] (a : R) :
    IsReducedStack
      (StackInGroupoids.ofScheme (Spec (.of (NodeAlgebra R a)))).toSchPseudofunctor :=
  isReducedStack_ofScheme_iff.2 ((affine_isReduced_iff _).2 (NodeAlgebra.isReduced a))

/-- The node `Spec R[x,y]/(xy)` over a domain `R` is not a regular stack: a regular ring is
integrally closed in its total ring of fractions. -/
theorem not_isRegularStack_ofScheme_node [IsDomain R] :
    ¬ IsRegularStack
      (StackInGroupoids.ofScheme (Spec (.of (NodeAlgebra R (0 : R))))).toSchPseudofunctor := by
  intro h
  have : IsRegularRing (NodeAlgebra R (0 : R)) :=
    (isRegular_Spec_iff _).1 (isRegularStack_ofScheme_iff.1 h)
  exact NodeAlgebra.not_isIntegrallyClosed R (IsRegularRing.isIntegrallyClosed _)

/-- The spectrum of the dual numbers over a nontrivial ring is not a reduced stack. -/
theorem not_isReducedStack_ofScheme_dualNumber [Nontrivial R] :
    ¬ IsReducedStack
      (StackInGroupoids.ofScheme (Spec (.of (DualNumber R)))).toSchPseudofunctor := by
  intro h
  have : _root_.IsReduced (DualNumber R) :=
    (affine_isReduced_iff _).1 (isReducedStack_ofScheme_iff.1 h)
  have h0 : (DualNumber.eps : DualNumber R) = 0 :=
    IsNilpotent.eq_zero ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  exact one_ne_zero ((DualNumber.snd_eps (R := R)).symm.trans (congrArg TrivSqZeroExt.snd h0))

/-- Affine space over a field is a regular stack. -/
example (n : Type u) [Finite n] (k : Type u) [Field k] :
    IsRegularStack (StackInGroupoids.ofScheme 𝔸(n; Spec (.of k))).toSchPseudofunctor :=
  isRegularStack_ofScheme_affineSpace n _

end TauCeti.AlgebraicGeometry
