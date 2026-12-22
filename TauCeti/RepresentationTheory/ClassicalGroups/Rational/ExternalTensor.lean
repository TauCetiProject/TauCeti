/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.Tensor.External

/-!
# Polynomiality of the factors of an external tensor product

In an external tensor product, restricting to one group makes the action on the other tensor
factor trivial. When the acting factor is polynomial and the other carrier is finite-dimensional,
the resulting action is polynomial. These facts allow unitary restriction to detect equivalence
for such representations of a pair of complex general linear groups.
-/

public section

open Representation TauCeti.Matrix.GeneralLinearGroup

namespace TauCeti

namespace IsPolynomialRep

variable {n : ℕ} {G V W : Type*} [Monoid G] [AddCommMonoid V] [Module ℂ V]
  [AddCommMonoid W] [Module ℂ W]

/-- The first factor of an external tensor product acts polynomially if its representation is
polynomial and the second carrier is finite-dimensional. -/
theorem externalTensor_comp_inl {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsPolynomialRep ρ) (σ : Representation ℂ G W) [Module.Finite ℂ W] :
    IsPolynomialRep ((ρ.externalTensor σ).comp (MonoidHom.inl (GL (Fin n) ℂ) G)) := by
  rw [Representation.externalTensor_comp_inl]
  exact hρ.tprod (isPolynomialRep_trivial n W)

/-- The second factor of an external tensor product acts polynomially if its representation is
polynomial and the first carrier is finite-dimensional. -/
theorem externalTensor_comp_inr {σ : Representation ℂ (GL (Fin n) ℂ) W}
    (hσ : IsPolynomialRep σ) (ρ : Representation ℂ G V) [Module.Finite ℂ V] :
    IsPolynomialRep ((ρ.externalTensor σ).comp (MonoidHom.inr G (GL (Fin n) ℂ))) := by
  rw [Representation.externalTensor_comp_inr]
  exact (isPolynomialRep_trivial n V).tprod hσ

end IsPolynomialRep

end TauCeti
