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

/-- The trivial action of a complex general linear group on a finite-dimensional space is
polynomial: all its matrix entries are constant. -/
theorem isPolynomialRep_trivial (n : ℕ) (V : Type*) [AddCommMonoid V] [Module ℂ V]
    [Module.Finite ℂ V] : IsPolynomialRep (trivial ℂ (GL (Fin n) ℂ) V) := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let b := Module.finBasis ℂ V
  refine (isPolynomialRep_iff_forall_mem_polynomialFunctions b).mpr fun i j ↦ ?_
  refine mem_polynomialFunctions.mpr ⟨MvPolynomial.C (b.repr (b j) i), fun g ↦ ?_⟩
  simp [LinearMap.toMatrix_apply]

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
