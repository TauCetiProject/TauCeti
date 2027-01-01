/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Module.Projective
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.PrescribedValues
import TauCeti.Algebra.MonoidAlgebra.CharEval.Pairing

/-!
# Point separation for a split torus

Characters with values in a domain with infinitely many units distinguish
the elements of a free abelian group. Artin's independence of characters then
distinguishes elements of the group algebra, including in positive characteristic.
-/

public section

/-- A regular function on a split torus is determined by its points over any
faithful algebra that is a domain with infinitely many units. The lattice can
have arbitrary rank. -/
theorem MonoidAlgebra.eq_of_forall_algHom_apply_eq_of_projective
    {R A X : Type*} [CommSemiring R] [CommRing A] [IsDomain A] [Infinite Aˣ]
    [Algebra R A] [FaithfulSMul R A] [AddCommGroup X] [Module.Projective ℤ X]
    {a b : MonoidAlgebra R (Multiplicative X)}
    (h : ∀ φ : MonoidAlgebra R (Multiplicative X) →ₐ[R] A, φ a = φ b) : a = b := by
  refine MonoidAlgebra.eq_of_forall_algHom_apply_eq (A := A) (fun x y hxy ↦ ?_) h
  have : Module.Projective ℤ (Additive (Multiplicative X)) :=
    .of_equiv' (AddEquiv.additiveMultiplicative X).symm.toIntLinearEquiv
  refine div_eq_one.mp
    (TauCeti.DiagonalizableGroup.eq_one_of_forall_monoidHom_units_apply_eq_one (K := A)
      fun χ ↦ ?_)
  rw [map_div, div_eq_one]
  exact Units.ext (hxy ((Units.coeHom A).comp χ))
