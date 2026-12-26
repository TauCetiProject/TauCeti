/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.MonoidAlgebra.Ideal

/-!
# Truncation by a monomial

Killing the monomial of exponent `x` leaves a basis of monomials indexed by the exponents
outside `x + M`. A multiplicative family vanishing at `x` defines an algebra map from this
quotient whose values on those basis vectors are the given family.
-/

public section

namespace AddMonoidAlgebra

variable (A : Type*) [CommRing A] {M : Type*} [AddCommMonoid M] (x : M)

/-- The monoid algebra modulo the monomial of exponent `x`. -/
abbrev Truncated := AddMonoidAlgebra A M ⧸ Ideal.span {of' A M x}

namespace Truncated

private theorem add_mem_translate (d m : M) (h : m ∈ {i : M | ∃ j, i = x + j}) :
    d + m ∈ {i : M | ∃ j, i = x + j} := by
  obtain ⟨j, rfl⟩ := h
  exact ⟨d + j, add_left_comm _ _ _⟩

/-- The monomials with exponents in `x + M` generate the principal monomial ideal of `x`. -/
theorem span_translate :
    Ideal.span (of' A M '' {i : M | ∃ j, i = x + j}) = Ideal.span {of' A M x} := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨of' A M j, by simp [of'_apply]⟩
  · exact Ideal.subset_span ⟨x, ⟨0, (add_zero _).symm⟩, rfl⟩

/-- The monomial basis of the quotient, indexed by exponents outside `x + M`. -/
noncomputable def quotientBasis :
    Module.Basis {i : M // ¬ ∃ j, i = x + j} A (Truncated A x) :=
  (quotientSpanOf'ImageBasis A (add_mem_translate x)).map
    (Ideal.quotientEquivAlgOfEq A (span_translate A x)).toLinearEquiv

/-- Each basis vector is represented by its coefficient-one monomial. -/
@[simp]
theorem quotientBasis_apply (i : {i : M // ¬ ∃ j, i = x + j}) :
    quotientBasis A x i = Ideal.Quotient.mk _ (of' A M i.val) :=
  congrArg (Ideal.quotientEquivAlgOfEq A (span_translate A x))
    (quotientSpanOf'ImageBasis_apply (add_mem_translate x) i)

-- Simplify before `of'_apply` rewrites the ideal in the quotient map.
/-- On surviving exponents, quotient coordinates are coefficients of any representative. -/
@[simp↓]
theorem quotientBasis_repr_mk (p : AddMonoidAlgebra A M) (i : {i : M // ¬ ∃ j, i = x + j}) :
    (quotientBasis A x).repr (Ideal.Quotient.mk _ p) i = p.coeff i :=
  quotientSpanOf'ImageBasis_repr_mk (add_mem_translate x) p i

variable {R : Type*} [CommRing R] [Algebra A R] (g : M → R) (g0 : g 0 = 1)
  (gadd : ∀ a b, g (a + b) = g a * g b) (gx : g x = 0)

/-- Evaluate the truncated monoid algebra on a multiplicative family vanishing at `x`. -/
noncomputable def lift : Truncated A x →ₐ[A] R :=
  Ideal.Quotient.liftₐ _ (AddMonoidAlgebra.lift A R M
    { toFun := fun i ↦ g i.toAdd
      map_one' := g0
      map_mul' := fun a b ↦ gadd a.toAdd b.toAdd }) <| by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, AddMonoidAlgebra.lift_of']
    exact mul_eq_zero_of_left gx _

/-- Evaluation on a single term multiplies its prescribed value by its coefficient. -/
@[simp↓]
theorem lift_mk_single (i : M) (a : A) :
    lift A x g g0 gadd gx (Ideal.Quotient.mk _ (single i a)) = a • g i :=
  AddMonoidAlgebra.lift_single _ _ _

/-- The evaluation sends every monomial to its prescribed value, including those killed
by the truncation. -/
@[simp↓]
theorem lift_mk_of' (i : M) :
    lift A x g g0 gadd gx (Ideal.Quotient.mk _ (of' A M i)) = g i :=
  AddMonoidAlgebra.lift_of' _ _

/-- Evaluation on the quotient basis recovers the family on the surviving exponents. -/
@[simp↓]
theorem lift_quotientBasis (i : {i : M // ¬ ∃ j, i = x + j}) :
    lift A x g g0 gadd gx (quotientBasis A x i) = g i := by
  rw [quotientBasis_apply, lift_mk_of']

end Truncated

end AddMonoidAlgebra
