/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TotalMonoidAlgebra.Basic

/-!
# Convolution on module-valued formal series

With finite decompositions of exponents, a scalar series acts by convolution on arbitrary
families of module coefficients. For instance, coefficients of expansions of modular forms
can lie in a line over the base ring without a chosen generator.

* `TotalAddMonoidAlgebra.convolution` acts on the ordinary function space `P → N`.
* `TotalAddMonoidAlgebra.convolutionModule` packages this as a module over `R⟦P⟧`.
  Install it locally to use scalar notation. A global instance would overlap with the
  pointwise action on functions when `N` already carries an action of `R⟦P⟧`.
-/

public section

open Finset

namespace TotalAddMonoidAlgebra

variable {R P N : Type*} [Semiring R] [AddCommMonoid N]

section Add

variable [Add P] [HasAntidiagonal P]

/-- Convolution of a scalar series with a coefficient family under a scalar action. -/
def convolution [SMul R N] (x : R⟦P⟧) (f : P → N) (p : P) : N :=
  ∑ a ∈ antidiagonal p, x.coeff a.1 • f a.2

theorem convolution_apply [SMul R N] (x : R⟦P⟧) (f : P → N) (p : P) :
    convolution x f p = ∑ a ∈ antidiagonal p, x.coeff a.1 • f a.2 := (rfl)

/-- With scalar coefficients, the action is multiplication of series. -/
@[simp]
theorem convolution_coeff (x y : R⟦P⟧) : convolution x y.coeff = (x * y).coeff := by
  funext p
  simp [convolution_apply, coeff_mul]

@[simp]
theorem zero_convolution [SMulWithZero R N] (f : P → N) : convolution (0 : R⟦P⟧) f = 0 := by
  ext; simp [convolution_apply]

@[simp]
theorem convolution_zero [SMulZeroClass R N] (x : R⟦P⟧) : convolution x (0 : P → N) = 0 := by
  ext; simp [convolution_apply]

theorem add_convolution [Module R N] (x y : R⟦P⟧) (f : P → N) :
    convolution (x + y) f = convolution x f + convolution y f := by
  ext; simp [convolution_apply, add_smul, sum_add_distrib]

theorem convolution_add [DistribSMul R N] (x : R⟦P⟧) (f g : P → N) :
    convolution x (f + g) = convolution x f + convolution x g := by
  ext; simp [convolution_apply, smul_add, sum_add_distrib]

end Add

/-- Associativity with a module-valued last factor. -/
theorem mul_convolution [Module R N] [AddSemigroup P] [HasAntidiagonal P]
    (x y : R⟦P⟧) (f : P → N) :
    convolution (x * y) f = convolution x (convolution y f) := by
  -- Adapted from Mathlib's TotalMonoidAlgebra.nonUnitalSemiring
  -- (Algebra/TotalMonoidAlgebra/Defs.lean, 3b556f815b813d7d43e156c4ffc2c07abb413ce0).
  -- Reassociate the decompositions (a + b) + c into a + (b + c).
  funext p
  simp_rw [convolution_apply, coeff_mul, sum_smul, smul_sum, sum_sigma']
  refine sum_bij (fun i _ ↦ ⟨(i.snd.1, i.snd.2 + i.fst.2), (i.snd.2, i.fst.2)⟩) ?_ ?_ ?_ ?_
  all_goals intros; simp_all
  all_goals grind [mul_smul]

/-- A series concentrated in degree zero acts coefficientwise. -/
@[simp]
theorem single_zero_convolution [SMulWithZero R N] [AddZeroClass P] [HasAntidiagonal P]
    [DecidableEq P] (r : R) (f : P → N) : convolution (single 0 r) f = r • f := by
  funext p
  rw [convolution_apply, sum_eq_single_of_mem (0, p) (by simp)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have ha : a ≠ 0 := by
      rintro rfl
      simp_all
    simp [ha]

@[simp]
theorem one_convolution [MulActionWithZero R N] [AddZeroClass P] [HasAntidiagonal P]
    [DecidableEq P] (f : P → N) : convolution (1 : R⟦P⟧) f = f := by
  simp [one_def]

variable [Module R N] [AddMonoid P] [HasAntidiagonal P] [DecidableEq P]

variable (R P N) in
/-- The module of formal series with coefficients in `N`. Use
`letI := TotalAddMonoidAlgebra.convolutionModule R P N` to act by scalar series. -/
@[instance_reducible]
def convolutionModule : Module R⟦P⟧ (P → N) where
  smul := convolution
  one_smul := one_convolution
  mul_smul := mul_convolution
  smul_zero := convolution_zero
  smul_add := convolution_add
  add_smul := add_convolution
  zero_smul := zero_convolution

theorem convolutionModule_smul (x : R⟦P⟧) (f : P → N) :
    letI := convolutionModule R P N
    x • f = convolution x f := (rfl)

end TotalAddMonoidAlgebra
