/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.RingTheory.QuadraticAlgebra
public import TauCeti.RingTheory.Etale.Discriminant

/-!
# Quadratic étale algebras

A quadratic algebra `QuadraticAlgebra R a b` over a commutative ring is étale if and only if its
discriminant `b ^ 2 + 4 * a` is a unit, including in characteristic two. This is the
finite-free discriminant criterion for the basis `1, ω`. Over a field the condition is that the
discriminant is nonzero. When two is invertible in a nontrivial base ring, completing the
square presents every free quadratic étale algebra as `R[√d]` for a unit `d`.

## References

* [Stacks Project, Lemma 49.3.1](https://stacks.math.columbia.edu/tag/0BJF).
-/

public section

namespace QuadraticAlgebra

/-- A quadratic algebra over a commutative ring is étale if and only if its discriminant is a
unit. -/
theorem etale_iff_isUnit_discr {R : Type*} [CommRing R] {a b : R} :
    Algebra.Etale R (QuadraticAlgebra R a b) ↔ IsUnit (discr a b) := by
  rw [TauCeti.Algebra.etale_iff_isUnit_discr (basis a b), Algebra.discr_quadraticAlgebra]

/-- A quadratic algebra over a field with nonzero discriminant is étale. -/
theorem etale_of_discr_ne_zero {K : Type*} [Field K] {a b : K} (hd : discr a b ≠ 0) :
    Algebra.Etale K (QuadraticAlgebra K a b) :=
  etale_iff_isUnit_discr.mpr (isUnit_iff_ne_zero.mpr hd)

/-- In characteristic two every algebra defined by `y² + y = a` is étale. -/
instance etale_of_expChar_two {R : Type*} [CommRing R] [ExpChar R 2] (a : R) :
    Algebra.Etale R (QuadraticAlgebra R a 1) := by
  have : CharP R 2 := (expChar_prime_iff (R := R) Nat.prime_two).mp inferInstance
  have h4 : (4 : R) = 0 := by linear_combination 2 * (CharTwo.two_eq_zero (R := R))
  simp [etale_iff_isUnit_discr, discr_def, h4]

end QuadraticAlgebra

variable {K : Type*} [CommRing K] [StrongRankCondition K]
/-- When 2 is invertible, a free quadratic étale algebra is isomorphic to `K[√d]`
for some unit `d`. -/
lemma Algebra.IsQuadraticExtension.exists_unit_algEquiv_quadraticAlgebra_of_etale_of_invertible_two
    [Invertible (2 : K)]
    {A : Type*} [CommRing A] [Algebra K A] [Algebra.IsQuadraticExtension K A] [Algebra.Etale K A] :
    ∃ d : Kˣ, Nonempty (A ≃ₐ[K] QuadraticAlgebra K (d : K) 0) := by
  obtain ⟨a, b, ⟨e⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := K) (A := A)
  have hd := QuadraticAlgebra.etale_iff_isUnit_discr.mp (Algebra.Etale.of_equiv e)
  refine ⟨hd.unit, ?_⟩
  rw [hd.unit_spec]
  exact ⟨e.trans (QuadraticAlgebra.algEquivDiscrZero a b)⟩
