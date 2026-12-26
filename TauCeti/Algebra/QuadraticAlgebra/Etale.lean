/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module
public import Mathlib.RingTheory.QuadraticAlgebra
public import TauCeti.RingTheory.Etale.Discriminant
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension

/-!
# Quadratic étale algebras

A quadratic algebra `QuadraticAlgebra R a b` over a commutative ring is étale if and only if its
discriminant `b ^ 2 + 4 * a` is a unit, including in characteristic two. This is the
finite-free discriminant criterion for the basis `1, ω`. Over a field the condition is that the
discriminant is nonzero.

When two is invertible, every étale algebra that is free of rank two over its base is obtained by
adjoining a square root of a unit (`IsUnit.exists_algEquiv_quadraticAlgebra_zero`).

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

end QuadraticAlgebra

/-- When two is invertible, every étale algebra that is free of rank two over its base is obtained
by adjoining a square root of a unit. -/
theorem IsUnit.exists_algEquiv_quadraticAlgebra_zero
    {R A : Type*} [CommRing R] [StrongRankCondition R] [CommRing A] [Algebra R A]
    [Algebra.IsQuadraticExtension R A] [Algebra.Etale R A] (h₂ : IsUnit (2 : R)) :
    ∃ d : Rˣ, Nonempty (A ≃ₐ[R] QuadraticAlgebra R (d : R) 0) := by
  obtain ⟨a, b, ⟨e⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := R) (A := A)
  have hd := QuadraticAlgebra.etale_iff_isUnit_discr.mp (Algebra.Etale.of_equiv e)
  let := h₂.invertible
  refine ⟨hd.unit, ?_⟩
  rw [hd.unit_spec]
  exact ⟨e.trans (QuadraticAlgebra.algEquivDiscrZero a b)⟩
