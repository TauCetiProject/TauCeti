/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CharDensity.Basic
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Densities on real vector spaces

A `Density V m` is a real-valued function on `m`-tuples transforming by the absolute
value of the determinant of an ambient linear endomorphism. In geometric applications,
`m` is the dimension of `V`: these are signed top-dimensional densities, with no chosen
orientation. This is the linear fibre used for orientation-free integration and density-valued
test sections.

Densities are the functions `TauCeti.CharDensity χ V m` for the character `χ = |·|` of the
determinant. Their vector space structure, their coordinate in a basis
(`Module.Basis.charDensityEquiv`) and their transport along linear equivalences
(`LinearEquiv.mapCharDensity`) are those of `TauCeti.LinearAlgebra.CharDensity.Basic`. This file
states the transformation law with the absolute value written out.

The construction adapts Li Xuanji’s implementation in Tau Ceti PR #22145.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16,
  Densities.
-/

public section

namespace TauCeti

@[simp]
theorem absHom_apply {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] (x : R) :
    absHom x = |x| := rfl

/-- A top-dimensional density, expressed on `m`-tuples by the absolute determinant
transformation law. The top-dimensional case has `m = Module.finrank ℝ V`. Values may
be negative; positivity is not part of the carrier. -/
abbrev Density (V : Type*) [AddCommGroup V] [Module ℝ V] (m : ℕ) :=
  CharDensity absHom V m

namespace Density

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- The density transformation law in function-coercion notation. -/
theorem comp_apply (μ : Density V m) (T : V →ₗ[ℝ] V) (v : Fin m → V) :
    μ (T ∘ v) = |LinearMap.det T| * μ v :=
  CharDensity.comp_apply μ T v

/-- A density evaluated on an arbitrary tuple is its value on a basis multiplied by
the absolute determinant of that tuple. -/
theorem apply_eq_abs_det_mul (μ : Density V m) (b : Module.Basis (Fin m) ℝ V)
    (v : Fin m → V) : μ v = |b.det v| * μ b :=
  μ.apply_eq_char_det_mul b v

end Density

end TauCeti
