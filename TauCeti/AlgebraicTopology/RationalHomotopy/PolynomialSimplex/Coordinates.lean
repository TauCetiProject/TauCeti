/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Polynomial barycentric coordinates

The degree-zero coordinate algebra of an n-simplex is the polynomial algebra on its last
n barycentric coordinates. The first coordinate is one minus their sum. The universal
property below includes all n+1 coordinates, with their sum-one relation. This is the
coefficient algebra for polynomial differential forms on simplices; differential forms
and their simplicial structure are not constructed here.

This implements the degree-zero presentation in Hess, Definition 1.19, by eliminating the
zeroth coordinate using the sum-one relation.

## References

* K. Hess, *Rational homotopy theory: a brief introduction*, Definition 1.19.
-/

public section

namespace TauCeti.PolynomialSimplex

open scoped BigOperators

variable (K : Type*) [CommRing K] (n : ℕ)

/-- Barycentric coordinates after eliminating the zeroth coordinate using the sum relation. -/
noncomputable def coordinate (i : Fin (n + 1)) : MvPolynomial (Fin n) K :=
  Fin.cases (1 - ∑ j : Fin n, MvPolynomial.X j) MvPolynomial.X i

/-- The zeroth barycentric coordinate is one minus the sum of the independent coordinates. -/
@[simp]
theorem coordinate_zero :
    coordinate K n 0 = 1 - ∑ j : Fin n, MvPolynomial.X j := by
  simp [coordinate]

/-- The positive barycentric coordinates are the independent polynomial variables. -/
@[simp]
theorem coordinate_succ (j : Fin n) : coordinate K n j.succ = MvPolynomial.X j := by
  simp [coordinate]

/-- Barycentric coordinates sum to one. -/
@[simp]
theorem sum_coordinate : ∑ i : Fin (n + 1), coordinate K n i = 1 := by
  rw [Fin.sum_univ_succ, coordinate_zero]
  simp only [coordinate_succ]
  exact sub_add_cancel _ _

variable {K n} {B : Type*} [CommSemiring B] [Algebra K B]

/-- Evaluate the independent coordinates at the positive entries of a barycentric family. -/
noncomputable def lift (b : Fin (n + 1) → B) : MvPolynomial (Fin n) K →ₐ[K] B :=
  MvPolynomial.aeval fun j ↦ b j.succ

/-- The lift evaluates each independent variable without a sum-one hypothesis. -/
@[simp]
theorem lift_X (b : Fin (n + 1) → B) (j : Fin n) :
    lift (K := K) b (MvPolynomial.X j) = b j.succ := by
  simp [lift]

/-- A family summing to one is the image of every barycentric coordinate under its lift. -/
@[simp]
theorem lift_coordinate (b : Fin (n + 1) → B) (hb : ∑ i, b i = 1) (i : Fin (n + 1)) :
    lift b (coordinate K n i) = b i := by
  let : CommRing B := (algebraMap K B).commSemiringToCommRing
  have hzero : 1 - ∑ j : Fin n, b j.succ = b 0 := by
    rw [Fin.sum_univ_succ] at hb
    exact sub_eq_iff_eq_add.mpr hb.symm
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa [map_sub, map_sum] using hzero
  · simp

/-- Algebra maps agreeing on all barycentric coordinates are equal. -/
theorem algHom_ext_coordinate {f g : MvPolynomial (Fin n) K →ₐ[K] B}
    (h : ∀ i, f (coordinate K n i) = g (coordinate K n i)) : f = g := by
  ext j
  simpa using h j.succ

/-- Any family summing to one uniquely specifies an algebra map on all barycentric coordinates. -/
theorem existsUnique_map_coordinate (b : Fin (n + 1) → B) (hb : ∑ i, b i = 1) :
    ∃! f : MvPolynomial (Fin n) K →ₐ[K] B, ∀ i, f (coordinate K n i) = b i := by
  refine ⟨lift b, lift_coordinate b hb, ?_⟩
  intro g hg
  exact algHom_ext_coordinate fun i ↦ (hg i).trans (lift_coordinate b hb i).symm

end TauCeti.PolynomialSimplex
