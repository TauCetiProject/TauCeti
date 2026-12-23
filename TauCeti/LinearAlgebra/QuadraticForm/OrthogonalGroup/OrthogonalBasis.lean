/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Orthogonal automorphisms in an orthogonal basis

In an orthogonal basis, the quadratic value of a vector is the sum of the squares of its
coordinates weighted by the values of the basis vectors, polarization against a basis vector
extracts its coordinate, and the reflection in that vector negates just that coordinate. The
entries of an orthogonal automorphism and its inverse satisfy the weighted transpose identity.
These formulas connect the reflection calculus with integrality of matrices over local fields.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms* (1963), §43.
-/

public section

namespace QuadraticMap

open Module TauCeti.QuadraticMap

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (Q : QuadraticForm R V) (b : Basis ι R V)

/-- The quadratic value of a vector in the coordinates of an orthogonal basis, as a sum over the
support of its coordinates. -/
theorem apply_eq_sum_support_repr_sq_mul (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (x : V) :
    Q x = ∑ i ∈ (b.repr x).support, b.repr x i ^ 2 * Q (b i) := by
  conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Q.map_sum_of_pairwise_isOrtho]
  · simp [QuadraticMap.map_smul, _root_.sq]
  · intro i _ j _ hij
    exact isOrtho_polarBilin.mp (by simp [(hb i j hij).polar_eq_zero])

/-- The quadratic value of a vector in the coordinates of a finite orthogonal basis. -/
theorem apply_eq_sum_repr_sq_mul [Fintype ι] (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (x : V) :
    Q x = ∑ i, b.repr x i ^ 2 * Q (b i) := by
  rw [apply_eq_sum_support_repr_sq_mul Q b hb]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
    simp [Finsupp.notMem_support_iff.mp hi]

/-- Polarization against a vector of an orthogonal basis extracts the corresponding coordinate.
The factor two uses the unhalved polarization. -/
theorem polar_basis_left (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (i : ι) (x : V) :
    polar Q (b i) x = (2 * Q (b i)) * b.repr x i := by
  classical
  have h : Q.polarBilin (b i) = (2 * Q (b i)) • b.coord i := by
    apply b.ext
    intro j
    by_cases hij : i = j
    · subst j
      simp [polar_self, two_mul]
    · simp [b.coord_apply, hb i j hij |>.polar_eq_zero, hij]
  exact LinearMap.congr_fun h x

/-- Reflection in a vector of an orthogonal basis subtracts twice its coordinate. -/
theorem reflection_basis_apply (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (i : ι) [Invertible (Q (b i))] (x : V) :
    reflection Q (b i) x = x - (2 * b.repr x i) • b i := by
  rw [TauCeti.QuadraticMap.reflection_apply, polar_basis_left Q b hb]
  congr 2
  calc
    ⅟(Q (b i)) * (2 * Q (b i) * b.repr x i) =
        (⅟(Q (b i)) * Q (b i)) * (2 * b.repr x i) := by ring
    _ = 2 * b.repr x i := by simp

/-- The entries of an orthogonal automorphism and its inverse are weighted transposes of one
another, with weights the quadratic values of the orthogonal basis vectors. -/
theorem basis_value_mul_repr_orthogonal_eq_basis_value_mul_repr_inv
    (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (g : orthogonalGroup Q) (i j : ι) :
    (2 * Q (b i)) * b.repr ((g : V ≃ₗ[R] V) (b j)) i =
      (2 * Q (b j)) * b.repr (((g⁻¹ : orthogonalGroup Q) : V ≃ₗ[R] V) (b i)) j := by
  rw [← polar_basis_left Q b hb, ← polar_basis_left Q b hb, polar_comm]
  have h := polar_apply_of_mem_orthogonalGroup g.property
    (((g⁻¹ : orthogonalGroup Q) : V ≃ₗ[R] V) (b i)) (b j)
  simpa [polar_comm] using h

end QuadraticMap
