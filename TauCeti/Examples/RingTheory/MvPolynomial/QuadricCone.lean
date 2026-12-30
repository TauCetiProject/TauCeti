/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Rescale
public import Mathlib.Basic.Real.Basic

/-!
# Scalar choices in the Cox presentation of the quadric cone

For the cone with equation `xy = z²`, the polynomial presentation for a choice of unit
`a` sends the three base coordinates to `a u²`, `a v²` and `a u v`. An isomorphism over the
cone must preserve these images. We classify such isomorphisms up to existence, even
without imposing the parity grading. The argument applies to all quadratic monomials in
any nonempty family of variables.
-/

public section

namespace MvPolynomial

variable {σ R : Type*}

private theorem rescale_quadraticCoord [CommSemiring R] (a r : R) (i j : σ) :
    rescale (fun _ ↦ r) (C a * X i * X j) = C (a * r ^ 2) * X i * X j := by
  simp only [map_mul, algHom_C, rescale_X, pow_two, algebraMap_eq]
  simp only [mul_left_comm, mul_comm]

variable [Nonempty σ]

/-- An algebra map taking each quadratic coordinate with coefficient `a` to the
corresponding coordinate with coefficient `b` exists exactly when `b = a r²`.
Evaluate the image of a diagonal coordinate at the all-ones point for necessity. -/
theorem exists_quadraticCoord_hom_iff [CommSemiring R] (a b : R) :
    (∃ f : MvPolynomial σ R →ₐ[R] MvPolynomial σ R, ∀ i j : σ,
      f (C a * X i * X j) = C b * X i * X j) ↔ ∃ r : R, b = a * r ^ 2 := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨i⟩ := ‹Nonempty σ›
    refine ⟨eval (fun _ ↦ 1) (f (X i)), ?_⟩
    simpa [map_mul, algHom_C, pow_two, mul_assoc] using
      congrArg (eval (fun _ ↦ 1)) (hf i i).symm
  · rintro ⟨r, rfl⟩
    exact ⟨rescale (fun _ ↦ r), rescale_quadraticCoord a r⟩

/-- For unit coefficients a change of quadratic coordinates exists precisely within
one square class. Uniform rescaling realizes the change by an automorphism. -/
theorem exists_quadraticCoord_equiv_iff [CommSemiring R] (a b : Rˣ) :
    (∃ e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R, ∀ i j : σ,
      e (C (a : R) * X i * X j) = C (b : R) * X i * X j) ↔
      ∃ r : Rˣ, b = a * r ^ 2 := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨r, hr⟩ := (exists_quadraticCoord_hom_iff (σ := σ) (a : R) b).mp
      ⟨e.toAlgHom, he⟩
    have hu := b.isUnit
    rw [hr, pow_two] at hu
    exact ⟨(isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu)).unit, Units.ext hr⟩
  · rintro ⟨r, rfl⟩
    refine ⟨rescaleEquiv (fun _ ↦ r), fun i j ↦ ?_⟩
    rw [rescaleEquiv_apply, Units.val_mul, Units.val_pow_eq_pow_val]
    exact rescale_quadraticCoord (a : R) (r : R) i j

/-- Over the reals, the positive and negative presentations of the quadric
cone admit no algebra map from the former to the latter over the base. -/
theorem not_exists_quadricCone_sign_hom :
    ¬ ∃ f : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ, ∀ i j : Fin 2,
      f (X i * X j) = -(X i * X j) := by
  intro h
  have h' := (exists_quadraticCoord_hom_iff (σ := Fin 2) (1 : ℝ) (-1)).mp (by simpa using h)
  obtain ⟨r, hr⟩ := h'
  rw [one_mul] at hr
  exact (sq_nonneg r).not_gt (hr ▸ neg_one_lt_zero)

end MvPolynomial
