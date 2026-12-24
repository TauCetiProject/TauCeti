/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Pairings of trigonometric polynomials

A pairing `B` of two vector-valued trigonometric polynomials on `AddCircle T`, which is linear in
its second argument and semilinear in its first along `σ : ℂ →+* ℂ`, is again a trigonometric
polynomial, provided `σ` sends each Fourier monomial `fourier m` to a monomial `fourier (φ m)`.
The frequencies of the pairing are then the sums `φ m + n` (`LinearMap.apply_sum_fourier_smul`,
and `ContinuousLinearMap.apply_sum_fourier_smul` for continuous pairings). For a bilinear pairing
`φ` is the identity; for a sesquilinear pairing, such as an inner product, `σ` is complex
conjugation and `φ` is negation.

In the same way, a finite product of Fourier monomials is the monomial at the sum of their
frequencies (`TauCeti.prod_fourier_apply`), which expands products of trigonometric polynomials.
-/

public section

variable {T : ℝ} {X Y Z : Type*} {σ : ℂ →+* ℂ}

namespace LinearMap

variable [AddCommMonoid X] [Module ℂ X] [AddCommMonoid Y] [Module ℂ Y] [AddCommMonoid Z]
  [Module ℂ Z]

/-- A pairing `B`, semilinear in its first argument along `σ`, of two trigonometric polynomials
`∑ a m e_m` and `∑ b n e_n` is the double sum `∑ e_{φ m + n} B (a m) (b n)`, when `σ` sends each
monomial `e_m` to `e_{φ m}`. -/
theorem apply_sum_fourier_smul {φ : ℤ → ℤ}
    (hφ : ∀ m (x : AddCircle T), σ (AddCircle.fourier m x) = AddCircle.fourier (φ m) x)
    (B : X →ₛₗ[σ] Y →ₗ[ℂ] Z) (s t : Finset ℤ) (a : ℤ → X) (b : ℤ → Y) (x : AddCircle T) :
    B (∑ m ∈ s, AddCircle.fourier m x • a m) (∑ n ∈ t, AddCircle.fourier n x • b n) =
      ∑ m ∈ s, ∑ n ∈ t, AddCircle.fourier (φ m + n) x • B (a m) (b n) := by
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, RingHom.id_apply, hφ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [AddCircle.fourier_add, mul_comm]

end LinearMap

namespace ContinuousLinearMap

variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A continuous pairing `B`, semilinear in its first argument along `σ`, of two trigonometric
polynomials `∑ a m e_m` and `∑ b n e_n` is the double sum `∑ e_{φ m + n} B (a m) (b n)`, when `σ`
sends each monomial `e_m` to `e_{φ m}`. -/
theorem apply_sum_fourier_smul {φ : ℤ → ℤ}
    (hφ : ∀ m (x : AddCircle T), σ (AddCircle.fourier m x) = AddCircle.fourier (φ m) x)
    (B : X →SL[σ] Y →L[ℂ] Z) (s t : Finset ℤ) (a : ℤ → X) (b : ℤ → Y) (x : AddCircle T) :
    B (∑ m ∈ s, AddCircle.fourier m x • a m) (∑ n ∈ t, AddCircle.fourier n x • b n) =
      ∑ m ∈ s, ∑ n ∈ t, AddCircle.fourier (φ m + n) x • B (a m) (b n) :=
  B.toLinearMap₁₂.apply_sum_fourier_smul hφ s t a b x

end ContinuousLinearMap

namespace TauCeti

/-- A finite product of Fourier monomials at a point is the monomial at the sum of their
frequencies. -/
theorem prod_fourier_apply {ι : Type*} (s : Finset ι) (n : ι → ℤ) (x : AddCircle T) :
    ∏ i ∈ s, AddCircle.fourier (n i) x = AddCircle.fourier (∑ i ∈ s, n i) x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, AddCircle.fourier_add, ih]

end TauCeti
