/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.Etale

import Mathlib.Algebra.CharP.Two

/-!
# Checks for framings with étale coordinates

These checks compute `TauCeti.QFraming.ofFormallyEtale` for the polynomial ring `A[T_i]` over an
arbitrary commutative ring `A`, and show that étaleness of the coordinates cannot be dropped.

* With `q = 1 + X`, the automorphism `γ_i` sends `T_i ^ 2` to `q ^ 2 T_i ^ 2`, and
  `∇_i (T_i ^ 3) = (1 + q + q ^ 2) T_i ^ 2`.
* The map `𝔽₂[T] → 𝔽₂[Z]`, `T ↦ Z ^ 2`, is not étale, and no endomorphism of `𝔽₂[Z]⟦X⟧` over
  `𝔽₂⟦X⟧` multiplies `Z ^ 2` by `1 + X`: the square of a power series over `𝔽₂[Z]` has no term of
  degree one in `X`.
-/

public section

namespace TauCeti.Examples.EtaleFraming

open PowerSeries

section Polynomial

variable {ι A : Type*} [CommRing A]

/-- The variables of a polynomial ring are formally étale coordinates. -/
theorem formallyEtale_aeval_X :
    (MvPolynomial.aeval (R := A) (MvPolynomial.X : ι → MvPolynomial ι A)).toRingHom.FormallyEtale :=
  (RingHom.Etale.of_bijective <| by
    simpa [MvPolynomial.aeval_X_left] using Function.bijective_id).formallyEtale

/-- The `q`-framing of `A[T_i]⟦X⟧` with coordinates `T_i`. -/
noncomputable abbrev framing : QFraming ι (MvPolynomial ι A)⟦X⟧ (1 + X : A⟦X⟧) :=
  .ofFormallyEtale formallyEtale_aeval_X fun _ ↦
    isRegular_iff_mem_nonZeroDivisors.1 MvPolynomial.isRegular_X

example (i : ι) : (framing (A := A)).gamma i (C (MvPolynomial.X i) ^ 2) =
    (1 + X : A⟦X⟧) ^ 2 • C (MvPolynomial.X i) ^ 2 := by
  classical rw [map_pow, QFraming.ofFormallyEtale_gamma_C_coord, ite_eq_left rfl, smul_pow]

example (i : ι) : (framing (A := A)).qDeriv i (C (MvPolynomial.X i) ^ 3) =
    (1 + (1 + X) + (1 + X) ^ 2 : A⟦X⟧) • C (MvPolynomial.X i) ^ 2 := by
  simp [Finset.sum_range_succ]

end Polynomial

/-- The coordinate `Z ^ 2` of `𝔽₂[Z]` cannot be multiplied by `1 + X`. -/
example (γ : (Polynomial (ZMod 2))⟦X⟧ →ₐ[(ZMod 2)⟦X⟧] (Polynomial (ZMod 2))⟦X⟧) :
    γ (C (Polynomial.X ^ 2)) ≠ (1 + X) * C (Polynomial.X ^ 2) := fun h ↦ by
  -- In characteristic two, the coefficient of `X` in `γ(Z) ^ 2` vanishes.
  have hsq (f : (Polynomial (ZMod 2))⟦X⟧) : coeff 1 (f ^ 2) = 0 := by
    rw [sq, coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons]
    simp [mul_comm (coeff 1 f), CharTwo.add_self_eq_zero]
  rw [map_pow, map_pow] at h
  have h₁ := (hsq _).symm.trans (congrArg (coeff 1) h)
  rw [← map_pow, coeff_mul_C, map_add, coeff_one_X, coeff_one, ite_eq_right one_ne_zero, zero_add,
    one_mul] at h₁
  exact (Polynomial.monic_X_pow 2).ne_zero h₁.symm

end TauCeti.Examples.EtaleFraming
