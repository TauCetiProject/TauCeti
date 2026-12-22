/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.HeckeRing.GLn.Padic.Comparison
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.PolynomialRing

/-!
# Checks: the polynomial and Laurent presentations of the local Hecke rings of `GL_n`

Small cases of `HeckeRing.GLn.polynomialRingPadicEquiv`, which identifies `ℤ[X₀, …, X_{n-1}]`
with the integral local Hecke ring `H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))`, and of
`HeckeRing.GLn.laurentPolynomialRingPadicEquiv`, which identifies `ℤ[X₀, …, X_{n-1}, X_{n-1}⁻¹]`
with the rational local Hecke ring `H(GL_n(ℤ_p), GL_n(ℚ_p))`:

* in rank one, the polynomial-to-Laurent inclusion `ℤ[X] → ℤ[X, X⁻¹]` is the inclusion of the
  integral local Hecke ring of `GL₁` into the rational one, with `X` the double coset of `p` and
  `X⁻¹` that of `p⁻¹`, not the other way round;
* in rank two, `X₀` is the double coset of `diag(1, p)`, of degree `p + 1`, which is `3` at
  `p = 2`.
-/

public section

open HeckeRing.GLn TauCeti

namespace TauCeti.Examples.PadicPolynomialRing

variable (p : ℕ) [Fact p.Prime]

/-- **Rank one, polynomial side**: `X` is the double coset of `p` in the integral local Hecke
ring of `GL₁`. -/
example : polynomialRingPadicEquiv 1 p (MvPolynomial.X 0) =
    HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin 1) p) (GLPadicInt (Fin 1) p)
      ⟨padicScalar 1 p, padicScalar_mem_padicIntEntries 1 p⟩) 1 := by
  rw [← padicScalarElem_def]
  exact polynomialRingPadicEquiv_X_rev_zero 1 p

/-- **Rank one, the polynomial-to-Laurent inclusion**: on `ℤ[X]`, the Laurent presentation of the
rational local Hecke ring of `GL₁` is the polynomial presentation of the integral one followed by
the integral inclusion, so `X` is again the double coset of `p`. -/
example : laurentPolynomialRingPadicEquiv 1 p (algebraMap (MvPolynomial (Fin 1) ℤ)
      (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ)) (MvPolynomial.X 0)) =
    padicIntegralToRationalRingHom 1 p ℤ (padicScalarElem 1 p ℤ) :=
  (laurentPolynomialRingPadicEquiv_algebraMap 1 p _).trans
    (congrArg _ (polynomialRingPadicEquiv_X_rev_zero 1 p))

/-- **Rank one, Laurent side**: the formal inverse `X⁻¹` is the double coset of `p⁻¹`. -/
example : laurentPolynomialRingPadicEquiv 1 p (IsLocalization.Away.invSelf
      (S := Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ))
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ)) =
    HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin 1) p) (GLPadicInt (Fin 1) p)
      ⟨(padicScalar 1 p)⁻¹, Submonoid.mem_top _⟩) 1 :=
  laurentPolynomialRingPadicEquiv_invSelf 1 p

/-- In rank two, the exponents of `X₀` are `(0, 1)`: it is `T(1, p)`. -/
theorem heckeGenExponent_two_zero : heckeGenExponent 2 0 = ![0, 1] := by
  funext i
  fin_cases i <;> simp [heckeGenExponent_apply]

/-- **Rank two**: `X₀` is the double coset of `diag(1, p)` in the integral local Hecke ring of
`GL₂`, of degree `p + 1`. -/
theorem deg_polynomialRingPadicEquiv_X_zero :
    LeftCosetModule.deg (padicIntEntries (Fin 2) p) (GLPadicInt (Fin 2) p) ℤ
      (polynomialRingPadicEquiv 2 p (MvPolynomial.X 0)) = p + 1 := by
  rw [polynomialRingPadicEquiv_X, heckeGenExponent_two_zero, LeftCosetModule.deg_single,
    PadicComparison.degree_padic_diag_one_p, nsmul_eq_mul, mul_one, Nat.cast_add_one]

/-- At `p = 2`, `X₀` has degree `3`. -/
example : LeftCosetModule.deg (padicIntEntries (Fin 2) 2) (GLPadicInt (Fin 2) 2) ℤ
    (polynomialRingPadicEquiv 2 2 (MvPolynomial.X 0)) = 3 :=
  deg_polynomialRingPadicEquiv_X_zero 2

end TauCeti.Examples.PadicPolynomialRing
