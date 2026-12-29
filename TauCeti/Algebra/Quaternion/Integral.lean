/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.Algebra.Quaternion.ReducedCharpoly
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Integral elements of a quaternion algebra

Every quaternion `x ∈ ℍ[S,c₁,c₂,c₃]` is a root of its reduced characteristic polynomial
`QuaternionAlgebra.reducedCharpoly`, which is `X² - trd(x) X + nrd(x)`. Its coefficients are the
reduced trace `trd(x) = x + star x = 2 x.re + c₂ x.imI` and the reduced norm `nrd(x) = x * star x`,
the norm form `QuaternionAlgebra.normForm`.

Over a field `F` this polynomial controls integrality: for any ring `R` with an algebra map to `F`,
a quaternion `x ∈ ℍ[F,c₁,c₂,c₃]` is integral over `R` exactly when its reduced trace and reduced
norm are. If `x` is not a scalar, the reduced characteristic polynomial is the minimal polynomial of
`x` over `F`, so it divides every monic polynomial over `R` killing `x`, and its coefficients are
then integral. When `R` is integrally closed with fraction field `F`, this says that `x` is
integral exactly when `trd(x)` and `nrd(x)` lie in `R`. This is the criterion behind orders in
quaternion algebras: their elements have integral reduced trace and norm, and they are stable under
the involution `star x = trd(x) - x`.

## Main results

* `TauCeti.QuaternionAlgebra.isIntegral_iff`: a quaternion over a field is integral over `R`
  exactly when its reduced trace and reduced norm are.
* `TauCeti.QuaternionAlgebra.isIntegral_iff_mem_range`: over an integrally closed domain with
  fraction field `F`, a quaternion is integral exactly when its reduced trace and reduced norm lie
  in `R`.
* `TauCeti.QuaternionAlgebra.star_mem_of_isIntegral`: an integral element of a subalgebra has its
  conjugate in the subalgebra.

## References

* J. Voight, *Quaternion algebras*, Lemma 10.3.3 and Corollary 10.3.6.
-/

public section

open Polynomial

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

open _root_.QuaternionAlgebra

section Field

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F] {c₁ c₂ c₃ : F}

/-- The reduced trace `2 r` and the reduced norm `r²` of an integral scalar `r` are integral. -/
private theorem isIntegral_of_mem_range {x : ℍ[F,c₁,c₂,c₃]} (hint : IsIntegral R x)
    (hx : x ∈ (algebraMap F ℍ[F,c₁,c₂,c₃]).range) :
    IsIntegral R (reducedTrace c₁ c₂ c₃ x) ∧ IsIntegral R (normForm c₁ c₂ c₃ x) := by
  obtain ⟨r, rfl⟩ := hx
  have hr : IsIntegral R r := (isIntegral_algHom_iff (IsScalarTower.toAlgHom R F ℍ[F,c₁,c₂,c₃])
    (algebraMap F ℍ[F,c₁,c₂,c₃]).injective).1 hint
  rw [coe_algebraMap, reducedTrace_coe, normForm_coe]
  exact ⟨two_mul r ▸ hr.add hr, hr.pow 2⟩

/-- **Integral quaternions.** A quaternion `x` over a field `F` is integral over a ring `R` exactly
when its reduced trace `2 x.re + c₂ x.imI` and its reduced norm `normForm c₁ c₂ c₃ x` are. -/
theorem isIntegral_iff {x : ℍ[F,c₁,c₂,c₃]} :
    IsIntegral R x ↔ IsIntegral R (2 * x.re + c₂ * x.imI) ∧ IsIntegral R (normForm c₁ c₂ c₃ x) := by
  rw [← reducedTrace_apply]
  have hq := monic_reducedCharpoly c₁ c₂ c₃ x
  refine ⟨fun hint => ?_, fun ⟨ht, hn⟩ => ?_⟩
  · by_cases hx : x ∈ (algebraMap F ℍ[F,c₁,c₂,c₃]).range
    · exact isIntegral_of_mem_range hint hx
    -- otherwise the reduced characteristic polynomial is the minimal polynomial of `x` over `F`,
    -- so it divides a monic polynomial over `R` killing `x`, and its coefficients are integral
    obtain ⟨p, hp, hpx⟩ := hint
    have hdvd : reducedCharpoly c₁ c₂ c₃ x ∣ p.map (algebraMap R F) := by
      rw [← minpoly_eq_reducedCharpoly hx]
      refine minpoly.dvd F x ?_
      rwa [aeval_map_algebraMap, aeval_def]
    have hcoeff := Polynomial.isIntegral_coeff_of_dvd p _ hp hq hdvd
    exact ⟨by simpa using (hcoeff 1).neg, by simpa using hcoeff 0⟩
  · -- `x` is integral over the integral closure of `R` in `F`, which is integral over `R`
    let A := integralClosure R F
    refine isIntegral_trans (A := A) x ⟨X ^ 2 - C ⟨_, ht⟩ * X + C ⟨_, hn⟩, by monicity!, ?_⟩
    rw [← aeval_def]
    simpa [reducedCharpoly_def, Subalgebra.algebraMap_eq] using aeval_reducedCharpoly x

/-- **Integral quaternions over an integrally closed domain.** If `R` is integrally closed with
fraction field `F`, a quaternion `x ∈ ℍ[F,c₁,c₂,c₃]` is integral over `R` exactly when its reduced
trace `2 x.re + c₂ x.imI` and its reduced norm `normForm c₁ c₂ c₃ x` lie in `R`. The `R`-algebra
structure may be any one compatible with the `F`-algebra structure. -/
theorem isIntegral_iff_mem_range [IsFractionRing R F] [IsIntegrallyClosed R]
    [alg : Algebra R ℍ[F,c₁,c₂,c₃]]
    [tower : @IsScalarTower R F ℍ[F,c₁,c₂,c₃] _ _ alg.toSMul]
    {x : ℍ[F,c₁,c₂,c₃]} :
    IsIntegral R x ↔ 2 * x.re + c₂ * x.imI ∈ (algebraMap R F).range ∧
      normForm c₁ c₂ c₃ x ∈ (algebraMap R F).range := by
  have halg : alg = QuaternionAlgebra.instAlgebra := Algebra.algebra_ext _ _ fun r => by
    rw [@IsScalarTower.algebraMap_apply R F ℍ[F,c₁,c₂,c₃] _ _ _ _ _ alg tower]
    rfl
  cases halg
  simp only [isIntegral_iff, IsIntegrallyClosed.isIntegral_iff (R := R), RingHom.mem_range]

/-- **Conjugates of integral quaternions.** Let `R` be integrally closed with fraction field `F`.
For an `R`-algebra structure compatible with `F`, if `x` lies in an `R`-subalgebra `Λ` of
`ℍ[F,c₁,c₂,c₃]` and is integral over `R`, then so does `star x = trd(x) - x`, as the reduced
trace of `x` lies in `R`. -/
theorem star_mem_of_isIntegral [IsFractionRing R F] [IsIntegrallyClosed R]
    [alg : Algebra R ℍ[F,c₁,c₂,c₃]]
    [tower : @IsScalarTower R F ℍ[F,c₁,c₂,c₃] _ _ alg.toSMul]
    {Λ : Subalgebra R ℍ[F,c₁,c₂,c₃]} {x : ℍ[F,c₁,c₂,c₃]}
    (hint : IsIntegral R x) (hx : x ∈ Λ) :
    star x ∈ Λ := by
  obtain ⟨⟨t, ht⟩, -⟩ := isIntegral_iff_mem_range.1 hint
  have hstar : star x = algebraMap R ℍ[F,c₁,c₂,c₃] t - x := by
    rw [IsScalarTower.algebraMap_apply R F, ht, coe_algebraMap, ← self_add_star',
      add_sub_cancel_left]
  rw [hstar]
  exact Λ.sub_mem (Λ.algebraMap_mem t) hx

end Field

end TauCeti.QuaternionAlgebra
