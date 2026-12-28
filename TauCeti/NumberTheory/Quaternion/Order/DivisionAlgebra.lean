/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Integral
public import TauCeti.RingTheory.IntegralOrder.DivisionAlgebra

/-!
# The maximal order of a quaternion division algebra

Let `R` be a discrete valuation ring with fraction field `K`, and let `B` be a quaternion division
algebra over `K`. If `R` is henselian, an element of `B` is integral over `R` exactly when its
reduced norm lies in `R`. If `R` is complete, these elements form the unique maximal `R`-order.

## Main results

* `TauCeti.QuaternionAlgebra.isIntegral_iff_normForm_mem_range`: an element of a quaternion division
  algebra is integral iff its reduced norm lies in `R`.
* `TauCeti.QuaternionAlgebra.isMaximalOrder_iff_forall_mem_iff`: the unique maximal order of a
  quaternion division algebra is `{x | nrd(x) ∈ R}`.

## References

* J. Voight, *Quaternion algebras*, §13.3.
-/

public section

open IsLocalRing Module

namespace TauCeti.QuaternionAlgebra

open _root_.QuaternionAlgebra IntegralOrder

open scoped Quaternion

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {c₁ c₂ c₃ : K} [IsDomain ℍ[K,c₁,c₂,c₃]]
  [alg : Algebra R ℍ[K,c₁,c₂,c₃]] [tower : @IsScalarTower R K ℍ[K,c₁,c₂,c₃] _ _ alg.toSMul]

/-- **Integrality by the reduced norm.** Over a henselian discrete valuation ring `R`, an element of
a quaternion division algebra is integral exactly when its reduced norm lies in `R`. The residue
characteristic may be `2`. The `R`-algebra structure may be any one compatible with the `K`-algebra
structure. -/
theorem isIntegral_iff_normForm_mem_range [HenselianRing R (maximalIdeal R)]
    {x : ℍ[K,c₁,c₂,c₃]} : IsIntegral R x ↔ normForm c₁ c₂ c₃ x ∈ (algebraMap R K).range := by
  refine ⟨fun h ↦ (isIntegral_iff_mem_range.1 h).2, fun ⟨r, hr⟩ ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact isIntegral_zero
  obtain ⟨u, rfl⟩ := FiniteDimensional.isUnit K hx
  refine (isIntegral_or_isIntegral_of_mul_eq_one K u.mul_inv).elim id fun hu ↦ ?_
  -- `u = nrd(u) star(u⁻¹)`, and `star(u⁻¹)` is integral like `u⁻¹`
  have hstar : IsIntegral R (star (↑u⁻¹ : ℍ[K,c₁,c₂,c₃])) :=
    (mem_integralElements K).1 <|
      star_mem_of_isIntegral (tower := tower) (Λ := integralElements R K _) hu
        ((mem_integralElements K).2 hu)
  have h : (u : ℍ[K,c₁,c₂,c₃]) =
      (normForm c₁ c₂ c₃ u : ℍ[K,c₁,c₂,c₃]) * star (↑u⁻¹ : ℍ[K,c₁,c₂,c₃]) := by
    rw [← self_mul_star, mul_assoc, ← star_mul]
    simp
  have hr' : (normForm c₁ c₂ c₃ u : ℍ[K,c₁,c₂,c₃]) = algebraMap R ℍ[K,c₁,c₂,c₃] r := by
    rw [IsScalarTower.algebraMap_apply R K ℍ[K,c₁,c₂,c₃], hr, coe_algebraMap]
  rw [h, hr']
  exact (mem_integralElements K).1 <| (integralElements R K _).mul_mem
    ((mem_integralElements K).2 isIntegral_algebraMap) ((mem_integralElements K).2 hstar)

/-- **The unique maximal order of a quaternion division algebra.** Over a complete discrete
valuation ring `R`, a subalgebra of a quaternion division algebra is a maximal `R`-order exactly
when it is `{x | nrd(x) ∈ R}`. The `R`-algebra structure may be any one compatible with the
`K`-algebra structure. -/
theorem isMaximalOrder_iff_forall_mem_iff [IsAdicComplete (maximalIdeal R) R]
    {Λ : Subalgebra R ℍ[K,c₁,c₂,c₃]} :
    IsMaximalOrder K Λ ↔ ∀ x, x ∈ Λ ↔ normForm c₁ c₂ c₃ x ∈ (algebraMap R K).range := by
  simp only [isMaximalOrder_iff_eq_integralElements, SetLike.ext_iff, mem_integralElements,
    isIntegral_iff_normForm_mem_range]

end TauCeti.QuaternionAlgebra
