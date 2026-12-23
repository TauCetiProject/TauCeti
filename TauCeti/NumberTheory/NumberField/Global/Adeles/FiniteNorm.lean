/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing

import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# The norm on the finite adele ring is multiplicative

Mathlib's norm on the finite adele ring `𝔸_f` of a Dedekind domain `R` with finite quotients and
fraction field `K` is the product `‖x‖ = ∏_v ‖x_v‖` of the local norms when `x` is a unit, and `0`
otherwise (`NumberField.FiniteAdeleRing.norm_def`). A product of finite adeles is a unit exactly
when both factors are, and on units the product is a finite one, so the norm is multiplicative on
all of `𝔸_f` and sends `1` to `1`.

For a number field `K`, Mathlib computes the norm of the image of a nonzero `x ∈ K` as
`|N_{K/ℚ} x|⁻¹` (`NumberField.FiniteAdeleRing.coe_norm_eq_inv_abs_norm`). Both sides vanish at
`x = 0`, so this holds for every `x`; for a rational number `q`, it reads `|q|^{-[K : ℚ]}`.

## Main results

* `NumberField.FiniteAdeleRing.instNormMulClass`: `‖x * y‖ = ‖x‖ * ‖y‖` on `𝔸_f`.
* `NumberField.FiniteAdeleRing.instNormOneClass`: `‖1‖ = 1` on `𝔸_f`.
* `NumberField.FiniteAdeleRing.norm_algebraMap_eq_inv_abs_norm`: `‖x‖ = |N_{K/ℚ} x|⁻¹` for every
  `x ∈ K`.
* `NumberField.FiniteAdeleRing.norm_algebraMap_ratCast`,
  `NumberField.FiniteAdeleRing.norm_intCast`, `NumberField.FiniteAdeleRing.norm_natCast`: the norm
  of a rational number, an integer or a natural number `q` is `|q|^{-[K : ℚ]}`.
-/

public section

namespace NumberField.FiniteAdeleRing

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped AdeleRing

section Dedekind

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The norm on the finite adele ring is multiplicative. -/
instance instNormMulClass : NormMulClass 𝔸ᶠ[R, K] where
  norm_mul x y := by
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit y
      · rw [norm_eq_finprod_of_isUnit (hx.mul hy), norm_eq_finprod_of_isUnit hx,
          norm_eq_finprod_of_isUnit hy,
          ← finprod_mul_distrib (by exact hasFiniteMulSupport_norm hx.unit)
            (by exact hasFiniteMulSupport_norm hy.unit)]
        exact finprod_congr fun v ↦ norm_mul (x v) (y v)
      · rw [norm_eq_zero_of_not_isUnit fun h ↦ hy (isUnit_of_mul_isUnit_right h),
          norm_eq_zero_of_not_isUnit hy, mul_zero]
    · rw [norm_eq_zero_of_not_isUnit fun h ↦ hx (isUnit_of_mul_isUnit_left h),
        norm_eq_zero_of_not_isUnit hx, zero_mul]

/-- The norm of `1` in the finite adele ring is `1`. -/
instance instNormOneClass : NormOneClass 𝔸ᶠ[R, K] where
  norm_one := by
    rw [norm_eq_finprod_of_isUnit isUnit_one]
    exact (finprod_congr fun v ↦ norm_one).trans finprod_one

end Dedekind

variable {K : Type*} [Field K] [NumberField K]

/-- The norm of the image of `x ∈ K` in the finite adeles is `|N_{K/ℚ} x|⁻¹`. Unlike
`NumberField.FiniteAdeleRing.coe_norm_eq_inv_abs_norm`, this includes `x = 0`, where both sides
are `0`. -/
theorem norm_algebraMap_eq_inv_abs_norm (x : K) :
    ‖algebraMap K 𝔸ᶠ[K] x‖ = |Algebra.norm ℚ x|⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : Nontrivial 𝔸ᶠ[K] :=
      (algebraMap_injective (R := 𝓞 K) K (RingOfIntegers.not_isField K)).nontrivial
    simp [norm_eq_zero_of_not_isUnit (not_isUnit_zero (M₀ := 𝔸ᶠ[K]))]
  · exact coe_norm_eq_inv_abs_norm hx

/-- The norm of a rational number `q` in the finite adeles of `K` is `|q|^{-[K : ℚ]}`. -/
@[simp]
theorem norm_algebraMap_ratCast (q : ℚ) :
    ‖algebraMap K 𝔸ᶠ[K] q‖ = (|(q : ℝ)| ^ Module.finrank ℚ K)⁻¹ := by
  rw [norm_algebraMap_eq_inv_abs_norm, ← map_ratCast (algebraMap ℚ K), Algebra.norm_algebraMap]
  simp

/-- The norm of an integer `m` in the finite adeles of `K` is `|m|^{-[K : ℚ]}`. -/
@[simp]
protected theorem norm_intCast (m : ℤ) : ‖(m : 𝔸ᶠ[K])‖ = (|(m : ℝ)| ^ Module.finrank ℚ K)⁻¹ := by
  simpa using norm_algebraMap_ratCast (K := K) m

/-- The norm of a natural number `n` in the finite adeles of `K` is `n^{-[K : ℚ]}`. -/
@[simp]
protected theorem norm_natCast (n : ℕ) : ‖(n : 𝔸ᶠ[K])‖ = ((n : ℝ) ^ Module.finrank ℚ K)⁻¹ := by
  simpa using FiniteAdeleRing.norm_intCast (K := K) n

end NumberField.FiniteAdeleRing
